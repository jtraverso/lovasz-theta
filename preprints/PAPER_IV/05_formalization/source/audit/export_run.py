"""Run the exhaustive Lean kernel census and its independent public import client."""
from __future__ import annotations
import argparse, contextlib, fcntl, gzip, hashlib, json, os, pathlib, signal
import subprocess, threading, time

TOOL = "PaperIVExportTools"

def sha(path):
    h = hashlib.sha256()
    with pathlib.Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""): h.update(chunk)
    return h.hexdigest()

def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    temp.replace(path)

def module_names(scope):
    entries = scope["modules"]
    names = [e if isinstance(e, str) else e.get("module", e.get("name")) for e in entries]
    if not names or any(not isinstance(n, str) for n in names) or len(set(names)) != len(names):
        raise ValueError("scope requires unique, nonempty module names")
    return names

def snapshot(root, names):
    result = {}
    for n in sorted(set(names)):
        rel = n.replace(".", "/")
        source = root / "lean" / (rel + ".lean")
        obj = root / "lean/.lake/build/lib/lean" / (rel + ".olean")
        if not source.is_file() or not obj.is_file(): raise ValueError(f"missing source/object: {n}")
        artifacts = {str(p.relative_to(root)): sha(p) for p in
                     [obj, obj.with_suffix(".olean.private"), obj.with_suffix(".olean.server"), obj.with_suffix(".ir")]
                     if p.is_file()}
        result[n] = {"source_sha256": sha(source), "olean_sha256": sha(obj), "artifacts": artifacts}
    return result

def compiler_env(root):
    env = os.environ.copy()
    paths = [root / "lean/.lake/build/lib/lean"]
    paths += sorted((root / "lean/.lake/packages").glob("*/.lake/build/lib/lean"))
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["PATH"] = str(root / "runtime/lean-4.35.0-rc3-linux/bin") + os.pathsep + env.get("PATH", "")
    return env

@contextlib.contextmanager
def compile_lock(root):
    path = pathlib.Path(os.environ.get("PAPERIV_LEAN_LOCK", str(root.parent / "lean-compile.lock")))
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield

def run_process(command, cwd, env, stdout_consumer, stderr_path, timeout):
    started = time.monotonic()
    done = threading.Event()
    with stderr_path.open("wb") as err:
        p = subprocess.Popen(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                             stderr=err, start_new_session=True)
        def stop():
            if p.poll() is None:
                try: os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError: pass
        def watch():
            while not done.wait(20):
                elapsed = round(time.monotonic() - started, 1)
                print(json.dumps({"running_seconds": elapsed, "pid": p.pid}), flush=True)
                if elapsed > timeout: stop(); return
        monitor = threading.Thread(target=watch, daemon=True); monitor.start()
        try:
            result = stdout_consumer(p.stdout)
            code = p.wait()
            if code != 0: raise RuntimeError(f"Lean exited {code}; inspect {stderr_path}")
            return result, round(time.monotonic() - started, 3)
        except BaseException:
            stop(); p.wait(); raise
        finally:
            done.set(); monitor.join(timeout=1)
            if p.stdout is not None: p.stdout.close()

def build_tool(root, lean, env, timeout):
    directory = root / "audit/export"; directory.mkdir(parents=True, exist_ok=True)
    source = root / "lean" / (TOOL + ".lean")
    obj = root / "lean/.lake/build/lib/lean" / (TOOL + ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    receipt_path = directory / "export-tool-build-receipt.json"
    if receipt_path.exists() and obj.exists():
        old = json.loads(receipt_path.read_text())
        if old.get("status") == "PASS" and old.get("source_sha256") == sha(source) and old.get("olean_sha256") == sha(obj):
            return old
    before = sha(source)
    log = directory / "export-tool-build.log"
    def consume(stream):
        with log.open("wb") as dest:
            for chunk in iter(lambda: stream.read(65536), b""): dest.write(chunk)
    _, elapsed = run_process([str(lean), "-j1", "-DwarningAsError=true", "-o", str(obj), str(source)],
        root / "lean", env, consume, directory / "export-tool-build-stderr.log", timeout)
    if sha(source) != before: raise RuntimeError("export tool source changed during compilation")
    receipt = {"status": "PASS", "source_sha256": before, "olean_sha256": sha(obj),
               "elapsed_seconds": elapsed, "log_sha256": sha(log)}
    dump(receipt_path, receipt)
    return receipt

def run(action, root, scope_path, timeout):
    directory = root / "audit/export"; directory.mkdir(parents=True, exist_ok=True)
    scope = json.loads(scope_path.read_text()); names = module_names(scope)
    roots = scope.get("roots", scope.get("root_imports", ["PaperIVExportImports"]))
    public_root = scope.get("public_root", "PaperIV")
    lean = root / "runtime/lean-4.35.0-rc3-linux/bin/lean"
    env = compiler_env(root)
    with compile_lock(root):
        build = build_tool(root, lean, env, timeout)
        if action == "build": return build
        before = snapshot(root, names + roots + [TOOL, public_root])
        anchors = {"scope_sha256": sha(scope_path), "sources_and_objects": before,
                   "tool_source_sha256": sha(root / "lean" / (TOOL + ".lean")),
                   "tool_olean_sha256": sha(root / "lean/.lake/build/lib/lean" / (TOOL + ".olean")),
                   "lean_binary_sha256": sha(lean),
                   "lean_version": subprocess.check_output([str(lean), "--version"], text=True).strip(),
                   "lake_manifest_sha256": sha(root / "lean/lake-manifest.json"),
                   "driver_source_sha256": sha(pathlib.Path(__file__))}
        catalog = directory / "kernel-declarations.jsonl.gz"
        temp_input = directory / ("kernel-scope-input.tmp.json" if action == "export" else "public-client-input.tmp.jsonl")
        driver = directory / ("KernelExportDriver.tmp.lean" if action == "export" else "PublicClientDriver.tmp.lean")
        try:
            if action == "export":
                dump(temp_input, {"modules": names})
                imports = roots + [TOOL]
                command = "export_paper_iv_kernel"
                expected = None
            else:
                imports = [public_root, TOOL]
                command = "verify_paper_iv_public_exports"
                expected = {"public_proofs": 0, "public_theorems": 0}
                name_hash = hashlib.sha256()
                with gzip.open(catalog, "rt", encoding="utf-8") as src, temp_input.open("w", encoding="utf-8") as out:
                    for line in src:
                        row = json.loads(line)
                        if row.get("record") == "declaration" and row["is_prop"] and row["visibility"] == "public":
                            out.write(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n")
                            expected["public_proofs"] += 1
                            expected["public_theorems"] += row["kind"] == "theorem"
                            name_hash.update((row["name"] + "\n").encode())
                anchors["catalog_sha256"] = sha(catalog)
                anchors["public_name_sequence_sha256"] = name_hash.hexdigest()
            driver.write_text("\n".join("import " + m for m in dict.fromkeys(imports)) +
                "\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n" +
                command + " from " + json.dumps(str(temp_input)) + "\n")
            anchors["lean_driver_sha256"] = sha(driver)
            anchors["input_sha256"] = sha(temp_input)
            stderr = directory / ("kernel-export-stderr.log" if action == "export" else "public-client-stderr.log")
            header = None; trailer = None; rows = 0
            def consume(stream):
                nonlocal header, trailer, rows
                if action == "export":
                    partial = catalog.with_name(catalog.name + ".partial")
                    with partial.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as dest:
                        for line in stream:
                            row = json.loads(line)
                            rec = row.get("record")
                            if rec == "header":
                                if header is not None or rows: raise ValueError("duplicate or misplaced header")
                                header = row
                            elif rec == "declaration":
                                if header is None or trailer is not None: raise ValueError("misplaced declaration")
                                rows += 1
                            elif rec == "trailer":
                                if trailer is not None: raise ValueError("duplicate trailer")
                                trailer = row
                            else: raise ValueError("unexpected Lean output")
                            dest.write(line)
                    if not header or not trailer or trailer["status"] != "PASS" or rows != header["declarations"] or rows != trailer["declarations"]:
                        raise ValueError("incomplete kernel export")
                    return trailer
                data = stream.read()
                (directory / "public-client.log").write_bytes(data)
                row = json.loads(data)
                if row.get("record") != "public-client" or row.get("status") != "PASS": raise ValueError("public client did not pass")
                if any(row.get(k) != v for k, v in expected.items()): raise ValueError("public client count mismatch")
                return row
            result, elapsed = run_process([str(lean), "-j1", "-DwarningAsError=true", str(driver)],
                root / "lean", env, consume, stderr, timeout)
            if before != snapshot(root, list(before)) or anchors["scope_sha256"] != sha(scope_path):
                raise RuntimeError("sources, compiled objects, or scope changed during the check")
            receipt = {"status": "PASS", "elapsed_seconds": elapsed, "exit_code": 0,
                       "counts": result, **anchors, "stderr_sha256": sha(stderr)}
            if action == "export":
                catalog.with_name(catalog.name + ".partial").replace(catalog)
                receipt.update(catalog_sha256=sha(catalog), catalog_bytes=catalog.stat().st_size)
                dump(directory / "kernel-scope.json", header)
            else:
                receipt.update(expected, log_sha256=sha(directory / "public-client.log"))
            dump(directory / ("kernel-export-receipt.json" if action == "export" else "public-client-receipt.json"), receipt)
            return receipt
        finally:
            temp_input.unlink(missing_ok=True)
            driver.unlink(missing_ok=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["build", "export", "client"])
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent.parent)
    parser.add_argument("--scope", type=pathlib.Path, default=pathlib.Path("audit/export/module-scope.json"))
    args = parser.parse_args(); root = args.root.resolve()
    scope = args.scope if args.scope.is_absolute() else root / args.scope
    timeout = int(os.environ.get("PAPERIV_EXPORT_TIMEOUT", "1800"))
    try:
        result = run(args.action, root, scope, timeout)
        print(json.dumps({"status": result["status"], "action": args.action, "counts": result.get("counts")}), flush=True)
    except BaseException as exc:
        if args.action != "build":
            dump(root / "audit/export" / ("kernel-export-receipt.json" if args.action == "export" else "public-client-receipt.json"),
                 {"status": "FAIL", "error": str(exc)[:2000], "action": args.action})
        raise
