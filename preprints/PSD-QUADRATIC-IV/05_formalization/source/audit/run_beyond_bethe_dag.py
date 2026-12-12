"""Strict dependency-respecting parallel check of the pinned arithmetic import.

Only nodes whose local dependencies have PASS receipts are launched. Each
module is checked by the root-owned run_lean.py receipt writer. Source files
are never edited by this scheduler.
"""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT / "lean"
manifest = json.loads((ROOT / "audit/beyond-bethe-import-manifest.json").read_text())
nodes = manifest["modules"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def completed_receipt(module):
    path = ROOT / "logs" / (module.replace(".", "-") + "-strict-direct-receipt.json")
    if not path.is_file():
        return False
    receipt = json.loads(path.read_text())
    source = PROJECT / nodes[module]["path"]
    output = PROJECT / ".lake/build/lib/lean" / Path(nodes[module]["path"]).with_suffix(".olean")
    return (
        receipt.get("status") == "PASS"
        and output.is_file()
        and receipt.get("source_sha256") == sha(source)
        and receipt.get("olean_sha256") == sha(output)
    )


def run(module):
    result = subprocess.run(
        [sys.executable, str(ROOT / "audit/run_lean.py"), module],
        cwd=PROJECT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    return result.returncode, result.stdout


done = {module for module in nodes if completed_receipt(module)}
pending = set(nodes) - done
failed = {}
running = {}
dependencies = {
    module: {dep for dep in record["imports"] if dep in nodes}
    for module, record in nodes.items()
}

with (ROOT / "logs/beyond-bethe-dag-build.log").open("a") as log:
    print(json.dumps({"resume_pass": len(done), "pending": len(pending), "workers": 2}), flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        while pending or running:
            if not failed:
                ready = sorted(module for module in pending if dependencies[module] <= done)
                for module in ready[: 2 - len(running)]:
                    pending.remove(module)
                    running[pool.submit(run, module)] = module
            if not running:
                break
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                module = running.pop(future)
                code, output = future.result()
                log.write(output)
                log.flush()
                if code:
                    failed[module] = code
                    print(output, flush=True)
                else:
                    done.add(module)
                print(json.dumps({"done": len(done), "total": len(nodes),
                                  "module": module, "exit_code": code,
                                  "running": len(running)}), flush=True)
                (ROOT / "audit/beyond-bethe-build-progress.json").write_text(
                    json.dumps({"upstream_commit": manifest["commit"],
                                "passed": sorted(done), "failed": failed,
                                "pending": sorted(pending),
                                "running": sorted(running.values())}, indent=2) + "\n"
                )
        if pending and not failed:
            raise SystemExit("Unresolved dependency cycle or missing node")

print(json.dumps({"status": "FAIL" if failed else "PASS", "passed": len(done),
                  "total": len(nodes), "failed": failed}), flush=True)
raise SystemExit(1 if failed else 0)
