"""Serial strict mathematical gate, with resumable checkpoints between modules.

The actual checker and per-module hash receipts are shared with build_selected.
This wrapper adds no Lean options and never accepts a failed or stale receipt.
"""

import argparse
import json

import build_selected as strict


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--batch", type=int, default=50,
                        help="newly checked modules before yielding the compile token")
    parser.add_argument("targets", nargs="*",
                        default=["PaperIVMathematicalAudit", "SupplementalManuscriptAudit"])
    args = parser.parse_args()
    if args.batch < 1:
        parser.error("--batch must be positive")
    graph = strict.graph(args.targets)
    progress = strict.LOG / "manuscript-dag-progress.json"
    pause = strict.ROOT / "audit" / "PAUSE-MANUSCRIPT-BUILD"
    done, checked, reused = [], [], []

    def report(status, failed=None, emit=True):
        row = dict(status=status, targets=args.targets, total_modules=len(graph),
                   completed_in_order=len(done), checked_this_batch=checked,
                   reused_this_batch=reused, failed=failed,
                   remaining_in_order=list(graph)[len(done):])
        progress.write_text(json.dumps(row, indent=2) + "\n")
        if emit:
            print(json.dumps({k: v for k, v in row.items()
                              if k not in ("remaining_in_order", "reused_this_batch")}), flush=True)

    for module, dependencies in graph.items():
        if pause.exists() or len(checked) >= args.batch:
            report("PAUSED_BETWEEN_MODULES")
            return 0
        report("RUNNING", emit=False)
        name, status, seconds = strict.build(module, dependencies)
        print(json.dumps(dict(module=name, status=status, seconds=seconds,
                              position=len(done) + 1, total=len(graph))), flush=True)
        if status == "FAIL":
            report("FAIL", module)
            print((strict.LOG / (module.replace(".", "-") + "-strict-direct.log")).read_text(),
                  flush=True)
            return 1
        done.append(module)
        (reused if status == "REUSED" else checked).append(module)
        report("RUNNING", emit=False)
    report("PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
