"""Run the strict final DAG, preserving its full log with concise live output."""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
command = [sys.executable, str(ROOT / "audit/build_selected.py"), "--jobs", "1", "PaperIVFinalAudit"]
process = subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    text=True, bufsize=1)
with (ROOT / "logs/final-build-progress.log").open("w") as log:
    for line in process.stdout:
        log.write(line)
        log.flush()
        try:
            row = json.loads(line)
        except json.JSONDecodeError:
            print(line, end="", flush=True)
            continue
        if row.get("status") == "REUSED":
            if row.get("complete", 0) % 100 == 0:
                print(json.dumps({"current_receipts_checked": row["complete"], "total": row["total"]}), flush=True)
        else:
            print(line, end="", flush=True)
return_code = process.wait()
print(json.dumps({"final_build_exit_code": return_code}), flush=True)
sys.exit(return_code)
