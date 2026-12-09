#!/bin/sh
set -eu
cd "$(dirname "$0")"
for name in distinct_rows total_prism angular_chain angular_budget count_gap count_family; do
    method=prove
    if [ "$name" = "count_gap" ]; then method=farkas; fi
    certo lint "$name.py" --json > "$name.lint.json"
    certo "$method" "$name.py" --cert "$name.cert.json" --json --brief > "$name.run.json"
    if [ "$method" = "farkas" ]; then
        certo verify "$name.cert.json" --spec "$name.py" --complete --json --brief > "$name.verify.json"
    else
        certo verify "$name.cert.json" --spec "$name.py" --json --brief > "$name.verify.json"
    fi
done
