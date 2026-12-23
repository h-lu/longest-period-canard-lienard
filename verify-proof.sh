#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
mapfile -t targets < verified-targets.txt
(( ${#targets[@]} > 0 ))
lake build Solution
stream=$(mktemp --suffix=.ndjson .lake/verified.XXXXXXXX)
printf 'Exporting %s targets to %s\n' "${#targets[@]}" "$stream"
lake env leanexport Solution -- "${targets[@]}" > "$stream"
sha256sum "$stream"
lake env con-ron --verified --jobs=1 --progress=50000 "$stream"
