#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
if [[ ${1:-} == --clean ]]; then
  packages=$(realpath -e .lake/packages)
  work=$(mktemp -d "$PWD/.lake/rebuild.XXXXXXXX")
  mkdir "$work/.lake"
  cp -R Canard *.lean lean-toolchain lakefile.toml lake-manifest.json comparator.json \
    *.sh *.md formalization.yaml verified-targets.txt "$work/"
  printf 'Clean build directory: %s\n' "${work##*/}"
  ln -s "$packages" "$work/.lake/packages"
  cd "$work"
fi
cmp lean-toolchain .lake/packages/mathlib/lean-toolchain
while read -r name rev; do
  dir=".lake/packages/$name"
  [[ $rev =~ ^[a-f0-9]{40}$ && $(git -C "$dir" rev-parse HEAD) == "$rev" ]]
  if [[ ${1:-} == --clean && ( -w $dir || -w $dir/.lake/build ) ]]; then
    echo "Expected read-only dependency: $name" >&2
    exit 1
  fi
done < <(jq -r '.packages[] | "\(.name) \(.rev)"' lake-manifest.json)
jq -e '.challenge_module == "Challenge" and .solution_module == "Solution" and
       .permitted_axioms == ["propext", "Quot.sound", "Classical.choice"] and
       (.theorem_names | length > 0)' comparator.json >/dev/null
chal_lines=$(wc -l < Challenge.lean)
chal_bytes=$(wc -c < Challenge.lean)
(( chal_lines <= 1000 && chal_bytes <= 102400 ))
python3 - <<'PY'
import pathlib, re, sys
pat = re.compile(r'\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool)\b')
def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == '--':
            j = src.find('\n', i)
            i = n if j == -1 else j
            continue
        if src[i:i+2] == '/-':
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return ''.join(out)
bad = False
for path in [pathlib.Path("Solution.lean")] + sorted(pathlib.Path("Canard").glob("*.lean")):
    for lineno, line in enumerate(strip_comments(path.read_text()).splitlines(), 1):
        if pat.search(line):
            print(f"{path}:{lineno}: {line}")
            bad = True
for lineno, line in enumerate(strip_comments(pathlib.Path("Challenge.lean").read_text()).splitlines(), 1):
    m = pat.search(line)
    if m and m.group(1) != "sorry":
        print(f"Challenge.lean:{lineno}: {line}")
        bad = True
sys.exit(1 if bad else 0)
PY
mapfile -t targets < <(jq -r '.theorem_names[]' comparator.json)
lake build Challenge
lake build Solution
lake env lean --run Audit.lean "${targets[@]}"
for source in Challenge.lean Canard/*.lean Solution.lean; do
  module=${source%.lean}
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "${module//\//.}"
done
