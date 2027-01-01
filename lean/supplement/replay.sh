#!/bin/sh
# Use a matching prebuilt Mathlib. All local proof declarations are checked
# from source. Grouping avoids repeated loading of the same large imports.
set -eu
packages=${1:?Usage: ./replay.sh /absolute/path/to/.lake/packages}
case "$packages" in /*) ;; *) echo "Use an absolute packages path" >&2; exit 2 ;; esac
cd "$(dirname "$0")"
objects=$(mktemp -d "$PWD/.objects.XXXXXXXX")
trap 'rm -rf -- "$objects"' EXIT
. ./env.sh
checklean --version
bundle() {
  name=$1
  dependency=$2
  shift 2
  file="$objects/$name.lean"
  {
    if [ "$dependency" != none ]; then printf 'import %s\n' "$dependency"; fi
    for m in "$@"; do grep '^import Mathlib\.' "$m.lean" || true; done | LC_ALL=C sort -u
    for m in "$@"; do
      printf '\n-- %s.lean\n' "$m"
      sed '/^import /d' "$m.lean"
    done
  } > "$file"
  printf 'Checking %s\n' "$*"
  checklean -DwarningAsError=true -R "$objects" -o "$objects/$name.olean" "$file"
}
bundle HeapModel none Queue Replay Orbit Travel Tape Runs Blocks Bijection Renewal Stopping
bundle Probability HeapModel Laws Weights Sampler RawWeights Letters StackLaw
bundle Sampling Probability Absorption Position Concrete Bridge Advance Cut EraseSound SaveSound Soundness Decode Identification Catalogue BuildErase BuildSave Completeness Theorems
bundle Graph Sampling Endpoints Branches Shortest PlanOrder CycleModel GraphCatalogue Saved GraphSampling GraphCost Multigraph
{ echo "import Graph"; sed "/^import /d" Audit.lean; } > "$objects/Check.lean"
if ! checklean -DwarningAsError=true "$objects/Check.lean" > "$objects/axioms.txt"; then
  cat "$objects/axioms.txt" >&2
  exit 1
fi
cat "$objects/axioms.txt"
if grep -E 'sorryAx|nativeDecide|ofReduceBool|ofReduceNat' "$objects/axioms.txt"; then
  echo 'Unexpected proof dependency' >&2
  exit 1
fi
