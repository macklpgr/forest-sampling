#!/bin/sh
set -eu
lean=${LEAN_BIN:-lean}
: "${packages:?path to prebuilt .lake/packages required}"
LEAN_PATH=${objects:-.}
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
checklean() { nice -n 15 "$lean" -j1 "$@"; }
