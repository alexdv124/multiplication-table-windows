#!/bin/sh
# From this directory, after lake build, run lake env sh replay.sh.
set -eu
for src in Window/*.lean Window/Middle/*.lean Window.lean; do
  mod=$(printf '%s' "${src%.lean}" | tr / .)
  lean -DwarningAsError=true --run Replay.lean "$mod"
done
