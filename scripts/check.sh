#!/bin/sh
# Type-check a single Lean file of this project without touching the build directory.
# Usage: scripts/check.sh EnhancedAreaLaws/Path/To/File.lean
# The options mirror `[leanOptions]` in lakefile.toml (in particular mathlib's style linters).
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.." || exit 1
exec lake env lean -Dpp.unicode.fun=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 "$@"
