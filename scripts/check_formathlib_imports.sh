#!/bin/sh
# Check that the general results in EnhancedAreaLaws/ForMathlib do not import the thesis:
# a file there may import mathlib and other files of EnhancedAreaLaws/ForMathlib only.
# Usage: scripts/check_formathlib_imports.sh
cd "$(dirname "$0")/.." || exit 1
bad=$(grep -rnE '^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+(all[[:space:]]+)?EnhancedAreaLaws([.[:space:]]|$)' \
    --include='*.lean' EnhancedAreaLaws/ForMathlib |
  grep -vE 'import[[:space:]]+(all[[:space:]]+)?EnhancedAreaLaws\.ForMathlib\.')
if [ -n "$bad" ]; then
  echo "Files in EnhancedAreaLaws/ForMathlib must not import the thesis:"
  echo "$bad"
  exit 1
fi
echo "EnhancedAreaLaws/ForMathlib does not import the thesis."
