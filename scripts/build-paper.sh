#!/usr/bin/env bash
# Build paper/lean-formalizations.pdf from its Markdown source.
# Needs pandoc and xelatex. The Lua filter lets long Lean names break across
# lines. The text font is the static STIX Two from TeX Live, because XeTeX does
# not get a bold face from the variable font that ships with macOS.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT/paper"

pandoc lean-formalizations.md \
  --standalone \
  --pdf-engine=xelatex \
  --lua-filter="$ROOT/scripts/breakable-code.lua" \
  -V geometry:margin=1in \
  -V fontsize=11pt \
  -V colorlinks=true \
  -V mainfont="STIXTwoText" \
  -V mainfontoptions="Extension=.otf,UprightFont=*-Regular,BoldFont=*-Bold,ItalicFont=*-Italic,BoldItalicFont=*-BoldItalic" \
  -V mathfont="STIXTwoMath-Regular.otf" \
  -V monofont="Menlo" \
  -V monofontoptions="Scale=0.8" \
  -o lean-formalizations.pdf
echo "wrote paper/lean-formalizations.pdf"
