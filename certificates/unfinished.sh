#!/usr/bin/env bash
# Holmake links a script as NAME.artScript.sml while it writes NAME.art. One left over is from a stopped run: its article is cut
# short, and the reader would accept what there is of it, so the certificate would say less than it seems to. Fails if DIR has one.
#
# usage: unfinished.sh DIR
found=$(find "$1" -maxdepth 1 -name '*.artScript.sml')
[ -z "$found" ] && exit 0
echo "left by a stopped run, so their articles (NAME.art, and NAME.ot.art if there is one) are incomplete; remove both:" >&2
echo "$found" >&2
exit 1
