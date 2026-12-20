#!/bin/bash
# Checks that the definitions block of Challenge.lean is byte-identical to PlasticCarry/Defs.lean.
cd "$(dirname "$0")/.."
a=$(sed -n '/^-- BEGIN DEFINITIONS/,/^-- END DEFINITIONS/p' Challenge.lean | shasum -a 256 | cut -d' ' -f1)
b=$(sed -n '/^-- BEGIN DEFINITIONS/,/^-- END DEFINITIONS/p' PlasticCarry/Defs.lean | shasum -a 256 | cut -d' ' -f1)
if [ "$a" = "$b" ]; then echo "DEFS IDENTICAL sha256=$a"; else echo "DEFS DIFFER $a $b"; exit 1; fi
