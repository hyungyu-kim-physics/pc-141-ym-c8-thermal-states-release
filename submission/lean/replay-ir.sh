#!/usr/bin/env bash
set -eu
mods=$(cat modules.txt)
lean --run KernelIR.lean $mods
