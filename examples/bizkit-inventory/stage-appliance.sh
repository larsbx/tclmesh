#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    printf 'usage: %s NEW_DIRECTORY\n' "$0" >&2
    exit 2
fi
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
destination=$1

# Require a new tree so seller files from an earlier build cannot survive.
mkdir -- "$destination"
mkdir -p -- "$destination/backends/license" "$destination/examples/bizkit-inventory"
cp -- "$repo/pkgIndex.tcl" "$repo/LICENSE" "$destination/"
cp -R -- "$repo/src" "$destination/"
cp -- "$repo/backends/license/license.py" "$repo/backends/license/appliance.py" \
    "$destination/backends/license/"
cp -- "$repo/examples/bizkit-inventory/on-prem.tcl" "$repo/examples/bizkit-inventory/inventory-ir.tcl" \
    "$destination/examples/bizkit-inventory/"
