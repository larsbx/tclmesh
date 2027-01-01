# Seller-side build. Write the precompiled IR for sealing with license.py.
if {[llength $argv] != 1} {
    puts stderr "usage: tclsh compile-inventory.tcl SOURCE"
    exit 2
}
set example [file dirname [file normalize [info script]]]
lappend auto_path [file dirname [file dirname $example]]
package require tclmesh
source [file join $example inventory-ir.tcl]
set stream [open [lindex $argv 0] rb]
try {
    set source [encoding convertfrom utf-8 [read $stream]]
} finally {close $stream}
fconfigure stdout -translation binary
puts -nonewline stdout [::inventory_ir::encode [tclmesh compiler compile $source]]
