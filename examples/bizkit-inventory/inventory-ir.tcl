# Versioned binary envelope for TclMesh's canonical, precompiled inventory IR.
namespace eval ::inventory_ir {
    variable magic "TCLMESH-BIZKIT-IR-1\x00"
}

proc ::inventory_ir::encode {manifest} {
    variable magic
    set payload [encoding convertto utf-8 [tclmesh manifest canonical $manifest]]
    return [binary format a*Ia* $magic [string length $payload] $payload]
}

proc ::inventory_ir::decode {bytes} {
    variable magic
    set offset [string length $magic]
    if {[binary scan $bytes a${offset}Iu header length] != 2 || $header ne $magic ||
        $length != [string length $bytes] - $offset - 4} {
        error "invalid compiled inventory envelope"
    }
    set manifest [encoding convertfrom utf-8 [string range $bytes [expr {$offset + 4}] end]]
    if {[encode $manifest] ne $bytes} {error "noncanonical compiled inventory manifest"}
    return $manifest
}
