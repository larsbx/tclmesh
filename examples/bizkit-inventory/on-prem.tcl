# Single-operator pilot. Run inside the buyer's trusted host.
set root [file dirname [file dirname [file dirname [file normalize [info script]]]]]
lappend auto_path $root
package require tclmesh
source [file join [file dirname [file normalize [info script]]] inventory-ir.tcl]

proc read_bytes {path {limit -1}} {
    set stream [open $path rb]
    try {
        if {$limit >= 0} {return [read $stream $limit]}
        return [read $stream]
    } finally {close $stream}
}

proc stock_snapshot {operation args} {
    switch -- $operation {
        transact {return [{*}[lindex $args 0]]}
        load {return $::snapshot}
        persist {
            if {[lindex $args 1] ne $::snapshot} {error "the pilot inventory snapshot is read-only"}
            return $::snapshot
        }
    }
    error "unknown inventory operation"
}

proc pilot {state operation args} {
    set actor buyer:inventory
    set deployment bizkit-onprem
    set credentials $state
    set device {}
    if {$operation eq "--airgap"} {
        if {[llength $args] < 5} {
            error "--airgap requires deployment, credentials directory, RTC device, TPM index and command"
        }
        lassign $args deployment credentials rtc index operation
        set device [list $rtc $index $credentials]
        set args [lrange $args 5 end]
    }
    set product inventory-availability
    set action Inventory::availability
    set store [tclmesh store create file [file join $state languages.tcl]]
    tclmesh language use-store $store
    tclmesh license configure [file join $state licenses.sqlite] $deployment \
        [file join $credentials payment.pub] [file join $credentials product.key] $device
    if {![tclmesh store exists $store pilot.language]} {
        if {$operation ne "initialize"} {error "initialize the on-prem language first"}
        set language [tclmesh language instantiate Inventory $actor [list decrypt:$product $action] \
            [list decrypt:$product inventory:read]]
        tclmesh store put $store pilot.language $language
    }
    set language [tclmesh store get $store pilot.language]
    switch -- $operation {
        initialize {
            if {[llength $args] != 0} {error "initialize takes no arguments"}
            return $language
        }
        renew {
            if {[llength $args] != 1} {error "renew requires a signed receipt file"}
            return [tclmesh license renew-receipt [read_bytes [lindex $args 0] 4097]]
        }
        check {
            set argc [llength $args]
            if {$argc ni {7 8}} {
                error "check requires request ID, merchant, item, unit, location, quantity, snapshot and optional format"
            }
            lassign $args request merchant item unit location quantity path format
            if {$argc == 8 && $format ni {source binary}} {error "expected source or binary format"}
            set snapshot [encoding convertfrom utf-8 [read_bytes $path]]
            if {[lsort [dict keys $snapshot]] ne {held item location merchant on_hand unit}} {
                error "invalid BizKit inventory snapshot"
            }
            set on_hand [dict get $snapshot on_hand]
            set held [dict get $snapshot held]
            foreach integer [list $on_hand $held $quantity] {
                if {![regexp {\A(0|[1-9][0-9]{0,15})\Z} $integer] || $integer > 9007199254740991} {
                    error "quantity must be an exact nonnegative JSON integer"
                }
            }
            if {$held > $on_hand || $quantity == 0} {error "invalid inventory quantity"}
            dict set snapshot available [expr {$on_hand - $held}]
            set ::snapshot $snapshot
            set artifact inventory.sealed
            if {$format eq "binary"} {set artifact inventory-binary.sealed}
            set sealed [read_bytes [file join $state $artifact]]
            set plaintext [tclmesh license decrypt $product $language $actor $request $sealed $format]
            if {$format eq "binary"} {
                set compiled [::inventory_ir::decode $plaintext]
            } else {
                set compiled [tclmesh compiler compile [encoding convertfrom utf-8 $plaintext]]
            }
            set manifest [tclmesh manifest install $compiled]
            set digest [dict get $manifest manifest_hash]
            tclmesh manifest activate bizkit-inventory-pilot 1 $digest
            set result [tclmesh action run $language bizkit-inventory-pilot $action stock_snapshot \
                [dict create actor_id $actor expected_manifest_hash $digest merchant $merchant item $item \
                     unit $unit location $location quantity $quantity]]
            return [dict get $result result available]
        }
        default {error "unknown pilot command"}
    }
}

if {[catch {pilot {*}$argv} result options]} {
    puts stderr [dict get $options -errorcode]
    exit 1
}
puts $result
