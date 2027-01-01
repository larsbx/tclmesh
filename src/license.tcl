# Trusted adapter API. Authenticating actor and configuring key paths are
# deployment privileges, just as for the TclMesh release adapter.
namespace eval ::tclmesh::license {
    variable configuration {}
    variable driver [file normalize [file join [file dirname [info script]] .. backends license license.py]]
    namespace export configure renew renew-receipt decrypt
    namespace ensemble create
}

proc ::tclmesh::license::_error {code} {
    return -code error -errorcode [list TCLMESH LICENSE $code] "licensed product request failed: $code"
}

proc ::tclmesh::license::_identifier {value} {
    if {![regexp {\A[A-Za-z0-9][A-Za-z0-9._:@/-]{0,159}\Z} $value]} {
        _error REQUEST_FORMAT
    }
}

proc ::tclmesh::license::_invoke {command settings arguments {input {}}} {
    variable driver
    if {[catch {
        exec -keepnewline python3 -B $driver $command {*}[lrange $settings 0 1] \
            {*}[lindex $settings 4] {*}$arguments << $input
    } response]} {
        _error SERVICE_UNAVAILABLE
    }
    if {[regexp {\Aok ([A-Za-z0-9+/=]*)\n\Z} $response -> value]} {
        return $value
    }
    if {[regexp {\Aerror ([A-Z_]+)\n\Z} $response -> error]} {
        _error $error
    }
    _error SERVICE_UNAVAILABLE
}

proc ::tclmesh::license::configure {database deployment payment_public_key product_key {device {}}} {
    variable configuration
    _identifier $deployment
    if {$database eq "" || $payment_public_key eq "" || $product_key eq ""} {
        _error CONFIGURATION
    }
    if {$device ne ""} {
        if {[llength $device] != 3} {_error CONFIGURATION}
        lassign $device rtc index credentials
        if {![regexp {\A/dev/rtc[0-9]+\Z} $rtc] || ![regexp {\A0x01[0-9a-f]{6}\Z} $index]} {
            _error CONFIGURATION
        }
        set device [list --device $rtc $index [file normalize $credentials]]
    }
    set settings [list [file normalize $database] $deployment \
        [file normalize $payment_public_key] [file normalize $product_key] $device]
    _invoke init $settings {}
    set configuration $settings
    return
}

proc ::tclmesh::license::renew {message signature} {
    variable configuration
    if {$configuration eq ""} {_error CONFIGURATION}
    set input "[binary encode base64 $message]\n[binary encode base64 $signature]\n"
    return [_invoke renew $configuration [list [lindex $configuration 2]] $input]
}

proc ::tclmesh::license::renew-receipt {packet} {
    if {[string length $packet] > 4096 ||
        ![regexp {\A([A-Za-z0-9+/=]+)\n([A-Za-z0-9+/=]+)\n\Z} $packet -> message signature] ||
        [catch {binary decode base64 -strict $message} message] ||
        [catch {binary decode base64 -strict $signature} signature]} {
        _error PAYMENT_FORMAT
    }
    return [renew $message $signature]
}

proc ::tclmesh::license::decrypt {license_id language_id actor request ciphertext {format {}}} {
    variable configuration
    if {$configuration eq ""} {_error CONFIGURATION}
    _identifier $license_id
    _identifier $request
    set language [::tclmesh::language describe $language_id]
    if {$actor eq "" || $actor ne [dict get $language holder] ||
        "decrypt:$license_id" ni [dict get $language commands] ||
        "decrypt:$license_id" ni [dict get $language capabilities]} {
        _error AUTHORITY
    }
    set input "[binary encode base64 $ciphertext]\n"
    set seen {}
    while {1} {
        set id [dict get $language id]
        if {$id in $seen || [dict get $language status] ne "active"} {_error AUTHORITY}
        lappend seen $id
        set subject [binary encode base64 [encoding convertto utf-8 [dict get $language holder]]]
        append input "[binary encode base64 [encoding convertto utf-8 $id]] $subject\n"
        set parent [dict get $language parent]
        if {$parent eq ""} {break}
        set language [::tclmesh::language describe $parent]
    }
    set arguments [list [lindex $configuration 3] $license_id $request]
    if {$format ne ""} {
        if {$format ni {source binary}} {_error REQUEST_FORMAT}
        lappend arguments $format
    }
    set result [_invoke decrypt $configuration $arguments $input]
    return [binary decode base64 -strict $result]
}
