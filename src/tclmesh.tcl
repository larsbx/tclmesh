namespace eval ::tclmesh {
    variable version 0.2.0
}

set ::tclmesh::here [file dirname [info script]]
foreach file {
    store.tcl
    audit.tcl
    manifest.tcl
    compiler.tcl
    action.tcl
    effect.tcl
    macro.tcl
    deontic.tcl
    language.tcl
    workflow.tcl
    private.tcl
    views.tcl
    certificate.tcl
    range.tcl
    tfhe.tcl
    release.tcl
    release_policy.tcl
    license.tcl
} {
    source [file join $::tclmesh::here $file]
}
unset ::tclmesh::here

namespace eval ::tclmesh {
    namespace ensemble create -command ::tclmesh -map {
        store    ::tclmesh::store
        audit    ::tclmesh::audit
        manifest ::tclmesh::manifest
        compiler ::tclmesh::compiler
        action   ::tclmesh::action
        effect   ::tclmesh::effect
        macro    ::tclmesh::macro
        deontic  ::tclmesh::deontic
        language ::tclmesh::language
        workflow ::tclmesh::workflow
        private  ::tclmesh::private
        views    ::tclmesh::views
        certificate ::tclmesh::certificate
        range    ::tclmesh::range
        release  ::tclmesh::release
        license  ::tclmesh::license
    }
}

package provide tclmesh 0.2.0
