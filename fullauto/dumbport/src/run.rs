use crate::image::*;
use std::ffi::{c_char, CStr};

#[repr(C)]
pub struct Config {
    pub gpu: u32,
    pub prelude: u32,
    pub depth: u32,
    pub steps: u32,
    pub scratch: u32, // words per active thread
    pub batch: u32,
    pub stack: u32, // bytes per CUDA thread
}

#[repr(C)]
struct View {
    nodes: *const Node,
    words: *const u32,
    decls: *const Decl,
    rules: *const Rule,
    units: *const Unit,
    lookup: *const u32,
    symbols: *const u32,
    nnodes: u32,
    nwords: u32,
    ndecls: u32,
    nrules: u32,
    nunits: u32,
    nnames: u32,
    nsymbols: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Report {
    pub code: u32,
    pub steps: u32,
    pub depth: u32,
    pub used: u32,
    pub at: u32,
}

const _: () = {
    use std::mem::size_of;
    assert!(size_of::<Node>() == 20 && size_of::<Decl>() == 48 && size_of::<Rule>() == 12);
    assert!(size_of::<Unit>() == 8 && size_of::<Config>() == 28 && size_of::<Report>() == 20);
    assert!(size_of::<View>() == if size_of::<usize>() == 8 { 88 } else { 56 });
};

extern "C" {
    fn culean_check(image: *const View, cfg: *const Config, reports: *mut Report) -> *const c_char;
}

pub fn check(im: &Image, cfg: &Config) -> Read<Vec<Report>> {
    let view = View {
        nodes: im.nodes.as_ptr(),
        words: im.words.as_ptr(),
        decls: im.decls.as_ptr(),
        rules: im.rules.as_ptr(),
        units: im.units.as_ptr(),
        lookup: im.lookup.as_ptr(),
        symbols: im.symbols.as_ptr(),
        nnodes: length(im.nodes.len())?,
        nwords: length(im.words.len())?,
        ndecls: length(im.decls.len())?,
        nrules: length(im.rules.len())?,
        nunits: length(im.units.len())?,
        nnames: length(im.lookup.len())?,
        nsymbols: length(im.symbols.len())?,
    };
    let mut reports = vec![
        Report {
            code: NONE,
            steps: 0,
            depth: 0,
            used: 0,
            at: NONE
        };
        im.units.len()
    ];
    // SAFETY: all addresses refer to contiguous, repr(C) records. The native
    // call synchronizes before returning and writes one report per unit.
    let err = unsafe { culean_check(&view, cfg, reports.as_mut_ptr()) };
    if !err.is_null() {
        // Native errors point to a static message owned by the library.
        return Err(Failure(
            3,
            unsafe { CStr::from_ptr(err) }
                .to_string_lossy()
                .into_owned(),
        ));
    }
    for (r, u) in reports.iter().zip(&im.units) {
        if r.code as usize >= RESULTS.len() || !(u.begin..u.end).contains(&r.at) {
            return Err(Failure(3, "missing or invalid kernel result".into()));
        }
    }
    Ok(reports)
}
