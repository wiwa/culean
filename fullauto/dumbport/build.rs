use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn run(cmd: &mut Command) {
    assert!(cmd.status().expect("start CMake").success(), "{cmd:?}");
}

fn entries(source: &str) -> impl Iterator<Item = &str> {
    source.lines().filter_map(|line| {
        let (_, entry) = line.split_once('(')?;
        entry.strip_suffix(')')
    })
}

fn main() {
    println!("cargo:rerun-if-changed=cuda");
    for var in [
        "CXX",
        "CUDACXX",
        "CUDAHOSTCXX",
        "CUDAARCHS",
        "CMAKE_GENERATOR",
        "CMAKE_GENERATOR_TOOLSET",
        "CUDA_PATH",
    ] {
        println!("cargo:rerun-if-env-changed={var}");
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut src = String::new();
    for (i, name) in entries(include_str!("cuda/tags.inc")).enumerate() {
        src += &format!("#[allow(dead_code)] pub const {name}: u32 = {i};\n");
    }
    for (i, row) in entries(include_str!("cuda/names.inc")).enumerate() {
        let id = row.split_once(", ").unwrap().0.to_uppercase();
        src += &format!("#[allow(dead_code)] pub const S_{id}: usize = {i};\n");
    }
    src += "pub const NAMES: &[&str] = &[\n";
    for row in entries(include_str!("cuda/names.inc")) {
        src += row.split_once(", ").unwrap().1;
        src += ",\n";
    }
    src += "];\npub const RESULTS: &[(u8, &str)] = &[\n";
    for row in entries(include_str!("cuda/errors.inc")) {
        src += &format!("({}),\n", row.split_once(", ").unwrap().1);
    }
    src += "];\n";
    fs::write(out.join("tags.rs"), src).unwrap();

    let build = out.join("native");
    let config = if cfg!(feature = "cuda") { "ON" } else { "OFF" };
    run(Command::new("cmake")
        .args(["--fresh", "-S", "cuda", "-B"])
        .arg(&build)
        .arg("-DCMAKE_BUILD_TYPE=Release")
        .arg(format!("-DCULEAN_CUDA={config}")));
    run(Command::new("cmake")
        .arg("--build")
        .arg(&build)
        .args(["--config", "Release"]));
    println!("cargo:rustc-link-search=native={}", build.display());
    println!("cargo:rustc-link-lib=dylib=culean_kernel");
    if env::var("CARGO_CFG_TARGET_FAMILY").unwrap() == "unix" {
        println!("cargo:rustc-link-arg=-Wl,-rpath,{}", build.display());
    }
}
