//! Group a single RustLight_Frontend_Split export by Rust item, retaining
//! the generator's spelling, attributes, literals and original byte ranges.
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::PathBuf,
};
use syn::{spanned::Spanned, Item};

#[derive(Default)]
struct Unit {
    imports: BTreeSet<String>,
    items: Vec<String>,
}

fn group(module: &str) -> &'static str {
    match module {
        "RL_Ident"
        | "RL_Ops"
        | "RL_Types"
        | "RL_Syntax"
        | "RL_Syntax_Util"
        | "RustLight_Export_Setup" => "util",
        "Parser" | "Lexer" | "Parse_Types" | "Parse_Expr" | "Parse_Items" => "parser",
        "Printer" | "Expr_Precedence" => "printer",
        _ => "runtime",
    }
}

// The generated syntax util imports List::member, but compound_operator
// imports Set::member. Qualify only that expression path, never string data.
#[derive(Default)]
struct SetMembers(Vec<std::ops::Range<usize>>);
impl<'ast> syn::visit::Visit<'ast> for SetMembers {
    fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
        if path.path.is_ident("member") {
            self.0.push(path.span().byte_range());
        }
        syn::visit::visit_expr_path(self, path);
    }
}
// Stage 1 may qualify a type or a call at its point of use. Rebase the
// module segment after collecting all owners, including later declarations.
// Visiting Rust paths leaves comments, literals and local names untouched.
struct QualifiedPaths<'a> {
    owners: &'a BTreeMap<String, &'static str>,
    edits: BTreeMap<usize, (usize, &'static str)>,
}

impl<'ast> syn::visit::Visit<'ast> for QualifiedPaths<'_> {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        let segments = &path.segments;
        if segments.len() >= 3 && segments[0].ident == "crate" {
            let module = &segments[1].ident;
            let name = &segments[2].ident;
            if group(&module.to_string()) != "runtime" {
                let key = format!("{module}::{name}");
                let &dest = self
                    .owners
                    .get(&key)
                    .unwrap_or_else(|| panic!("missing owner of {key}"));
                let pos = module.span().byte_range();
                self.edits.insert(pos.start, (pos.end, dest));
            }
        }
        syn::visit::visit_path(self, path);
    }
}

fn rebase_paths(mut code: String, owners: &BTreeMap<String, &'static str>) -> String {
    let parsed = syn::parse_file(&code).expect("invalid grouped source");
    let mut paths = QualifiedPaths {
        owners,
        edits: BTreeMap::new(),
    };
    syn::visit::Visit::visit_file(&mut paths, &parsed);
    for (start, (end, dest)) in paths.edits.into_iter().rev() {
        code.replace_range(start..end, dest);
    }
    code
}

fn main() {
    let mut args = env::args_os().skip(1).map(PathBuf::from);
    let src = args.next().expect("split package").join("src");
    let dst = args.next().expect("empty destination");
    assert!(args.next().is_none());
    assert!(!dst.exists(), "refuse to overwrite {}", dst.display());
    let out = dst.join("src");
    fs::create_dir_all(out.join("runtime")).unwrap();
    let mut units = BTreeMap::<&str, Unit>::new();
    let mut owners = BTreeMap::new();
    let mut origin = String::from("source\tstart\tend\tmodule\n");
    let mut readonly = BTreeSet::new();
    let root = syn::parse_file(&fs::read_to_string(src.join("lib.rs")).unwrap()).unwrap();
    for module in root.items {
        let Item::Mod(m) = module else {
            panic!("unknown split crate root item")
        };
        assert!(m.content.is_none());
        let name = m.ident.to_string();
        let path = src.join(format!("{name}.rs"));
        let source = fs::read_to_string(&path).unwrap();
        let parsed = syn::parse_file(&source).unwrap();
        let target = group(&name);
        if target == "runtime" {
            let raw = source.starts_with("// @isabelle2rust:raw_code_module");
            let unit = units.entry(target).or_default();
            if raw {
                fs::copy(&path, out.join("runtime").join(path.file_name().unwrap())).unwrap();
                unit.items.push(format!("pub mod {name};"));
                assert!(readonly.insert(name.clone()), "duplicate raw module {name}");
            } else {
                assert!(parsed.attrs.is_empty() && !source.contains("@isabelle2rust:"));
                unit.items
                    .push(format!("pub mod {name} {{\n{}\n}}", source.trim_end()));
            }
            origin.push_str(&format!("{name}.rs\t0\t{}\t{target}\n", source.len()));
            continue;
        }
        assert!(parsed.attrs.is_empty() && !source.contains("@isabelle2rust:"));
        for item in parsed.items {
            let range = item.span().byte_range();
            let text = &source[range.clone()];
            let def = match &item {
                Item::Enum(v) => Some(&v.ident),
                Item::Struct(v) => Some(&v.ident),
                Item::Type(v) => Some(&v.ident),
                _ => None,
            };
            let dest = if target == "util" && def.is_some() {
                "ast"
            } else {
                target
            };
            if let Item::Use(_) = item {
                if text == "use crate::Set::member;" && name == "RL_Ops" {
                    continue;
                }
                units
                    .entry(target)
                    .or_default()
                    .imports
                    .insert(text.to_string());
                if target == "util" {
                    units
                        .entry("ast")
                        .or_default()
                        .imports
                        .insert(text.to_string());
                }
                continue;
            }
            let id = match &item {
                Item::Fn(f) => Some(&f.sig.ident),
                Item::Impl(_) => None,
                _ => Some(def.expect("unclassified exported declaration")),
            };
            if let Some(id) = id {
                assert!(owners.insert(format!("{name}::{id}"), dest).is_none());
            }
            origin.push_str(&format!(
                "{name}.rs\t{}\t{}\t{dest}\n",
                range.start, range.end
            ));
            let mut code = text.to_string();
            if name == "RL_Ops" {
                let mut members = SetMembers::default();
                syn::visit::Visit::visit_item(&mut members, &item);
                for pos in members.0.into_iter().rev() {
                    code.replace_range(
                        pos.start - range.start..pos.end - range.start,
                        "crate::Set::member",
                    );
                }
            }
            units.entry(dest).or_default().items.push(code);
        }
    }
    // Keep each runtime implementation byte-for-byte and require review
    // even when the membership changes without changing the module count.
    assert_eq!(
        readonly,
        ["Bytes", "RustLight_Index", "Rust_Char", "Rust_Numbers"]
            .map(String::from)
            .into(),
        "review raw module changes"
    );
    for (module, unit) in units {
        let mut uses = BTreeSet::new();
        if module == "util" {
            uses.insert("use crate::ast::*;".to_owned());
        }
        for line in unit.imports {
            if let Some(key) = line
                .strip_prefix("use crate::")
                .and_then(|x| x.strip_suffix(';'))
            {
                if let Some(&dest) = owners.get(key) {
                    if dest != module && module != "ast" {
                        let (_, id) = key.split_once("::").unwrap();
                        uses.insert(format!("use crate::{dest}::{id};"));
                    }
                    continue;
                }
                assert_eq!(
                    group(key.split("::").next().unwrap()),
                    "runtime",
                    "unexpected import {key}"
                );
            }
            if module != "ast"
                || matches!(
                    line.as_str(),
                    "use crate::Bytes::List;"
                        | "use crate::RustLight::Option;"
                        | "use num_bigint::*;"
                        | "use std::rc::Rc;"
                )
            {
                uses.insert(line);
            }
        }
        let code = format!(
            "{}\n\n{}\n",
            uses.into_iter().collect::<Vec<_>>().join("\n"),
            unit.items.join("\n\n")
        );
        let code = rebase_paths(code, &owners);
        fs::write(out.join(format!("{module}.rs")), code.trim_start()).unwrap();
    }
    fs::write(out.join("lib.rs"),"pub mod ast;\npub mod util;\npub mod parser;\npub mod printer;\npub mod runtime;\npub use runtime::*;\n").unwrap();
    fs::write(dst.join("ORIGIN.tsv"), origin).unwrap();
    fs::copy(
        src.parent().unwrap().join("Cargo.toml"),
        dst.join("Cargo.toml"),
    )
    .unwrap();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rebase_types_calls_and_patterns_only() {
        let owners = BTreeMap::from([
            ("RL_Syntax::Pat".to_owned(), "ast"),
            ("RL_Syntax::inspect".to_owned(), "util"),
        ]);
        let src = r#"// crate::RL_Syntax::Pat
fn f(x: Option<crate::RL_Syntax::Pat>) {
    if let Some(crate::RL_Syntax::Pat::PWild) = x {
        crate::RL_Syntax::inspect("crate::RL_Syntax::Pat", crate::Bytes::List::new());
    }
}"#;
        let expected = r#"// crate::RL_Syntax::Pat
fn f(x: Option<crate::ast::Pat>) {
    if let Some(crate::ast::Pat::PWild) = x {
        crate::util::inspect("crate::RL_Syntax::Pat", crate::Bytes::List::new());
    }
}"#;
        assert_eq!(rebase_paths(src.to_owned(), &owners), expected);
    }

    #[test]
    #[should_panic(expected = "missing owner of RL_Syntax::Unknown")]
    fn reject_unclassified_paths() {
        rebase_paths(
            "fn f(x: crate::RL_Syntax::Unknown) {}".into(),
            &BTreeMap::new(),
        );
    }
}
