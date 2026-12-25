use proc_macro::TokenStream;

#[proc_macro_derive(Name)]
pub fn name(item: TokenStream) -> TokenStream {
    let text = item.to_string();
    let name = text
        .split_whitespace()
        .last()
        .unwrap()
        .trim_matches(';')
        .to_string();
    format!("impl Name for {name} {{ fn name() -> &'static str {{ \"{name}\" }} }}")
        .parse()
        .unwrap()
}
