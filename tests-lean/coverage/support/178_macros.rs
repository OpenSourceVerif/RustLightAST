use proc_macro::TokenStream;

#[proc_macro]
pub fn count(input: TokenStream) -> TokenStream {
    format!("{}usize", input.into_iter().count())
        .parse()
        .unwrap()
}
