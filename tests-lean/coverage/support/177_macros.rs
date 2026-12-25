use proc_macro::TokenStream;

#[proc_macro_attribute]
pub fn plus_one(_args: TokenStream, item: TokenStream) -> TokenStream {
    item.to_string().replace("4", "4 + 1").parse().unwrap()
}
