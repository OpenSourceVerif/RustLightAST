use isabelle_exported::{Bytes, RustLight as code};

pub fn parse(source: &[u8]) -> Option<(code::Symtab, code::Module)> {
    let input = Bytes::List::from_source(source);
    match code::parse_text(code::initial_symtab(), (&input).into()) {
        code::Option::Some(result) => Some(result),
        code::Option::None => None,
    }
}

pub fn print(symbols: code::Symtab, module: code::Module) -> Vec<u8> {
    let mut output = code::print_module(symbols, module);
    let mut bytes = Vec::new();
    while let Some(byte) = output.pop() {
        bytes.push(
            u8::try_from(code::frontend_byte_value(byte))
                .expect("RustLight printer returned a non-byte"),
        );
    }
    bytes
}
