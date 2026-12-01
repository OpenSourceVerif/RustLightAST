use isabelle_exported::{Bytes, RustLight as code};
use num_bigint::BigInt;

pub fn parse(source: &[u8]) -> Option<(code::Symtab, code::Module)> {
    let input = source.iter().rev().fold(Bytes::List::nil(), |tail, byte| {
        Bytes::List::cons(code::frontend_byte(BigInt::from(*byte)), tail)
    });
    match code::parse_module(code::initial_symtab(), input) {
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
