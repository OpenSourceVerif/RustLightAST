use isabelle_exported::{
    Bytes::List,
    Parser::parse_text,
    Printer::print_module,
    RL_Ident::{Symtab, initial_symtab},
    RL_Syntax::Module,
    RustLight::Option as HolOption,
};

pub fn parse(source: &[u8]) -> Option<(Symtab, Module)> {
    let input = List::from_source(source);
    match parse_text(initial_symtab(), (&input).into()) {
        HolOption::Some(result) => Some(result),
        HolOption::None => None,
    }
}

pub fn print(symbols: Symtab, module: Module) -> Vec<u8> {
    let mut output = print_module(symbols, module);
    let mut bytes = Vec::new();
    while let Some(byte) = output.pop() {
        bytes.push(byte);
    }
    bytes
}
