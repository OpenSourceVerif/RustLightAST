from pathlib import Path

p = Path("gen/Rust_Bytes.thy")
s = p.read_text()


def add(before, after):
    global s
    assert s.count(before) == 1, before
    s = s.replace(before, after)


add("enum Repr<T> {", "enum Repr<T> {\n    Blocks(Blocks<T>),")
add(
    "Repr::Nil => Repr::Nil,",
    """Repr::Nil => Repr::Nil,
            Repr::Blocks(q) => Repr::Blocks(Blocks{data:q.data.clone(),start:q.start,end:q.end}),""",
)
add(
    "Repr::Nil => None,",
    """Repr::Nil => None,
            Repr::Blocks(q) => { if q.start==q.end{return None;} let i=q.start; q.start+=1; Some(q.get(i).clone()) },""",
)
add(
    "Repr::Cons(_) => None,",
    "Repr::Blocks(q) if q.start == q.end => Some(&[]),\n            Repr::Cons(_) | Repr::Blocks(_) => None,",
)
add(
    "pub struct List<T>(Repr<T>);",
    "pub struct List<T>(Repr<T>);\n" + Path("indexed.rs").read_text(),
)
p.write_text(s)
p = Path("gen/Export_Validation.thy")
s = p.read_text()
add(
    "export_code validate_closed",
    r"""code_printing
  constant length \<rightharpoonup> (Rust) "crate::Bytes::llen"
| constant List.nth \<rightharpoonup> (Rust) "crate::Bytes::lread"
| constant List.list_update \<rightharpoonup> (Rust) "crate::Bytes::lwrite"
| constant List.append \<rightharpoonup> (Rust) "crate::Bytes::lapp"
| constant List.take \<rightharpoonup> (Rust) "crate::Bytes::ltake"
| constant List.drop \<rightharpoonup> (Rust) "crate::Bytes::ldrop"
export_code validate_closed""",
)
p.write_text(s)
