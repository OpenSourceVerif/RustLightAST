import RustLight.Frontend.Parser

/-!
# The standard library in Rust

Isabelle does not have this file. These items are in the tables of every crate,
under paths that begin with `::std`, where no item of a crate can be. A name of a
program means one of them only if the program has no item of that name. What the
functions need of the semantics is in `Library/Signatures.lean`; the functions of
`::std::intrinsics` do not exist in Rust.
-/

namespace RustLight

/-- The modules that are written as they are: each file is the inside of a module. -/
def prelude_modules : List (String × String) := [
  ("option", include_str "rust/option.rs"),
  ("result", include_str "rust/result.rs"),
  ("ops", include_str "rust/ops.rs"),
  ("iter", include_str "rust/iter.rs"),
  ("clone", include_str "rust/clone.rs"),
  ("clone_from", include_str "rust/clone_from.rs"),
  ("convert", include_str "rust/convert.rs"),
  ("try_from", include_str "rust/try_from.rs"),
  ("try_from_int", include_str "rust/try_from_int.rs"),
  ("cmp", include_str "rust/cmp.rs"),
  ("marker", include_str "rust/marker.rs"),
  ("default", include_str "rust/default.rs"),
  ("mem", include_str "rust/mem.rs"),
  ("ffi", include_str "rust/ffi.rs"),
  ("hint", include_str "rust/hint.rs"),
  ("pin", include_str "rust/pin.rs"),
  ("boxed", include_str "rust/boxed.rs"),
  ("alloc", include_str "rust/alloc.rs"),
  ("panic", include_str "rust/panic.rs"),
  ("cell", include_str "rust/cell.rs"),
  ("rc", include_str "rust/rc.rs"),
  ("num", include_str "rust/num.rs"),
  ("ptr", include_str "rust/ptr.rs"),
  ("const_ptr", include_str "rust/const_ptr.rs"),
  ("mut_ptr", include_str "rust/mut_ptr.rs"),
  ("char", include_str "rust/char.rs"),
  ("str", include_str "rust/str.rs"),
  ("string", include_str "rust/string.rs"),
  ("slice", include_str "rust/slice.rs"),
  ("array", include_str "rust/array.rs"),
  ("vec", include_str "rust/vec.rs")]

/-- The methods of all integers, for the type `INT` of `BITS` bits and `SIZE` bytes. -/
def integer_source : String := include_str "rust/templates/int.rs"

def unsigned_source : String := include_str "rust/templates/int_unsigned.rs"

/-- `UNSIGNED` is the type without a sign. -/
def signed_source : String := include_str "rust/templates/int_signed.rs"

/-! ## Atomics

A program has one thread, so an atomic access is an access through an `UnsafeCell`, and
its ordering does nothing but refuse what makes no sense. The module is only there for a
program that has the name `atomic`. -/

def atomic_source : String := include_str "rust/templates/atomic.rs"

def atomic_items : String :=
  let fetch := fun (value : String) (name body : String) =>
    s!"pub fn fetch_{name}(&self, val: {value}, order: Ordering) -> {value} \{ unsafe \{ let p: *mut {value} = self.v.get(); " ++
      s!"let old: {value} = ::std::ptr::read(p); ::std::ptr::write(p, {body}); old } }"
  let tagged := fun (name body : String) =>
    s!"pub fn fetch_{name}(&self, val: usize, order: Ordering) -> *mut T \{ unsafe \{ let p: *mut *mut T = self.v.get(); " ++
      s!"let old: *mut T = ::std::ptr::read(p); ::std::ptr::write(p, {body}); old } }"
  let logic := [("and", "old & val"), ("nand", "!(old & val)"), ("or", "old | val"), ("xor", "old ^ val")]
  let numbers := [("add", "old.wrapping_add(val)"), ("sub", "old.wrapping_sub(val)"), ("max", "old.max(val)"), ("min", "old.min(val)")]
  let item := fun (head bounds value : String) (more : String) =>
    let name := if bounds.isEmpty then head else head ++ "<T>"
    let methods := (((atomic_source.replace "ATOMIC" head).replace "NAME" name).replace "VALUE" value) ++ more
    s!"pub struct {name} \{ v: ::std::cell::UnsafeCell<{value}> } impl{bounds} {name} \{ {methods} }"
  let integers := int_types.filterMap fun (name, _) =>
    let head := if name.startsWith "u" then "AtomicU" else "AtomicI"
    if name.endsWith "128" then none
    else some (item (head ++ (name.drop 1).toString) "" name (" ".intercalate ((logic ++ numbers).map fun (n, b) => fetch name n b)))
  "mod sync { mod atomic { #[derive(Clone, Copy, PartialEq, Eq, Debug)] pub enum Ordering { Relaxed, Release, Acquire, AcqRel, SeqCst } " ++
    "pub fn fence(order: Ordering) { match order { Ordering::Relaxed => panic!(\"there is no such thing as a relaxed fence\"), _ => {} } } " ++
    "pub fn compiler_fence(order: Ordering) { match order { Ordering::Relaxed => panic!(\"there is no such thing as a relaxed compiler fence\"), _ => {} } } " ++
    item "AtomicBool" "" "bool" (" ".intercalate (logic.map fun (n, b) => fetch "bool" n b) ++
      " pub fn fetch_not(&self, order: Ordering) -> bool { self.fetch_xor(true, order) }") ++
    item "AtomicPtr" "<T>" "*mut T" (" ".intercalate ((logic.filter (·.1 != "nand")).map fun (n, b) => tagged n s!"old.map_addr(|old| {b})") ++
      " ".intercalate ([("ptr_add", "old.wrapping_add(val)"), ("ptr_sub", "old.wrapping_sub(val)"),
        ("byte_add", "old.wrapping_byte_add(val)"), ("byte_sub", "old.wrapping_byte_sub(val)")].map fun (n, b) => tagged n b)) ++ String.join integers ++ "} }"

/-- `PartialOrd` and `Ord` for a type with a `<` of its own. -/
def ordered_source : String := include_str "rust/templates/ordered.rs"

def step_source : String := include_str "rust/templates/step.rs"

/-- `impl PartialEq` and `impl Eq` for the types that are neither numbers nor in the source above. -/
def compared_items : String :=
  let ordered := fun (params : List String) (bound type partly whole : String) =>
    let head := fun (tr : String) =>
      let bounds := fun p => if p.startsWith "const" then p else s!"{p}: {tr}{bound}"
      (if params.isEmpty then "impl " else "impl<" ++ ", ".intercalate (params.map bounds) ++ "> ") ++ s!"{tr} for {type}"
    s!"    {head "PartialOrd"} \{ fn partial_cmp(&self, other: &{type}) -> Option<::std::cmp::Ordering> \{ {partly} } }\n" ++
      s!"    {head "Ord"} \{ fn cmp(&self, other: &{type}) -> ::std::cmp::Ordering \{ {whole} } }\n"
  let item := fun (params : List String) (bound type test other : String) =>
    let impl := fun (tr : String) =>
      let bounds := fun p => if p.startsWith "const" then p else
        p ++ (if bound == "" then ": ?Sized" else s!": {tr}{bound}")
      (if params.isEmpty then "impl " else "impl<" ++ ", ".intercalate (params.map bounds) ++ "> ") ++ s!"{tr} for {type} "
    let ne := if other == "" then "" else s!"fn ne(&self, other: &{type}) -> bool \{ {other} }"
    s!"    {impl "PartialEq"}\{ fn eq(&self, other: &{type}) -> bool \{ {test} } {ne} }\n    {impl "Eq"}\{}\n"
  let whole := fun params bound type => item params bound type "*self == *other" "*self != *other"
  let sized := " + ::std::marker::Sized"
  let unsized := " + ?Sized"
  let tuples := (List.range 12).map fun n =>
    let all := fun (f : Nat → String) => (List.range (n + 1)).map f
    item (all (s!"A{·}")) sized ("(" ++ String.join (all (s!"A{·}, ")) ++ ")") (" && ".intercalate (all fun i => s!"self.{i} == other.{i}"))
      (" || ".intercalate (all fun i => s!"self.{i} != other.{i}"))
  let slices := fun params type => ordered params sized type "::std::cmp::order_slices_partly(self, other)" "::std::cmp::order_slices(self, other)"
  let behind := fun type => ordered ["T"] unsized type "(**self).partial_cmp(&**other)" "(**self).cmp(&**other)"
  let ordered_tuples := (List.range 12).map fun n =>
    let all := fun (f : Nat → String) => (List.range (n + 1)).map f
    -- The first members that are not equal decide.
    let chain := fun (call equal : String) => (List.range n).foldr (fun i rest =>
      s!"match self.{i}.{call}(&other.{i}) \{ {equal} => {rest}, o => o }") s!"self.{n}.{call}(&other.{n})"
    ordered (all (s!"A{·}")) sized ("(" ++ String.join (all (s!"A{·}, ")) ++ ")")
      (chain "partial_cmp" "Some(::std::cmp::Ordering::Equal)") (chain "cmp" "::std::cmp::Ordering::Equal")
  let bytes := fun call => s!"::std::cmp::{call}(self.as_bytes(), other.as_bytes())"
  String.join ([
    ordered_source.replace "INT" "bool", ordered_source.replace "INT" "char",
    ordered [] "" "()" "Some(::std::cmp::Ordering::Equal)" "::std::cmp::Ordering::Equal",
    ordered [] "" "str" (bytes "order_slices_partly") (bytes "order_slices"),
    ordered [] "" "String" (bytes "order_slices_partly") (bytes "order_slices"),
    slices ["T"] "[T]", slices ["T", "const N: usize"] "[T; N]", slices ["T"] "Vec<T>",
    behind "&T", behind "&mut T", behind "Box<T>", behind "::std::rc::Rc<T>",
    whole [] "" "bool", whole [] "" "char", item [] "" "()" "true" "", whole [] "" "str", whole [] "" "String",
    item [] "" "::std::alloc::Layout" "self.size() == other.size() && self.align() == other.align()" "",
    whole ["T"] sized "[T]", whole ["T", "const N: usize"] sized "[T; N]", whole ["T"] sized "Vec<T>",
    whole ["T"] unsized "&T", whole ["T"] unsized "&mut T", whole ["T"] unsized "Box<T>",
    whole ["T"] unsized "::std::rc::Rc<T>",
    item ["T"] unsized "::std::mem::ManuallyDrop<T>" "**self == **other" "",
    item ["T"] " + Copy" "::std::cell::Cell<T>" "self.get() == other.get()" "",
    item ["T"] unsized "::std::cell::RefCell<T>" "*self.borrow() == *other.borrow()" "",
    whole ["T"] "" "*const T", whole ["T"] "" "*mut T", whole ["T"] "" "::std::ptr::NonNull<T>",
    item ["T"] "" "::std::marker::PhantomData<T>" "true" ""] ++ tuples ++ ordered_tuples)

/-- The items of the library, with the table of symbols that has their names. -/
def prelude_items (tab : Symtab) : Symtab × List Item :=
  let modules := prelude_modules.map fun (name, text) =>
    s!"mod {name} \{\n{text}" ++ (if name == "cmp" then compared_items else "") ++ "}\n"
  let atomics := if (symbol tab "atomic").isSome then atomic_items else ""
  let integers := int_types.map fun (name, _) =>
    let digits := (name.drop 1).toString
    let bits := digits.toNat?.getD 64
    let methods := integer_source ++ if name.startsWith "i" then signed_source else unsigned_source
    let words := [("UNSIGNED", "u" ++ digits), ("INT", name), ("BITS", s!"{bits}"), ("SIZE", s!"{bits / 8}")]
    s!"mod {name} \{ impl {name} \{" ++ words.foldl (fun text (a, b) => text.replace a b) methods ++ "} " ++
      (step_source.replace "ORDERED" ordered_source).replace "INT" name ++ "}"
  (parse_text tab (source_chars (bytes_of_string (String.join (modules ++ integers) ++ atomics)))).getD (tab, [])

end RustLight
