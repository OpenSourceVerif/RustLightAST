import RustLight.Program.Lengths
import RustLight.BorrowCheck.Check
import RustLight.Eval.Execute

/-!
# From Rust source to a run

The outcome of a run as text is what the tests compare with rustc.
-/

namespace RustLight

/-! ## Crates -/

mutual

/-- The item is the call of a macro of the crate, or is a module with one. -/
def calls_macro : Item → Bool
  | .IMacro (.MacroInvocation _ _) => true
  | .IMod _ _ (some items) | .IModuleLints _ items => call_macros items
  | .IAttributed _ i => calls_macro i
  | _ => false

def call_macros : List Item → Bool
  | [] => false
  | i :: is => calls_macro i || call_macros is

end

/-- A crate from its files, each with the path of its module (`[]`: the root). It is refused if
it calls a macro of its own. -/
def load_crate (files : List (List Bytes × Bytes)) : Option Genv := do
  let crate ← parse_crate files
  guard (!crate.modules.any fun md => call_macros md.items)
  return with_sizes (build_genv crate)

/-- A crate that consists of one file. -/
def load_source (text : Bytes) : Option Genv := load_crate [([], text)]

/-- The functions at the root of the crate that take no arguments and are not
generic, in the order of the source. -/
def entry_points (ge : Genv) : List PathId :=
  (ge.fn_table.filter fun (p, f) => p.length == 1 && f.sig.args.isEmpty && f.sig.gparams.isEmpty).map (·.1)

/-! ## Runs -/

/-- How a run ends. `clean`: everything that was allocated has ended, once the
value is dropped too. -/
inductive Execution
  | Finished (v : Val) (clean : Bool)
  | Panicked (reason : PanicReason)
  | OutOfFuel
  | Stuck (why : Fault)
  deriving Repr, Inhabited

/-- The memory at the start of a run. `aliasing`: the aliasing rules are checked. -/
def Program.memory (prog : Program) (aliasing : Bool := true) : Mem :=
  let ge := prog.ge
  { aliasing, ge, packed := ge.adt_table.any fun (p, _) => (repr_of ge p).packed.isSome
    voids := ge.adt_table.any (fun (_, i) => i matches .IEnum _ _ _ _ _ []) || ge.ctor_table.any fun (_, _, fs) => any_never_in (field_types fs) }

/-- Run the function `key`, which has no parameters. -/
def run (fuel : Nat) (prog : Program) (key : FnKey) (aliasing : Bool := true) : Execution :=
  match call_function fuel prog key [] (prog.memory aliasing) with
  | (.ResVal v, m) => match discard (dropper fuel prog) v m with
    | (.ResVal (), m) => .Finished v (memory_clean m)
    | (.ResPanic r, _) => .Panicked r
    | (.ResStuck w, _) => .Stuck w
    | _ => .OutOfFuel
  | (.ResPanic r, _) => .Panicked r
  | (.ResStuck w, _) => .Stuck w
  | (.ResTimeout, _) => .OutOfFuel
  | _ => .Stuck .Unknown

/-- What comes of a function: a run, or no run. -/
inductive RunResult
  | Refused (r : Refusal)
  | Ran (ex : Execution)

/-- Run the function `p` of the crate, which has no parameters. The run does not
need the borrow check: without `check`, one sees what it would have prevented. -/
def run_function (fuel : Nat) (ge : Genv) (p : PathId) (check : Bool := true) : RunResult :=
  match build_program ge p with
  | .error e => .Refused e
  | .ok prog => match if check then borrow_check prog else .ok () with
    | .error e => .Refused e
    | .ok () => .Ran (run fuel prog (.Fn p [] []))

/-! ## Text -/

def int_name : IntTy → String
  | .U8 => "u8" | .U16 => "u16" | .U32 => "u32" | .U64 => "u64" | .U128 => "u128" | .Usize => "usize"
  | .I8 => "i8" | .I16 => "i16" | .I32 => "i32" | .I64 => "i64" | .I128 => "i128" | .Isize => "isize"

mutual

/-- A value, with the names of `name`. What is not a value on its own, such as a
reference, is only called `other`. -/
def show_val (name : SymId → String) : Val → String
  | .VUnit => "unit"
  | .VBool b => s!"bool {b}"
  | .VInt t n => s!"{int_name t} {n}"
  | .VCtor _ c [] => name c
  | .VCtor _ c vs => s!"{name c}({", ".intercalate (show_vals name vs)})"
  | .VStruct _ c fs => s!"{name (last_name c)} \{ {", ".intercalate (show_fields name fs)} }"
  | .VTuple vs => s!"({", ".intercalate (show_vals name vs)})"
  | _ => "other"

def show_vals (name : SymId → String) : List Val → List String
  | [] => []
  | v :: vs => show_val name v :: show_vals name vs

def show_fields (name : SymId → String) : List (SymId × Val) → List String
  | [] => []
  | (n, v) :: fs => s!"{name n}: {show_val name v}" :: show_fields name fs

end

/-- The message rustc panics with. -/
def show_reason : PanicReason → String
  | .ExplicitPanic => "explicit panic"
  | .Message text => (String.fromUTF8? ⟨text.toArray⟩).getD "?"
  | .AddOverflow => "attempt to add with overflow"
  | .SubtractOverflow => "attempt to subtract with overflow"
  | .MultiplyOverflow => "attempt to multiply with overflow"
  | .NegateOverflow => "attempt to negate with overflow"
  | .DivideByZero => "attempt to divide by zero"
  | .DivideOverflow => "attempt to divide with overflow"
  | .RemainderByZero => "attempt to calculate the remainder with a divisor of zero"
  | .RemainderOverflow => "attempt to calculate the remainder with overflow"
  | .ShiftLeftOverflow => "attempt to shift left with overflow"
  | .ShiftRightOverflow => "attempt to shift right with overflow"
  | .IndexOutOfBounds i n => s!"index out of bounds: the len is {n} but the index is {i}"
  | .RangeStart i n => s!"range start index {i} out of range for slice of length {n}"
  | .RangeEnd i n => s!"range end index {i} out of range for slice of length {n}"
  | .SplitOutOfBounds => "mid > len"
  | .AlreadyBorrowed => "RefCell already borrowed"
  | .AlreadyMutBorrowed => "RefCell already mutably borrowed"
  | .RangeOrder a b => s!"slice index starts at {a} but ends at {b}"

/-- Undefined behaviour, by its kind; `stuck` if the semantics does not say. -/
def show_fault : Fault → String
  | .Unknown => "stuck"
  | .Dangling => "ub dangling"
  | .Uninit => "ub uninit"
  | .Bounds => "ub bounds"
  | .NoStorage => "ub null"
  | .Alias => "ub alias"
  | .ReadOnly => "ub readonly"
  | .BadFree => "ub free"
  | .Invalid => "ub invalid"
  | .Align => "ub align"
  | .Contract => "ub other"

def show_execution (name : SymId → String) : Execution → String
  | .Finished v clean => if clean then show_val name v else s!"{show_val name v}, leaks"
  | .Panicked r => s!"panic {show_reason r}"
  | .OutOfFuel => "out of fuel"
  | .Stuck why => show_fault why

def RunResult.show (name : SymId → String) : RunResult → String
  | .Refused r =>
    let place := if r.function.isEmpty then "" else s!" in {r.function}"
    s!"refused ({r.stage.name}{place}): {r.why}"
  | .Ran ex => show_execution name ex

end RustLight
