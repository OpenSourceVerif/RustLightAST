fn fail()->bool {panic!("unexpected")}
pub fn case_array() -> u8 { let xs = [3u8, 11u8, 7u8]; xs[1] }
fn at(xs:[u16;2],i:usize)->u16 { xs[i] }
pub fn case_bounds() -> u16 { at([11u16,33u16],2usize) }
pub fn case_while() -> u32 { let mut x = 0u32; while x<4u32 { x+=1u32; } x }
pub fn case_loop() -> u32 { let mut x=1u32; loop { x+=1u32; if x<5u32 {continue;} break; } x }
pub fn case_return() -> u8 { loop { return 19u8; } }
pub fn case_loop_drop() -> u32 { let mut x=0u32; loop { let p=Box::new(2u32); x+=*p; if x>5u32 {break;} } x }
pub fn case_assign_index() -> u32 { let mut xs=[1u32,2u32]; xs[0]=7u32; xs[1]+=xs[0]; xs[1] }
pub fn case_chain() -> u8 { let p=(7u8,5u8); if let (x,y)=p && x>y { x-y } else { 0u8 } }
pub fn case_chain_else() -> bool { if false && let true = fail() { false } else { true } }
pub fn case_bytes() -> u8 { b"TV"[0] }
pub fn case_array_borrow() -> u8 { let xs=[9u8,10u8]; let r=&xs; r[0]+r[1] }
pub fn case_loop_early() -> bool { let mut x=true; while x { x=false; if !x {return x;} } true }
fn byte_label() -> &'static [u8; 2] { b"TV" }
pub fn case_bytes_return() -> u8 { byte_label()[1] }
fn first(xs:&[u8])->u8 { xs[0] }
pub fn case_slice() -> u8 { let a=[2u8,6u8]; first(&a) }
pub fn case_range() -> u8 { match 4u8 { 0u8..=3u8=>1u8, 4u8..=7u8=>2u8, _=>3u8 } }
pub fn case_array_copy() -> u8 { let a=[6u8,2u8]; let b=a; a[1]+b[0] }
