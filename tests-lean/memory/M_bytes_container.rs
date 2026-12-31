// M. from a field to the struct around it, and from field to field, with offset_of!

use std::mem::offset_of;

#[repr(C)]
struct Link {
    next: *mut Link,
}

#[repr(C)]
struct Item {
    value: i32,
    link: Link,
}

#[repr(C)]
struct Point {
    x: u8,
    y: u16,
    z: u32,
}

#[repr(C)]
struct Outer {
    n: u32,
    p: Point,
}

fn item_of(link: *mut Link) -> *mut Item {
    unsafe { (link as *mut u8).sub(offset_of!(Item, link)) as *mut Item }
}

pub fn case_container_of() -> i32 {
    let mut item: Item = Item {
        value: 7,
        link: Link {
            next: std::ptr::null_mut(),
        },
    };
    let p: *mut Item = &raw mut item;
    unsafe {
        let link: *mut Link = &raw mut (*p).link;
        let q: *mut Item = item_of(link);
        (*q).value += 1;
    }
    item.value
}

pub fn case_list_of_links() -> i32 {
    let mut b: Item = Item {
        value: 2,
        link: Link {
            next: std::ptr::null_mut(),
        },
    };
    let mut a: Item = Item {
        value: 1,
        link: Link {
            next: &raw mut b as *mut u8 as *mut Link,
        },
    };
    a.link.next = unsafe { (&raw mut b as *mut u8).add(offset_of!(Item, link)) as *mut Link };
    let mut p: *mut Link =
        unsafe { (&raw mut a as *mut u8).add(offset_of!(Item, link)) as *mut Link };
    let mut n: i32 = 0;
    while !p.is_null() {
        unsafe {
            n = n * 10 + (*item_of(p)).value;
            p = (*p).next;
        }
    }
    n
}

pub fn case_read_a_field_by_its_offset() -> u32 {
    let s: Point = Point { x: 1, y: 2, z: 3 };
    let p: *const u8 = &raw const s as *const u8;
    unsafe {
        let y: u16 = *(p.add(offset_of!(Point, y)) as *const u16);
        let z: u32 = *(p.add(offset_of!(Point, z)) as *const u32);
        y as u32 * 10 + z
    }
}

pub fn case_write_a_field_by_its_offset() -> [u32; 3] {
    let mut s: Point = Point { x: 1, y: 2, z: 3 };
    let p: *mut u8 = &raw mut s as *mut u8;
    unsafe {
        *(p.add(offset_of!(Point, z)) as *mut u32) = 0x01020304;
        *p.add(offset_of!(Point, y) + 1) = 1;
    }
    [s.x as u32, s.y as u32, s.z]
}

pub fn case_one_field_to_the_next() -> u32 {
    let s: Point = Point { x: 1, y: 2, z: 3 };
    let p: *const Point = &s;
    unsafe {
        let y: *const u16 = &raw const (*p).y;
        let step: usize = offset_of!(Point, z) - offset_of!(Point, y);
        *((y as *const u8).add(step) as *const u32)
    }
}

pub fn case_offset_is_the_distance() -> [bool; 2] {
    let s: Point = Point { x: 1, y: 2, z: 3 };
    let p: *const Point = &s;
    unsafe {
        let start: *const u8 = p as *const u8;
        [
            (&raw const (*p).y as *const u8).offset_from(start) == offset_of!(Point, y) as isize,
            (&raw const (*p).z as *const u8).offset_from(start) == offset_of!(Point, z) as isize,
        ]
    }
}

pub fn case_field_of_a_field() -> u32 {
    let s: Outer = Outer {
        n: 9,
        p: Point { x: 1, y: 2, z: 3 },
    };
    let p: *const u8 = &raw const s as *const u8;
    unsafe {
        let z: *const u32 = p.add(offset_of!(Outer, p.z)) as *const u32;
        let point: *const Point = (z as *const u8).sub(offset_of!(Point, z)) as *const Point;
        *z * 10 + (*point).y as u32
    }
}
