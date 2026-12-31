// L. The operands of `==` are borrowed until it is done

// expect: rejected E0502
pub fn case_changed() -> bool {
    let mut v = vec![1];
    v == {
        v.push(2);
        vec![1]
    }
}

// expect: rejected E0382
pub fn case_moved() -> bool {
    let v = vec![1];
    let w = v;
    v == w
}
