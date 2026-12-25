// 158. Standard Library / Smart Pointer / Box<T>: Box::new(5), Box<[T]>, Box<dyn Trait>

struct Tree {
    left: Box<Node>,
    value: i32,
    right: Box<Node>,
}

enum Node {
    Leaf,
    Branch(Tree),
}

fn sum(n: &Node) -> i32 {
    match n {
        Node::Leaf => 0,
        Node::Branch(t) => sum(&*t.left) * 2 + t.value + sum(&*t.right),
    }
}

fn leaf(v: i32) -> Box<Node> {
    Box::new(Node::Branch(Tree {
        left: Box::new(Node::Leaf),
        value: v,
        right: Box::new(Node::Leaf),
    }))
}

pub fn case_new() -> i32 {
    let mut b = Box::new(5);
    *b += 1;
    let c = b;
    *c
}

pub fn case_tree() -> i32 {
    let t = Node::Branch(Tree {
        left: leaf(1),
        value: 10,
        right: leaf(3),
    });
    sum(&t)
}
