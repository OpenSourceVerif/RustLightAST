impl ::std::cmp::PartialOrd for INT {
    fn partial_cmp(&self, other: &INT) -> Option<::std::cmp::Ordering> { Some(::std::cmp::Ord::cmp(self, other)) }
    fn lt(&self, other: &INT) -> bool { *self < *other }
    fn le(&self, other: &INT) -> bool { *self <= *other }
    fn gt(&self, other: &INT) -> bool { *self > *other }
    fn ge(&self, other: &INT) -> bool { *self >= *other }
}
impl ::std::cmp::Ord for INT {
    fn cmp(&self, other: &INT) -> ::std::cmp::Ordering {
        if *self < *other { ::std::cmp::Ordering::Less }
        else if *self == *other { ::std::cmp::Ordering::Equal }
        else { ::std::cmp::Ordering::Greater }
    }
}
