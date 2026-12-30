(* The large higher-order bundles share many identical subterms. Encode
   them once, in postorder. Only an application edge or abstraction body
   uses a Bound as an index. A leaf Bound remains a de Bruijn variable. *)
structure TV_Archive =
struct
fun encode t =
  let
    val table = Unsynchronized.ref (Termtab.empty: int Termtab.table)
    val rows = Unsynchronized.ref ([]: term list)
    fun visit x =
      case Termtab.lookup (!table) x of
        SOME i => Bound i
      | NONE =>
          let
            val row = case x of
                f $ a => visit f $ visit a
              | Abs (n,T,b) => Abs (n,T,visit b)
              | a => a
            val i = Termtab.size (!table)
            val _ = table := Termtab.update_new (x,i) (!table)
            val _ = rows := row :: !rows
          in Bound i end
    val _ = visit t
  in XML.Encode.list Term_XML.Encode.term_raw (rev (!rows)) end

fun decode body =
  let
    val rows = XML.Decode.list Term_XML.Decode.term_raw body
    val nodes = Array.array (length rows,Bound 0)
    fun read i (Bound j) =
          if 0 <= j andalso j < i then Array.sub (nodes,j) else error "Forward archive edge"
      | read _ _ = error "Malformed archive edge"
    fun put (i,row) =
      Array.update (nodes,i,case row of
          f $ a => read i f $ read i a
        | Abs (n,T,b) => Abs (n,T,read i b)
        | a => a)
    val _ = List.app put (map_index I rows)
  in if null rows then error "Empty term archive" else Array.sub (nodes,Array.length nodes - 1) end
end
