    (* Read-only observer inserted after namespace construction in a disposable
       copy of the pinned serializer. The exported files are compared separately. *)
    val _ = case getenv "P4_NAMES" of
      "" => ()
    | target =>
      let
        fun one (s as Constant c) =
              let
                val kind = (case node s of
                    Fun (_, NONE) => if standalone s then "fn" else "inline"
                  | Fun _ => "case"
                  | Classparam _ => "classparam"
                  | Datatypecons _ => "constructor"
                  | _ => "other")
              in SOME (space_implode "\t" ["constant",c,deresolver [] s,kind] ^ "\n") end
          | one (s as Type_Constructor c) =
              SOME (space_implode "\t" ["type",c,deresolver [] s,"type"] ^ "\n")
          | one _ = NONE
      in File.append (Path.explode target) (implode (map_filter one syms)) end
