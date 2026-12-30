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
                val binders = (case Tab.lookup function_bounds s of
                    NONE => ""
                  | SOME (vs,_) => implode (map (fn (v,cs) =>
                      space_implode "\t" ["bounds",c,upper v,space_implode "," cs] ^ "\n") vs))
                val extra = (case Symtab.lookup params c of
                    SOME (cl,_,_) => space_implode "\t"
                       ["method",c,deresolver [] (Type_Class cl),cl] ^ "\n"
                  | NONE => "")
              in SOME (space_implode "\t" ["constant",c,deresolver [] s,kind] ^ "\n" ^ extra ^ binders) end
          | one (s as Type_Class cl) =
              SOME (space_implode "\t" ["trait",cl,deresolver [] s,"trait"] ^ "\n")
          | one (s as Type_Constructor c) =
              SOME (space_implode "\t" ["type",c,deresolver [] s,"type"] ^ "\n")
          | one _ = NONE
      in File.append (Path.explode target) (implode (map_filter one syms)) end
