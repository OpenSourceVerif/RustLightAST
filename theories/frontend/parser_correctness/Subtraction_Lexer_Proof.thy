theory Subtraction_Lexer_Proof
  imports Subtraction_Source
begin

context begin

private fun kind_of where
  "kind_of FnWord = NameTok" | "kind_of FName = NameTok"
| "kind_of D0 = LiteralTok" | "kind_of D1 = LiteralTok"
| "kind_of _ = PunctTok"

private lemma next_mark:
  "lx_next (spelling_of w @ ''  '' @ tail) =
   Some (kind_of w, spelling_of w, ''  '' @ tail)"
  by (cases w; simp add: lx_next_def lx_name_start_def lx_digit_def lx_word_def
      lx_span_def lx_name_char_def lx_numeric_def lx_decimal_def lx_number_suffix_def
      lx_num_char_def lx_punctuation_def Let_def)

private lemma skip_spaces:
  "dropWhile lx_space (spaced ws) = spaced ws"
proof (cases ws)
  case Nil then show ?thesis by simp
next
  case (Cons w rest)
  then show ?thesis by (cases w) (simp_all add: lx_space_def)
qed

private lemma scan_spaces:
  "lx_scan (Suc k) (''  '' @ spaced ws) acc stk = lx_scan k (spaced ws) acc stk"
proof -
  have space: "lx_space (CHR '' '')" by (simp add: lx_space_def)
  show ?thesis by (subst lx_scan.simps; simp add: space skip_spaces del: lx_scan.simps)
qed

private fun walk where
  "walk [] acc stk = (if stk = [] then Some (rev acc) else None)"
| "walk (w # ws) acc stk = (case w of
     OpenRound \<Rightarrow> walk ws [] ((Round, acc) # stk)
   | OpenBody \<Rightarrow> walk ws [] ((Curly, acc) # stk)
   | CloseRound \<Rightarrow> (case stk of (Round, outer) # fr \<Rightarrow> walk ws (Group Round (rev acc) # outer) fr | _ \<Rightarrow> None)
   | CloseBody \<Rightarrow> (case stk of (Curly, outer) # fr \<Rightarrow> walk ws (Group Curly (rev acc) # outer) fr | _ \<Rightarrow> None)
   | _ \<Rightarrow> walk ws (Atom (kind_of w) (spelling_of w) # acc) stk)"

private lemma scan_marks:
  "lx_scan (2 * length ws + k) (spaced ws) acc stk = walk ws acc stk"
proof (induction ws arbitrary: acc stk)
  case Nil
  show ?case by (subst lx_scan.simps; simp)
next
  case (Cons w ws)
  have head: "spelling_of w \<noteq> []" "\<not> lx_space (hd (spelling_of w))"
    by (cases w; simp add: lx_space_def)+
  obtain c cs where spell: "spelling_of w = c # cs"
    using head by (cases "spelling_of w") auto
  have fuel: "2 * length (w # ws) + k = Suc (Suc (2 * length ws + k))" by simp
  have clean: "\<not> lx_space c" using head(2) by (simp add: spell)
  have token: "lx_next (c # cs @ CHR '' '' # CHR '' '' # spaced ws) =
    Some (kind_of w, spelling_of w, CHR '' '' # CHR '' '' # spaced ws)"
    using next_mark[of w "spaced ws"] by (simp only: spell append_Cons append_Nil)
  have spaces: "lx_scan (Suc n) (CHR '' '' # CHR '' '' # spaced ws) a st =
      lx_scan n (spaced ws) a st" for n a st
    using scan_spaces[of n ws a st] by (simp only: append_Cons append_Nil)
  show ?case
    apply (simp only: fuel spaced.simps)
    apply (subst lx_scan.simps)
    apply (simp only: spell append_Cons append_Nil list.case clean if_False
       Suc_not_Zero diff_Suc_1 token option.case prod.case spelling_view_def)
    apply (simp only: spell[symmetric])
    apply (cases w; simp add: lx_delim_def Cons.IH spaces del: lx_scan.simps
        split: list.splits prod.splits delim.splits)
    done
qed

private lemma walk_expr:
  "walk (marks q @ ws) acc stk = walk ws (operand_token q # acc) stk"
  by (induction q arbitrary: ws acc stk) simp_all

theorem lex_file_bytes:
  "lex_text (source_chars (file_bytes q)) = Some (function_tokens q)"
proof -
  let ?ws = "file_marks q"
  have chars: "source_chars (source_bytes s) = s" for s
    by (induction s) (simp_all add: source_bytes_def source_chars_def
          char_of_byte_def byte_of_char_def unat_of_nat)
  have enough: "2 * length ws \<le> length (spaced ws)" for ws
    by (induction ws) auto
  have count: "length (spaced ?ws) = 2 * length ?ws + (length (spaced ?ws) - 2 * length ?ws)"
    using enough[of ?ws] by arith
  have bom: "lx_strip [CHR 0xEF, CHR 0xBB, CHR 0xBF] (spaced ?ws) = None"
    by (simp add: file_marks_def)
  show ?thesis
    unfolding file_bytes_def chars lex_text_def
    apply (simp only: bom option.case Let_def)
    apply (subst count)
    apply (subst scan_marks)
    apply (simp add: file_marks_def function_tokens_def walk_expr)
    done
qed

end
end
