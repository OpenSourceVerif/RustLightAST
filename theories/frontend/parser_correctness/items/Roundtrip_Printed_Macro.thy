theory Roundtrip_Printed_Macro
  imports Roundtrip_Macro_Tokens Roundtrip_Delimited_Lexer
begin

context begin

definition panic_literal_valid where
  "panic_literal_valid m =
    (case m of None \<Rightarrow> True
       | Some (MacroStringLiteral literal_spelling bytes) \<Rightarrow>
           macro_string_token_valid (source_chars literal_spelling) \<and>
           read_literal_text (source_chars literal_spelling) = Some (LStr bytes))"

definition panic_literal_tokens where
  "panic_literal_tokens m = case_option [] (\<lambda>s. [Atom LiteralTok (source_chars (macro_literal_spelling s))]) m"

definition panic_value_tokens where
  "panic_value_tokens m = [token_name ''panic'', ty_sym ''!'', Group Round (panic_literal_tokens m)]"

definition panic_value_text where
  "panic_value_text m = ''panic!'' @ parens (optional_text [] (source_chars \<circ> macro_literal_spelling) m)"

definition panic_value_steps where
  "panic_value_steps m = (if m = None then 4 else 5)"

private lemma source_bytes_chars: "source_bytes (source_chars bs) = bs"
proof -
  have byte_inverse: "byte_of_char (char_of_byte b) = b" for b
  proof (cases b)
    case (Byte w)
    have limit: "unat w < 2 ^ LENGTH(8)" by (rule unsigned_less)
    show ?thesis unfolding Byte
      using limit by (simp add: byte_of_char_def char_of_byte_def word_unat_eq_iff unat_of_nat)
  qed
  show ?thesis by (induction bs; simp add: source_bytes_def source_chars_def byte_inverse)
qed

lemma parse_printed_panic:
  assumes valid: "panic_literal_valid m"
  shows "parse_panic (panic_literal_tokens m) = Some (EPanic m)"
proof (cases m)
  case None
  show ?thesis unfolding None panic_literal_tokens_def parse_panic_def by simp
next
  case (Some literal)
  then obtain literal_spelling bytes where literal: "literal = MacroStringLiteral literal_spelling bytes"
    by (cases literal; auto)
  from valid show ?thesis unfolding Some literal panic_literal_valid_def panic_literal_tokens_def parse_panic_def
    by (simp add: source_bytes_chars)
qed

lemma read_panic_prefix:
  assumes valid: "panic_literal_valid m"
  shows "read_prefix (Suc n) tab records (panic_value_tokens m @ rest) = Some (expr_node (EPanic m),rest)"
  unfolding panic_value_tokens_def token_name_def ty_sym_def append_Cons append_Nil
  by (subst read_prefix.simps(2); simp add: read_lit_def Let_def ty_sym_def parse_printed_panic[OF valid])

private lemma scan_panic_bang:
  "lx_scan (Suc n) (CHR ''!'' # CHR ''('' # rest) a st =
      lx_scan n (CHR ''('' # rest) (ty_sym ''!'' # a) st"
  by (subst lx_scan.simps; simp add: lx_next_def lx_punctuation_def Let_def lx_space_def lx_name_start_def
      lx_digit_def lx_delim_def ty_sym_def spelling_view_def del: lx_scan.simps)

private lemma scan_panic_string:
  assumes valid: "macro_string_token_valid word"
  shows "lx_scan (Suc n) (word @ CHR '')'' # rest) a st =
      lx_scan n (CHR '')'' # rest) (Atom LiteralTok word # a) st"
proof -
  obtain c cs where word: "word = c # cs" and head: "\<not> lx_space c"
    using valid unfolding macro_string_token_valid_def by (cases word; auto)
  have scan: "lx_next (word @ CHR '')'' # rest) = Some (LiteralTok,word,CHR '')'' # rest)"
    using valid unfolding macro_string_token_valid_def by blast
  show ?thesis unfolding word
    by (simp only: append_Cons; subst lx_scan.simps;
        simp only: list.case head if_False if_True nat.distinct simp_thms
          scan[unfolded word append_Cons] option.case prod.case lex_kind.case
          diff_Suc_1 spelling_view_def)
qed

lemma scan_printed_panic:
  assumes valid: "panic_literal_valid m"
  shows "lx_scan (panic_value_steps m + n) (panic_value_text m @ rest) a st =
     lx_scan n rest (rev (panic_value_tokens m) @ a) st"
proof -
  let ?str = "optional_text [] (source_chars \<circ> macro_literal_spelling) m"
  let ?support = "if m = None then n else Suc n"
  have heading: "lx_scan (Suc (Suc (Suc (Suc ?support))))
          (''panic'' @ CHR ''!'' # CHR ''('' # ?str @ CHR '')'' # rest) a st =
      lx_scan (Suc (Suc (Suc ?support))) (CHR ''!'' # CHR ''('' # ?str @ CHR '')'' # rest)
          (token_name ''panic'' # a) st"
    by (simp only: append_Cons append_Nil; subst lx_scan.simps;
        simp add: lx_next_def lx_word_def lx_span_def lx_space_def lx_name_start_def lx_name_char_def
          lx_digit_def Let_def token_name_def spelling_view_def del: lx_scan.simps)
  have rounded: "lx_scan (Suc ?support) (?str @ CHR '')'' # rest) []
         ((Round,ty_sym ''!'' # token_name ''panic'' # a) # st) =
     lx_scan n rest (Group Round (panic_literal_tokens m) # ty_sym ''!'' # token_name ''panic'' # a) st"
  proof (cases m)
    case None
    then show ?thesis
      by (simp only: optional_text_def panic_literal_tokens_def option.case append_Nil if_True refl scan_close rev.simps)
  next
    case (Some literal)
    then obtain literal_spelling bytes where literal: "literal = MacroStringLiteral literal_spelling bytes"
      by (cases literal; auto)
    have token: "macro_string_token_valid (source_chars literal_spelling)"
      using valid unfolding Some literal panic_literal_valid_def by simp
    note scan = scan_panic_string[OF token, of "Suc n" rest "[]" "(Round,ty_sym ''!'' # token_name ''panic'' # a) # st"]
    show ?thesis unfolding Some literal
      by (simp only: optional_text_def panic_literal_tokens_def option.case option.distinct if_False comp_apply
          macro_string_literal.sel scan scan_close rev.simps append_Nil)
  qed
  have steps: "panic_value_steps m + n = Suc (Suc (Suc (Suc ?support)))"
    by (cases m; simp add: panic_value_steps_def)
  show ?thesis unfolding panic_value_text_def panic_value_tokens_def parens_def enclosure_def steps
    using heading
    by (simp only: append_assoc append_Cons append_Nil append_Nil2 rev.simps
         scan_panic_bang scan_open rounded)
qed

end

end
