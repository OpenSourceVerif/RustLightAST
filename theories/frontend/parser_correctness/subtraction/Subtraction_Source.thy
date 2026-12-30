theory Subtraction_Source
  imports Subtraction_Grammar
begin

datatype mark = FnWord | FName | OpenRound | CloseRound | OpenBody | CloseBody
              | D0 | D1 | MinusSign | Question

fun spelling_of :: "mark \<Rightarrow> string" where
  "spelling_of FnWord = ''fn''" | "spelling_of FName = ''f''"
| "spelling_of OpenRound = ''(''" | "spelling_of CloseRound = '')''"
| "spelling_of OpenBody = ''{''" | "spelling_of CloseBody = ''}''"
| "spelling_of D0 = ''0''" | "spelling_of D1 = ''1''"
| "spelling_of MinusSign = ''-''" | "spelling_of Question = ''?''"

fun marks :: "fragment \<Rightarrow> mark list" where
  "marks ZeroDigit = [D0]" | "marks OneDigit = [D1]" | "marks BadOperand = [Question]"
| "marks (Difference l r) = [OpenRound] @ marks l @ [MinusSign] @ marks r @ [CloseRound]"

definition file_marks where
  "file_marks q = [FnWord, FName, OpenRound, CloseRound, OpenBody] @ marks q @ [CloseBody]"

text \<open>Give every token two spaces of lookahead. This supplies one concrete
  byte representation at every depth, independent of the production lexer.\<close>
fun spaced :: "mark list \<Rightarrow> string" where
  "spaced [] = []"
| "spaced (w # ws) = spelling_of w @ ''  '' @ spaced ws"

definition file_bytes where "file_bytes q = source_bytes (spaced (file_marks q))"

end
