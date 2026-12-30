theory TV_Replay
  imports RustLight_TV_Library.TV_Library
begin

text \<open>Test-only environment. Reuse the exact P4 package importer,
  source context and term encoding. No corpus entry is loaded here.\<close>
ML_file "../goals/archive.ML"
ML_file "../goals/family.ML"
ML_file "../goals/goals.ML"

end
