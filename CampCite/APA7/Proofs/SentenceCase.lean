import CampCite.APA7.FormatText

namespace CampCite.APA7.Proofs

open CampCite.Core
open CampCite.APA7

private def sc (s : String) (h : isCleanChars s.toList = true := by decide) : CleanText :=
  CleanText.mkClean s h

private def sch (parts : List String) : List Char := parts.flatMap String.toList

theorem apa_sentence_case_e_coli_punct_dot :
    (FormatCommon.renderTitleSentence false { tokens :=
      [.plainWord (sc "Bayesian"), .plainWord (sc "inference"), .plainWord (sc "of"),
       .properNoun (sc "CRISPR-Cas9"), .plainWord (sc "off-target"), .plainWord (sc "effects"),
       .plainWord (sc "on"), .properNoun (sc "E"), .punct (sc "."), .plainWord (sc "coli")] }).chars =
    sch ["Bayesian inference of CRISPR-Cas9 off-target effects on E. coli"] := by decide

theorem apa_sentence_case_e_coli_word_dot :
    (FormatCommon.renderTitleSentence false { tokens :=
      [.plainWord (sc "Bayesian"), .plainWord (sc "inference"), .plainWord (sc "of"),
       .properNoun (sc "CRISPR-Cas9"), .plainWord (sc "off-target"), .plainWord (sc "effects"),
       .plainWord (sc "on"), .properNoun (sc "E."), .plainWord (sc "coli")] }).chars =
    sch ["Bayesian inference of CRISPR-Cas9 off-target effects on E. coli"] := by decide

theorem apa_sentence_case_common_abbrevs_stay_lower :
    (FormatCommon.renderTitleSentence false { tokens :=
      [.plainWord (sc "Growth"), .plainWord (sc "of"), .properNoun (sc "S"), .punct (sc "."),
       .plainWord (sc "cerevisiae"), .plainWord (sc "cf"), .punct (sc "."),
       .plainWord (sc "control"), .plainWord (sc "vs"), .punct (sc "."),
       .plainWord (sc "Patel"), .plainWord (sc "et"), .plainWord (sc "al"), .punct (sc "."),
       .plainWord (sc "notes"), .plainWord (sc "p"), .punct (sc "."), .plainWord (sc "next")] }).chars =
    sch ["Growth of S. cerevisiae cf. control vs. patel et al. notes p. next"] := by decide

theorem apa_sentence_case_breaks_after_word_period :
    (FormatCommon.renderTitleSentence false { tokens :=
      [.plainWord (sc "Study"), .plainWord (sc "one."), .plainWord (sc "next"), .plainWord (sc "phase")] }).chars =
    sch ["Study one. Next phase"] := by decide

theorem apa_sentence_case_breaks_after_punct_period :
    (FormatCommon.renderTitleSentence false { tokens :=
      [.plainWord (sc "Two"), .plainWord (sc "studies"), .punct (sc "."), .plainWord (sc "next"), .plainWord (sc "sentence")] }).chars =
    sch ["Two studies. Next sentence"] := by decide

theorem apa_sentence_case_breaks_after_digit_period :
    (FormatCommon.renderTitleSentence false { tokens :=
      [.plainWord (sc "Part"), .plainWord (sc "1"), .punct (sc "."), .plainWord (sc "overview")] }).chars =
    sch ["Part 1. Overview"] := by decide

theorem apa_text_sentence_e_coli_and_break :
    (FormatCommon.renderTextSentence false (sc "Effects on E. coli. Next phase")).chars =
    sch ["Effects on e. coli. Next phase"] := by decide

end CampCite.APA7.Proofs