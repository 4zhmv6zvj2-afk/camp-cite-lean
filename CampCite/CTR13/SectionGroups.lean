import CampCite.Core

namespace CampCite.CTR13

open CampCite.Core

inductive G01Sub where
  | g1_1 | g1_2 | g1_3 | g1_4 | g1_5 | g1_6 | g1_7a | g1_7b | g1_7c
  | g1_8 | g1_9 | g1_10 | g1_11 | g1_12 | g1_13 | g1_14a | g1_14b | g1_15 | g1_16
  deriving DecidableEq, Repr

inductive G02Sub where
  | g2_1 | g2_2 | g2_3 | g2_4 | g2_5 | g2_6 | g2_7 | g2_8 | g2_9
  deriving DecidableEq, Repr

inductive G03Sub where
  | g3_1 | g3_2 | g3_3 | g3_4 | g3_5 | g3_6
  deriving DecidableEq, Repr

inductive G05Sub where
  | g5_1 | g5_2 | g5_3 | g5_4 | g5_5 | g5_6 | g5_7
  deriving DecidableEq, Repr

inductive G07Sub where
  | g7_1 | g7_2 | g7_3 | g7_4 | g7_5 | g7_6 | g7_7 | g7_8 | g7_9 | g7_10
  deriving DecidableEq, Repr

inductive G08Sub where
  | g8_1 | g8_2 | g8_3 | g8_4
  deriving DecidableEq, Repr

inductive G09Sub where
  | g9_1 | g9_2 | g9_3 | g9_4 | g9_5 | g9_6 | g9_7
  deriving DecidableEq, Repr

inductive G10Sub where
  | g10_1 | g10_2 | g10_3a | g10_3b | g10_4 | g10_5 | g10_6 | g10_7a | g10_7b
  | g10_8 | g10_8a | g10_9a | g10_9b | g10_9c | g10_9d | g10_10 | g10_11 | g10_12
  | g10_13a | g10_13b | g10_13c | g10_14
  deriving DecidableEq, Repr

inductive G11Sub where
  | g11_1 | g11_2 | g11_3
  deriving DecidableEq, Repr

inductive G17Sub where
  | g17_1 | g17_2 | g17_3 | g17_4 | g17_5 | g17_6
  deriving DecidableEq, Repr

inductive G18Sub where
  | g18_1 | g18_2 | g18_3 | g18_4 | g18_5
  deriving DecidableEq, Repr

inductive G19Sub where
  | g19_1a | g19_1b | g19_2 | g19_3 | g19_4 | g19_5
  | g19_6a | g19_6b | g19_6c | g19_7 | g19_8 | g19_9 | g19_10 | g19_11 | g19_12
  | g19_13a | g19_13b | g19_14 | g19_15 | g19_16 | g19_16a | g19_17 | g19_18 | g19_19
  | g19_20 | g19_21 | g19_22 | g19_23 | g19_24 | g19_25
  deriving DecidableEq, Repr

inductive G20Sub where
  | g20_1 | g20_2 | g20_3 | g20_4 | g20_5
  deriving DecidableEq, Repr

inductive G21Sub where
  | g21_1 | g21_2 | g21_3 | g21_4 | g21_5 | g21_6 | g21_7
  deriving DecidableEq, Repr

inductive G22Sub where
  | g22_1a | g22_1b | g22_1c | g22_1d | g22_2a | g22_2b
  | g22_3a | g22_3b | g22_3c | g22_3d | g22_3e | g22_4 | g22_5 | g22_6 | g22_7
  deriving DecidableEq, Repr

inductive G23Sub where
  | g23_1 | g23_2 | g23_3
  deriving DecidableEq, Repr

inductive G24Sub where
  | g24_1 | g24_2 | g24_3 | g24_4 | g24_5 | g24_6 | g24_7
  deriving DecidableEq, Repr

inductive G25Sub where
  | g25_1 | g25_2 | g25_3 | g25_4 | g25_5
  deriving DecidableEq, Repr

inductive G26Sub where
  | g26_1 | g26_2
  deriving DecidableEq, Repr

inductive G27Sub where
  | g27_root | g27_1 | g27_2 | g27_3 | g27_4 | g27_5
  deriving DecidableEq, Repr

inductive G28Sub where
  | g28_1 | g28_2 | g28_3 | g28_4
  deriving DecidableEq, Repr

inductive G33Sub where
  | g33_1 | g33_2 | g33_3a | g33_3b | g33_3c | g33_3d | g33_3e
  deriving DecidableEq, Repr

/-- Frozen Stage 2 nested section enum covering all 200 CTR 13th Section G entries. -/
inductive CTRSection where
  | g01 (sub : G01Sub)
  | g02 (sub : G02Sub)
  | g03 (sub : G03Sub)
  | g04
  | g05 (sub : G05Sub)
  | g06
  | g07 (sub : G07Sub)
  | g08 (sub : G08Sub)
  | g09 (sub : G09Sub)
  | g10 (sub : G10Sub)
  | g11 (sub : G11Sub)
  | g12
  | g13
  | g14
  | g15
  | g16
  | g17 (sub : G17Sub)
  | g18 (sub : G18Sub)
  | g19 (sub : G19Sub)
  | g20 (sub : G20Sub)
  | g21 (sub : G21Sub)
  | g22 (sub : G22Sub)
  | g23 (sub : G23Sub)
  | g24 (sub : G24Sub)
  | g25 (sub : G25Sub)
  | g26 (sub : G26Sub)
  | g27 (sub : G27Sub)
  | g28 (sub : G28Sub)
  | g29
  | g30
  | g31
  | g32
  | g33 (sub : G33Sub)
  | explicitlyUnsupported (sectionId : CleanText)
  deriving DecidableEq, Repr

namespace CTRSection

/-- Finalized Stage 2 Open Decision #2: 24 explicitly unsupported CTR 13th constructors. -/
def isUnsupported : CTRSection → Bool
  | .g15 => true
  | .g19 .g19_13a => true
  | .g19 .g19_13b => true
  | .g19 .g19_14 => true
  | .g19 .g19_15 => true
  | .g19 .g19_16 => true
  | .g19 .g19_16a => true
  | .g19 .g19_17 => true
  | .g19 .g19_18 => true
  | .g19 .g19_19 => true
  | .g19 .g19_22 => true
  | .g19 .g19_23 => true
  | .g19 .g19_24 => true
  | .g19 .g19_25 => true
  | .g20 .g20_5 => true
  | .g25 .g25_4 => true
  | .g25 .g25_5 => true
  | .g27 .g27_root => true
  | .g27 .g27_1 => true
  | .g27 .g27_2 => true
  | .g27 .g27_3 => true
  | .g27 .g27_4 => true
  | .g27 .g27_5 => true
  | .g28 .g28_4 => true
  | .explicitlyUnsupported _ => true
  | _ => false

def isPartWork : CTRSection → Bool
  | .g01 .g1_6 | .g01 .g1_7b => true
  | .g02 .g2_1 | .g02 .g2_2 | .g02 .g2_3 | .g02 .g2_5 | .g02 .g2_6 | .g02 .g2_9 => true
  | .g03 .g3_2 | .g03 .g3_3 | .g03 .g3_4 | .g03 .g3_5 | .g03 .g3_6 => true
  | .g05 .g5_1 | .g05 .g5_2 | .g05 .g5_3 | .g05 .g5_4 => true
  | .g06 => true
  | .g07 .g7_1 | .g07 .g7_2 | .g07 .g7_3 | .g07 .g7_4 | .g07 .g7_5
  | .g07 .g7_6 | .g07 .g7_7 | .g07 .g7_8 | .g07 .g7_9 => true
  | .g08 .g8_2 | .g08 .g8_3 | .g08 .g8_4 => true
  | .g10 .g10_3a | .g10 .g10_3b
  | .g10 .g10_13a | .g10 .g10_13b | .g10 .g10_13c => true
  | .g11 .g11_2 | .g11 .g11_3 => true
  | .g14 => true
  | .g17 .g17_3 => true
  | .g19 .g19_20 => true
  | .g21 .g21_7 => true
  | .g22 .g22_1d | .g22 .g22_2b | .g22 .g22_3d | .g22 .g22_3e => true
  | .g24 .g24_6 | .g24 .g24_7 => true
  | .g25 .g25_1 => true
  | .g26 .g26_2 => true
  | .g29 => true
  | .g30 => true
  | .g33 .g33_3a | .g33 .g33_3b | .g33 .g33_3c | .g33 .g33_3d | .g33 .g33_3e => true
  | _ => false

/-- Record-aware part-work predicate handling dual-mode sections that quote titles when hosted in a container. -/
def isPartWorkWithContainer (sec : CTRSection) (hasContainer : Bool) : Bool :=
  if sec.isPartWork then true
  else if hasContainer then
    match sec with
    | .g02 .g2_8 | .g17 .g17_5 | .g17 .g17_6 | .g19 .g19_5
    | .g21 .g21_3 | .g21 .g21_4 | .g22 .g22_1b => true
    | _ => false
  else
    match sec with
    | .g02 .g2_7 => true
    | _ => false

/-- Sections that lead with `containerTitle` (periodical title) when creatorless. -/
def isContainerLedWhenCreatorless : CTRSection → Bool
  | .g02 .g2_4 | .g02 .g2_7 => true
  | _ => false

-- CTR 13th G1.12: sacred text titles are never italicized in text or References.
def isNonItalicWork : CTRSection → Bool
  | .g01 .g1_12 => true
  | _ => false

/-- CTR 13th G10.5–G10.9: Acts and Statutory Instruments include the enactment year in the title, so in-text citations omit repeating it. -/
def omitsYearInTextWhenInTitle : CTRSection → Bool
  | .g10 .g10_5 | .g10 .g10_6 | .g10 .g10_7a | .g10 .g10_7b
  | .g10 .g10_8 | .g10 .g10_8a | .g10 .g10_9a | .g10 .g10_9b
  | .g10 .g10_9c | .g10 .g10_9d => true
  | _ => false

end CTRSection

end CampCite.CTR13
