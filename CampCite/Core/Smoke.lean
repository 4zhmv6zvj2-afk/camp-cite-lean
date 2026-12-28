import CampCite.Core.CleanText

namespace CampCite.Core

theorem ascii_A_clean : isForbiddenControl 'A' = false := rfl

theorem nul_forbidden : isForbiddenControl (Char.ofNat 0) = true := rfl

theorem rlo_forbidden : isForbiddenControl (Char.ofNat 0x202E) = true := rfl

end CampCite.Core
