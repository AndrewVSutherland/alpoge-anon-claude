import Mathlib

namespace AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors

theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {k : Type} [Field k] [NumberField k]
end AlgebraicNumberSetting.PadicAlgClNormedFieldTheory
