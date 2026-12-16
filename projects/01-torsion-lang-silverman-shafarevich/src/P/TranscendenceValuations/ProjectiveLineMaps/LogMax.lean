import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial NumberField

variable {L : Type} [Field L] [NumberField L]

def dimInProof_4 (u u' : Fin 2 → L) : L := u 0 * u' 1 - u 1 * u' 0

noncomputable def maxInProof_76 (w : FinitePlace L) (u : Fin 2 → L) : ℝ := max (w (u 0)) (w (u 1))

noncomputable def subMemSubmodule (w : FinitePlace L) (u u' : Fin 2 → L) : ℝ :=
  w (dimInProof_4 u u') / (maxInProof_76 w u * maxInProof_76 w u')

noncomputable def logMax_2 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) : ℝ :=
  Real.log (max 1 (subMemSubmodule w u u' ^ D / w (p : L)))

end ProjectiveLineDynamics
