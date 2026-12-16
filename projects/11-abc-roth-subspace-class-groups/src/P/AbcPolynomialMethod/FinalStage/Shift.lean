import P.AbcPolynomialMethod.FinalStage.PrimesPadicValIntCondition
import P.AbcPolynomialMethod.WittTaylorShifts.LogValue

noncomputable section

namespace ExplicitBounds.PadicValRatPadicValNatTheory

abbrev icc_4 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def icc_4.kindInProof (f : icc_4 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def icc_4.shift (f : icc_4 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def icc_4.minNatAbsInProof_2 (l c W : ℕ) (f : icc_4 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.kindInProof = 0 then 0 else min (l + c + ∑ i, (f.kindInProof i).natAbs) W)
  else W

abbrev icc_17 (γ Φ B : Type) (s A : ℕ) :=
  SharpInequalityReduction.MvPolynomialPolynomialPolyClsData γ (Fin s ⊕ icc_4 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (icc_4 B s A)

end ExplicitBounds.PadicValRatPadicValNatTheory

end
