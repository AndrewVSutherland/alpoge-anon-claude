import P.ExplicitAbelianVarieties.ThetaConstants.Siegel

namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights MvPolynomial

variable {g : ℕ}

abbrev MatrixCarrier (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev IsRightCarrier_2 (g M : ℕ) : Type := CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M

abbrev IsRightCarrier (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ arithmeticAbelianHeights g

noncomputable def elimInProof_22 (M : ℕ) (P : MatrixCarrier g) : IsRightCarrier_2 g M → ℂ :=
  Sum.elim (expInProof M P.1) (expInProof_2 M P.1 P.2)

noncomputable def inlIsRight (M : ℕ) (P : MatrixCarrier g) (r : IsRightCarrier_2 g M) : IsRightCarrier g → ℂ
  | .inl (.inl e) => if e = r.isRight then elimInProof_22 M P r else 0
  | .inl (.inr j) =>
    deriv (fun t : ℂ => elimInProof_22 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p =>
    deriv (fun t : ℂ => elimInProof_22 M (P.1 + t • matrixInProof_67 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def inrInl_10 (M : ℕ) (f : Option (Fin g) →
    CharZeroDerivationRankGermData g M) (P : MatrixCarrier g) : ℂ :=
  (of fun s t : Option (Fin g) => inlIsRight M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

end ExplicitAbelianVarieties
