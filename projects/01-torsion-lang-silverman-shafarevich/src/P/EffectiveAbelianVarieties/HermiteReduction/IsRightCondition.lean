import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas2

namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights MvPolynomial

def PolynomialMvPolynomialCondition_11 {D ι : Type} (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {g : ℕ}

abbrev MatrixCarrier (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev IsRightCarrier_2 (g M : ℕ) : Type := CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M

abbrev IsRightCarrier (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ arithmeticAbelianHeights g

noncomputable def elimInProof_22 (M : ℕ) (P : MatrixCarrier g) : IsRightCarrier_2 g M → ℂ :=
  Sum.elim (expInProof M P.1) (expInProof_2 M P.1 P.2)

noncomputable def inlIsRight (M : ℕ) (P : MatrixCarrier g) (r : IsRightCarrier_2 g M) : IsRightCarrier g → ℂ
  | .inl (.inl e) => if e = r.isRight then elimInProof_22 M P r else 0
  | .inl (.inr j) => deriv (fun t : ℂ => elimInProof_22 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p => deriv (fun t : ℂ => elimInProof_22 M (P.1 + t • matrixInProof_67 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def detInProof_9 (M : ℕ) (f : IsRightCarrier g → IsRightCarrier_2 g M) (P : MatrixCarrier g) : ℂ :=
  (of fun s => inlIsRight M P (f s)).det

noncomputable def inrInl_10 (M : ℕ) (f : Option (Fin g) → CharZeroDerivationRankGermData g M) (P : MatrixCarrier g) : ℂ :=
  (of fun s t : Option (Fin g) => inlIsRight M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

def MatrixCarrierSiegelCondition (M k m : ℕ) (F : MatrixCarrier g → ℂ) : Prop :=
  PolynomialMvPolynomialCondition_11 {d : MatrixCarrier g × ℂˣ × ℂˣ | SiegelImpl d.1.1}
    (fun d r => (if r.isRight then d.2.2 else d.2.1 : ℂˣ) * elimInProof_22 M d.1 r) fun d => d.2.1 ^ k * d.2.2 ^ m * F d.1

def UnivFilterCondition_10 (g M : ℕ) : Prop :=
  (∀ f : IsRightCarrier g → IsRightCarrier_2 g M, MatrixCarrierSiegelCondition M
    ((Finset.univ.filter fun i => ¬ (f i).isRight).card + 2 * (g + 2)) (Finset.univ.filter fun i => (f i).isRight).card
      (detInProof_9 M f)) ∧
    (∀ f, MatrixCarrierSiegelCondition M 2 (g + 1) (inrInl_10 (g := g) M f)) ∧
    ∀ f : Frame g M, PolynomialMvPolynomialCondition_11 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | SiegelImpl d.1}
      (fun d b => d.2 * expInProof M d.1 b) fun d => d.2 ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M d.1 f

def IsRightCondition_2 : Prop := ∀ g : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → N ∣ M → UnivFilterCondition_10 g M

end ExplicitAbelianVarieties
