import P.EffectiveAbelianVarieties.HermiteReduction.IsRightCondition
import P.EffectiveAbelianVarieties.HermiteReduction.PhaseNull
import P.EffectiveAbelianVarieties.ThetaValueHeights.TermPosDef

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ}

def inlInr_13 (e : Bool) (x : Fin g → ℂ) : IsRightCarrier g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def inlInrTerm (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : V (Fin g))
    (t : IsRightCarrier g) : ℂ :=
  ∑' l, inlInr_13 e (mvPolynomialPolynomial_4 b l) t * (ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term Ω b l)

def FromBlocksDetCondition (c : ℂ) (B : Matrix (IsRightCarrier g) (IsRightCarrier g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧ Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure PhaseSurjectiveRelBoundPhaseData (g M : ℕ) where
  left : toLexInProof (Fin g) M → toLexInProof (Fin g) M
  right : toLexInProof (Fin g) M → toLexInProof (Fin g) M
  phase : IsRightCarrier_2 g M → ℂ
  surjectiveInProof_4 : Function.Surjective left
  surjectiveInProof_5 : Function.Surjective right
  powEqOne : ∀ r, phase r ^ (4 * M ^ 2) = 1
  relBound_6 : ∀ χ, PhaseCondition χ → PhaseCondition (left ∘ χ)

namespace PhaseSurjectiveRelBoundPhaseData

variable (s : PhaseSurjectiveRelBoundPhaseData g M)

noncomputable def mvPolynomialIffEval (P : MatrixCarrier g) (r : IsRightCarrier_2 g M) : IsRightCarrier g → ℂ :=
  s.phase r • inlIsRight M P (r.map s.left s.right)

def IsRightCondition (c d : ℂ) (P Q : MatrixCarrier g) : Prop := ∃ B, FromBlocksDetCondition c B ∧
  ∀ r, inlIsRight M P r = (if r.isRight then d else c) • s.mvPolynomialIffEval Q r ᵥ* B

def NullCondition (P Q : MatrixCarrier g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.IsRightCondition c d P Q

def NullConditionCondition : Prop :=
  (∀ P, subringMvPolynomial P.1 → ∃ Q, subringMvPolynomial Q.1 ∧ s.NullCondition P Q) ∧ ∀ Q, subringMvPolynomial Q.1 → ∃ P, subringMvPolynomial P.1 ∧ s.NullCondition P Q

end PhaseSurjectiveRelBoundPhaseData

noncomputable def hermiteInProof_6 (P : MatrixCarrier g) (x : Fin g → ℝ) : ℝ := hermiteInProof_2 P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure MatrixCarrierReducedPhaseData (M : ℕ) (P : MatrixCarrier g) : Prop where
  reduced : MatrixIsSymmHermiteHermiteData P.1
  hLe_34 : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ hermiteInProof_6 P fun i => l i / M

structure MatrixCarrierPhaseData (M R : ℕ) (P : MatrixCarrier g) : Prop where
  phaseInProof_3 : PhaseCondition_2 (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ hermiteInProof_6 P fun i => l i / M

noncomputable def matrixCarrier (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : MatrixCarrier g :=
  (matrixInProof_94 M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def finsuppEquivFunOnFinite_2 (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end ExplicitAbelianVarieties
