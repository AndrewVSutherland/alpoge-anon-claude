import P.EffectiveAbelianVarieties.ComputableUniformBounds.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def intermediateFieldInProof_3 (M : ℕ) (Ω : Matrix ν ν ℂ) (b : toLexInProof ν M) : ℂ := intermediateFieldInProof Ω (mvPolynomialEqAeval b)

noncomputable def supportMemIdeal (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ ofRealIdentity a.2)

noncomputable def fieldIdentity (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (toLexInProof ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (mvPolynomialEqAeval b) a) * supportMemIdeal Ω (a + mvPolynomialEqAeval b) j

noncomputable def valuationIdentity_4 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : toLexInProof ν N) : ℂ := fieldIdentity N Ω a b none

noncomputable def tangentImpl (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → toLexInProof ν N) : ℂ :=
  ((fieldIdentity N Ω a).submatrix I id).det

noncomputable def nNeValuation (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • weierstrassPIdentity l

end

def IdealSpanCondition {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure MatrixRootIntermediateFieldData (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : toLexInProof (Fin g) M → L
  pNeEval : subringMvPolynomial Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  addSubgroupInProof_4 : IdealSpanCondition i y (intermediateFieldInProof_3 M Ω)

def NumberFieldLogHeightCondition_4 (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def ComputableCondition_2 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ NumberFieldLogHeightCondition_4 g (M g) (C g)

def MatrixTangentCondition (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, subringMvPolynomial Ω → ∀ a, tangentImpl N Ω a ≠ 0

def NumberFieldTangentCondition (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) l w,
  IdealSpanCondition z.i w (tangentImpl N z.Ω (nNeValuation M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def ComputableCondition_126 : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ MatrixTangentCondition g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, NumberFieldTangentCondition g N M c

def ComputableCondition_22 : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ MatrixTangentCondition g (N g) ∧ ∀ M ≠ 0, N g ∣ M → NumberFieldTangentCondition g (N g) M (c g M)

def MvPolynomialMatrixCondition_2 : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (toLexInProof (Fin g) N) ℂ), subringMvPolynomial Ω →
  Q.IsHomogeneous k → (∀ a, eval (valuationIdentity_4 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (valuationIdentity_4 N Ω a) (pderiv b Q) * fieldIdentity N Ω a b j = 0

def NumberFieldValuationIdentity : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, IdealSpanCondition z.i x (valuationIdentity_4 N z.Ω (nNeValuation M l)) ∧ logHeight x ≤ logHeight z.y

def MatrixMvPolynomialCondition_6 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × toLexInProof (Fin g) N) ℂ)), subringMvPolynomial Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => valuationIdentity_4 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => valuationIdentity_4 N Ω (nNeValuation M (l v.1)) v.2) H ≠ 0

def EvalMvPolynomialCondition (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L),
  Even N → MatrixTangentCondition g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → toLexInProof (Fin g) N) (d : ℕ) (ρ : toLexInProof (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (valuationIdentity_4 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (valuationIdentity_4 N z.Ω a) Q = 0) ∧ ∃ a, eval (valuationIdentity_4 N z.Ω a) (pderiv b Q) ≠ 0

def PrimeCharPCondition : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → MvPolynomialMatrixCondition_2 →
    NumberFieldValuationIdentity → MatrixMvPolynomialCondition_6 → EvalMvPolynomialCondition k → ∀ g N c, N ≠ 0 → Even N → MatrixTangentCondition g N →
      NumberFieldTangentCondition g N (N * (m g N + 1)) c →
        NumberFieldLogHeightCondition_4 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def CMFieldPropertiesRangeSumCondition : Prop := ∀ e C, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C →
  (∃ M C', ComputableCondition_2 M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ ComputableCondition_2 M C')

end ExplicitAbelianVarieties
