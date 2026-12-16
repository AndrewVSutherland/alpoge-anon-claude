import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent
import P.EffectiveAbelianVarieties.QExpansionSystems.System

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def detInProof (Ω : Matrix ν ν ℂ) (A : Option ν → V ν) : ℂ := (of fun i j => supportMemIdeal Ω (A i) j).det

def ArithmeticActionToGrpCondition (n : ℕ) (a a' : V ν) : Prop := ∃ l, a - a' = nNeValuation n l

noncomputable def matrixInProof_116 (i : ν) (Ω : Matrix ν ν ℂ) : Matrix ν ν ℂ := of fun j k =>
  if j = i then (if k = i then -1 else Ω i k) / Ω i i else if k = i then Ω j i / Ω i i
  else Ω j k - Ω j i * Ω i k / Ω i i

inductive MatrixTranslateIsSymmPhaseCases : Matrix ν ν ℂ → Matrix ν ν ℂ → Prop
  | translate (Ω : Matrix ν ν ℂ) (S : Matrix ν ν ℤ) (hS : S.IsSymm) : MatrixTranslateIsSymmPhaseCases Ω (Ω + S.map (↑))
  | rotate (Ω : Matrix ν ν ℂ) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) : MatrixTranslateIsSymmPhaseCases Ω ((U.map (↑))ᵀ * Ω * U.map (↑))
  | invert (Ω : Matrix ν ν ℂ) (i : ν) : MatrixTranslateIsSymmPhaseCases Ω (matrixInProof_116 i Ω)

structure PhaseMapZeroEvenPhaseData (ν : Type) where
  map : V ν ≃ V ν
  phase : V ν → ℂ
  hIff : ∀ n a a', ArithmeticActionToGrpCondition n (map a) (map a') ↔ ArithmeticActionToGrpCondition n a a'
  map_zero : ArithmeticActionToGrpCondition 2 (map 0) 0
  phaseEqOne : ∀ a, ‖phase a‖ = 1
  powEqOne : ∀ M l, Even M → phase (nNeValuation M l) ^ (4 * M) = 1

def PhaseMapZeroEvenPhaseData.NullCondition (γ : PhaseMapZeroEvenPhaseData ν) (Ω Ω' : Matrix ν ν ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧
  (∀ a, intermediateFieldInProof Ω a = c * γ.phase a * intermediateFieldInProof Ω' (γ.map a)) ∧ ∀ A, detInProof Ω A ^ 4 =
    (c ^ (Fintype.card ν + 3) * (∏ i, γ.phase (A i)) * detInProof Ω' fun i => γ.map (A i)) ^ 4

def PhaseMapZeroEvenPhaseData.NullConditionCondition (γ : PhaseMapZeroEvenPhaseData ν) : Prop :=
  (∀ Ω, subringMvPolynomial Ω → ∃ Ω', subringMvPolynomial Ω' ∧ γ.NullCondition Ω Ω') ∧ ∀ Ω', subringMvPolynomial Ω' → ∃ Ω, subringMvPolynomial Ω ∧ γ.NullCondition Ω Ω'

def PhaseCondition_2 (ε : ℝ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x

noncomputable def matrixInProof_94 (M : ℕ) (ξ : Sym2 ν → ℂ) : Matrix ν ν ℂ :=
  of fun i j => M ^ 2 * (ξ s(i, j) + if i = j then 2 * ξ s(i, i) + ∑ k, ξ s(i, k) else 0)

structure MatrixReduceRelationPhaseData (N R : ℕ) (F : Set (Matrix ν ν ℂ)) : Prop where
  pNeEval : ∀ Ω ∈ F, subringMvPolynomial Ω
  reduce : ∀ Ω, subringMvPolynomial Ω → ∃ Ω' ∈ F, Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω Ω'
  phaseInProof_3 : ∀ Ω ∈ F, PhaseCondition_2 (2 / R) Ω
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ (∀ Ω ∈ K, subringMvPolynomial Ω) ∧ ∀ Ω ∈ F, Ω.trace.im ≤ r → Ω ∈ K
  null : ∀ Ω ∈ F, ∃ b : toLexInProof ν N, 1 / 2 ≤ ‖intermediateFieldInProof Ω (mvPolynomialEqAeval b)‖
  decay : ∃ c C s t : ℝ, 0 < c ∧ 4 ^ Fintype.card ν * s < t ∧ ∀ Ω ∈ F,
    (∀ a, ∃ I : Option ν → toLexInProof ν N, c * Real.exp (-s * Ω.trace.im) ≤ ‖detInProof Ω fun i => a + mvPolynomialEqAeval (I i)‖) ∧
      ∃ q, ArithmeticActionToGrpCondition 4 q 0 ∧ ∀ a, ArithmeticActionToGrpCondition 2 a q → ‖intermediateFieldInProof Ω a‖ ≤ C * Real.exp (-t * Ω.trace.im)
  matrixIsSymm : ∀ Ω ∈ F, ∀ (c : ℂ) (Z : Matrix ν ν ℂ), Z.IsSymm →
    (∀ b : toLexInProof ν N, HasDerivAt (fun t : ℂ => intermediateFieldInProof (Ω + t • Z) (mvPolynomialEqAeval b)) (c * intermediateFieldInProof Ω (mvPolynomialEqAeval b)) 0) → Z = 0

end

def MatrixIntermediateFieldCondition_5 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), subringMvPolynomial Ω → ∀ a, supportMemIdeal Ω a none = intermediateFieldInProof Ω a ∧
  ∀ m j, supportMemIdeal Ω (a + weierstrassPIdentity m) j = ex (sym a (weierstrassPIdentity m) + (m.1 ⬝ᵥ m.2 : ℤ)) * supportMemIdeal Ω a j

def MatrixRelationCondition : Prop := ∀ (g : ℕ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ), subringMvPolynomial Ω → Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω Ω' →
  ∃ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition ∧ γ.NullCondition Ω Ω'

def MatrixIntermediateFieldCondition_8 : Prop := ∀ (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), subringMvPolynomial Ω → ∀ q, ∃ a, ArithmeticActionToGrpCondition 2 a q ∧ intermediateFieldInProof Ω a ≠ 0

def NumberFieldFinrankCondition : Prop := ∃ N R : ℕ → ℕ, Computable N ∧ Computable R ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ R g ≠ 0 ∧ ∃ F : Set (Matrix (Fin g) (Fin g) ℂ), MatrixReduceRelationPhaseData (N g) (R g) F

def MatrixCondition_16 : Prop := ∀ (g R : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ), R ≠ 0 → PhaseCondition_2 (1 / R) Ω →
  ∀ a j, ‖supportMemIdeal Ω a j‖ ≤ (10 * R) ^ (g + 1)

def MatrixElimCondition : Prop := ∀ (g M : ℕ) (b : toLexInProof (Fin g) M) (j : Option (Fin g)),
  QExpansionSystems.DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (2 * g + 2) fun ξ => j.elim 1 (fun _ => (M : ℂ)) * supportMemIdeal (matrixInProof_94 M ξ) (mvPolynomialEqAeval b) j

end ExplicitAbelianVarieties
