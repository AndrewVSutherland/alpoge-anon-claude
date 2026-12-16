import P.TranscendenceValuations.ProjectiveEndomorphisms.NumberFieldFinrankCondition
import P.TranscendenceValuations.ProjectiveEndomorphisms.XIdentity
import P.TranscendenceValuations.ProjectiveEndomorphisms.RepIterateAddApply
set_option autoImplicit false

namespace DynamicalSmallPoints.FilterExpCondition_3
open MvPolynomial Module FunctionFieldHeights ProjectiveDynamics ProjectiveDynamics.C
noncomputable section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ}

structure FinSubfieldOverData (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (δ0 : 0 < δ) (D a : ℕ) (x : MvPolynomialCarrier K 2) : Type 1 where
  σ : Type
  [fin : Finite σ]
  C : σ → Pt (subfieldInProof K) 2
  casesZero : σ → σ
  o : ∀ s, Over (grpOver f δ0) (C s) (C (casesZero s))
  mapsToIdentity : ∃ l, 0 < l ∧ l ≤ D ∧ ∀ s, casesZero^[l] s = s
  all : ∃ s₀, ∀ s, ∃ j ≤ D, casesZero^[j] s₀ = s
  le : ∀ s, (C s).e ≤ D
  differentiableOnGtEval : ∀ s, logDet (C s)
  co : ∀ s, ∃ O z, submoduleMatrix_2 (C s) O ∧ LstSubgroupCondition (C s) O z ∧ ∃ j ≤ a, O.AlgebraMapCondition_3 (C s).y (up (f.arithmeticActionImpl^[j] x))
def NumberFieldSubmoduleCondition : Prop := ∀ δ (δ0 : 0 < δ), ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (D : ℕ) (x : MvPolynomialCarrier K 2),
  x ≠ 0 → ¬ f.submoduleInProof_22 x → ¬ GeneralPositionImpl D {y | ∃ j ≤ c * D ^ c, y = f.arithmeticActionImpl^[j] x} → Nonempty (FinSubfieldOverData f δ0 D (c * D ^ c) x)
def specialisesElim {σ : Type} (casesZero : σ → σ) {e : σ → ℕ} (ψ : ∀ s, ProjectiveDynamics.EncPrimrecCondition K 1 (e s)) (z : σ × MvPolynomialCarrier K 1) : σ × MvPolynomialCarrier K 1 :=
  (casesZero z.1, (ψ z.1).arithmeticActionImpl z.2)
def numberFieldInProof {σ : Type} (T : σ × MvPolynomialCarrier K 1 → σ × MvPolynomialCarrier K 1) (δ : ℕ) (s : σ) (ε : ℝ) : Set (MvPolynomialCarrier K 1) :=
  {t | t ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (T^[n] (s, t)).2 ≤ ε * (δ : ℝ) ^ n + C}
def NumberFieldGeneralPositionCondition_2 : Prop := ∀ δ, 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (casesZero : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, ProjectiveDynamics.EncPrimrecCondition K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, casesZero^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (casesZero s) = δ * m s) →
  (∀ s, GeneralPositionImpl (c * finrank ℚ K ^ c) (numberFieldInProof (specialisesElim casesZero ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def NumberFieldSubmoduleCondition_19 : Prop := LamNumberFieldCondition_3 → NumberFieldGeneralPositionCondition_2
def MvPolynomialAnalyticOnNhdCondition : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (D a : ℕ)
  (x : MvPolynomialCarrier K 2) (ε : ℝ) (Z : FinSubfieldOverData f δ0 D a x), ¬ f.submoduleInProof_22 x → x ∈ arithmeticActionSubring f.xIdentity_2 ε → (∀ s, ¬ subringInProof_45 (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ c) * ε
def MvPolynomialSubgroupCondition_22 : Prop := NumberFieldGeneralPositionCondition_2 → MvPolynomialAnalyticOnNhdCondition
def NumberFieldSubfieldCondition_2 : Prop := ∃ c : ℕ, ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ) (P : Pt (subfieldInProof K) 2)
  (O : PlaceImpl (subfieldInProof K) P.Φ) (z : P.Φ) (x : MvPolynomialCarrier K 2) (ε : ℝ), Over (grpOver f δ0) P P → logDet P → subringInProof_45 P → submoduleMatrix_2 P O → LstSubgroupCondition P O z →
    O.AlgebraMapCondition_3 P.y (up x) → ¬ f.submoduleInProof_22 x → x ∈ arithmeticActionSubring f.xIdentity_2 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ c) * ε
def AffineHeightSubfieldCondition : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pt (subfieldInProof K) 2) (O : PlaceImpl (subfieldInProof K) P.Φ) (z : P.Φ), CoeffEvalCondition O z →
  O.valuationIdentity z = -2 → ∃ (T : Set (PlaceImpl (subfieldInProof K) P.Φ)) (C : ℝ), T.Finite ∧ ∀ v ∉ T, ∀ (p : MvPolynomialCarrier K 2) (c : K), v.AlgebraMapCondition_3 P.y (up p) →
    Val P z v c → ht (![c, 1] : MvPolynomialCarrier K 1) ≤ (2 * P.e + 4) * ht p + C
def NumberFieldCondition_11 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p q r : K), ∃ C : ℝ, ∀ a b c : K, a ^ 3 + p * a ^ 2 + q * a + r ≠ 0 →
  (c - a) ^ 2 * (b - a) ^ 2 - 2 * (c - a) * (2 * (a ^ 3 + p * a ^ 2 + q * a + r) + (3 * a ^ 2 + 2 * p * a + q) * (b - a)) +
    (3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = 0 →
  ht (![c, 1] : MvPolynomialCarrier K 1) ≤ 40 * (ht (![a, 1] : MvPolynomialCarrier K 1) + ht (![b, 1] : MvPolynomialCarrier K 1)) + C
def OverCondition_5 : Prop := HImageDisjointAckConditionCondition → AffineHeightSubfieldCondition → NumberFieldCondition_11 → NumberFieldSubfieldCondition_2
def OverCondition_4 : Prop := HImageDisjointAckConditionCondition → NumberFieldSubmoduleCondition → MvPolynomialAnalyticOnNhdCondition → NumberFieldSubfieldCondition_2 → NumberFieldFinrankCondition_83

end
end DynamicalSmallPoints.FilterExpCondition_3
