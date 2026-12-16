import P.SiegelModularVarieties.UniformOptimalBounds.AckCondition
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.UniformOptimalBounds.UnivDimCondition

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U
open SiegelModularVarieties Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def idealInProof (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def fromBlocksIdentity (τ : Fin j → Pt g) : Pt (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def rangeCast : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (Pt g)) : Prop := ClosedCondition (univSubgroup M) W
abbrev zilberPinkConjectureEqToL (M : ℕ) (W : Set (Pt g)) : ℕ := dim (univSubgroup M) W
abbrev differentiableOnGtEval (M : ℕ) (W : Set (Pt g)) : ℤ := polynomialMvPolynomial_2 (univSubgroup M) (adjoinLeSubmodule g M) W
abbrev NcardUnivCondition (M : ℕ) (V W : Set (Pt g)) : Prop := ClosedConditionCondition (univSubgroup M) (adjoinLeSubmodule g M) V W
def subringInProof (g M : ℕ) : Prop := MatrixZModCondition g M (univFilter_2 g M) ∧ FromBlocksMetricCondition g M
def NcardUnivCondition_3 (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (Pt g), MvPolynomialEvalCondition_9 K M δ V →
  {W | NcardUnivCondition M V W}.Finite ∧ {W | NcardUnivCondition M V W}.ncard ≤ ω ∧ ∀ W, NcardUnivCondition M V W → MvPolynomialEvalCondition_10 Set.univ M (zilberPinkConjectureEqToL M W) ω W
def MvPolynomialUnivCondition_2 (M D : ℕ) (V : Set (Pt g)) : Prop := ∃ Θ : MvPolynomial (toLexInProof g M) ℂ, SubfieldWittVectorCondition Set.univ D Θ ∧
  (∃ τ ∈ V, eval (spanBound M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → differentiableOnGtEval M W < differentiableOnGtEval M V → ∀ τ ∈ W, eval (spanBound M τ) Θ = 0
def submoduleCompletion (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def IdealInjectiveCondition : Prop := ∀ g j, (∀ τ : Fin j → Pt g, (∀ i, τ i ∈ pNeEval g) → fromBlocksIdentity τ ∈ pNeEval (j * g) ∧
    ∀ M c, spanBound M (fromBlocksIdentity τ) c = ∏ i, spanBound M (τ i) (c ∘ Sum.map (idealInProof i) (idealInProof i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → matrixSymplecticGroup g R) →ₐ[R] matrixSymplecticGroup (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, SubringIsHomogeneousOneData (φ R A) ↔ ∀ i, SubringIsHomogeneousOneData (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → Pt g, (∀ i, τ i ∈ pNeEval g) → ofRealIdentity (fromBlocksIdentity τ) = φ ℝ fun i => ofRealIdentity (τ i)) ∧
  ∀ γ : Fin j → submoduleAddSubmonoid g, ∃ γ' : submoduleAddSubmonoid (j * g), ∀ τ : Fin j → Pt g, (∀ i, τ i ∈ pNeEval g) →
    arithmeticActionImpl γ'.1 (fromBlocksIdentity τ) = fromBlocksIdentity fun i => arithmeticActionImpl (γ i).1 (τ i)
def LieFinrankCondition : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → Pt g), SubSubmoduleCondition 𝔩 τ₀ → (∀ i, p i ∈ submoduleSubmodule 𝔩 τ₀) →
  sd (fromBlocksIdentity p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (subDep (p i)) (p i))
def SubringSubCondition_3 : Prop := ∀ g j M (V : Set (Pt g)) (p : Fin j → Pt g) (k : ℕ), subringInProof g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, SubSubmoduleCondition 𝔩 τ → V ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔩 τ) → k ≤ minpolyIdentity 𝔩 τ) →
  (∀ τ : Fin j → Pt g, (∀ i, τ i ∈ V) → fromBlocksIdentity τ ∈ lieMvPolynomial M (fromBlocksIdentity p)) → j * k ≤ sd (fromBlocksIdentity p)
def SubfieldSubringCondition : Prop := ∀ g j M (W : Fin j → Set (Pt g)) (K : Subfield ℂ), subringInProof g M → subringInProof (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → Pt g, (∀ i, p i ∈ W i ∧ W i ⊆ F.detLog (pNeEval g) (spanBound M) K (p i)) ∧
    (∀ τ : Fin j → Pt g, (∀ i, τ i ∈ W i) → fromBlocksIdentity τ ∈ F.detLog (pNeEval (j * g)) (spanBound M) K (fromBlocksIdentity p)) ∧
    ∑ i, zilberPinkConjectureEqToL M (W i) ≤ zilberPinkConjectureEqToL M (F.detLog (pNeEval (j * g)) (spanBound M) K (fromBlocksIdentity p))
def SubringContainsSpecialLinear : Prop := ∀ g M ω R (W : Set (Pt g)), subringInProof g M → ContainsSpecialLinearImpl R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  MvPolynomialEvalCondition_10 Set.univ M (zilberPinkConjectureEqToL M W) ω W → MvPolynomialEvalCondition_9 Set.univ M (E 1 R) W
def hImageDisjoint : Prop := ∀ g j M μ δ ω R (V : Set (Pt g)), subringInProof g M → subringInProof (j * g) M → ContainsSpecialLinearImpl R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → NcardUnivCondition_3 rangeCast (j * g) M δ ω →
  MvPolynomialEvalCondition_10 rangeCast M (μ + j * zilberPinkConjectureEqToL M V) δ (fromBlocksIdentity '' {τ : Fin j → Pt g | ∀ i, τ i ∈ V}) → MvPolynomialUnivCondition_2 M (E 2 R) V
def HImageDisjointSubfieldCondition : Prop := IdealInjectiveCondition → LieFinrankCondition → SubringSubCondition_3 → SubfieldSubringCondition → SubringContainsSpecialLinear → hImageDisjoint
def subalgebraInProof_2 : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → submoduleCompletion K T 1 r) ∧ (submoduleCompletion K S c r →
  (∀ S' ⊆ S, submoduleCompletion K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → submoduleCompletion K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    submoduleCompletion K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def MvPolynomialTopCondition : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : toLexInProof g M, ∃ c' : toLexInProof g M', ∀ τ, spanBound M τ c = spanBound M' τ c') ∧
  ∀ x : toLexInProof g M', ∃ (k : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (a : (idealMvPowerSeries_2 g → Fin 2) → toLexInProof g M') (b : (idealMvPowerSeries_2 g → Fin 2) → toLexInProof g M), ∀ τ ∈ pNeEval g,
    2 ^ g * spanBound M' τ x ^ 4 = ∑ m, mvPolynomialInProof_7 M' ^ k m * (spanBound M' τ (a m) * spanBound M τ (b m) ^ 3)
def SubringSubCondition : Prop := ∀ g M M' (V : Set (Pt g)), subringInProof g M → subringInProof g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  fixedFieldMemIcc (adjoinLeSubmodule g M) V' = V ∧ zilberPinkConjectureEqToL M' V' = zilberPinkConjectureEqToL M V ∧ differentiableOnGtEval M' V' = differentiableOnGtEval M V
def SubringCondition_7 : Prop := MvPolynomialTopCondition → SubringSubCondition
def SubringContainsSpecialLinear_11 : Prop := IdealInjectiveCondition → SubringSubCondition_3
def SubringContainsSpecialLinear_12 : Prop := IdealInjectiveCondition → LieFinrankCondition
def SubringContainsSpecialLinear_7 : Prop := IdealInjectiveCondition → SubfieldSubringCondition
def evalGtIdentity (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def SubringContainsSpecialLinear_3 : Prop := ∀ g j M M' e R (V V' : Set (Pt g)), subringInProof g M → subringInProof g M' → subringInProof (j * g) M' → M ∣ M' → ContainsSpecialLinearImpl R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → evalGtIdentity g M e ≤ R → Sub M V → Sub M' V' → fixedFieldMemIcc (adjoinLeSubmodule g M) V' = V → MvPolynomialEvalCondition_10 Set.univ M (zilberPinkConjectureEqToL M V) e V →
  MvPolynomialEvalCondition_10 rangeCast M' (evalGtIdentity g M e + j * zilberPinkConjectureEqToL M V) (E 1 R) (fromBlocksIdentity '' {τ : Fin j → Pt g | ∀ i, τ i ∈ V'})
def SubalgebraSubringCondition_5 : Prop := IdealInjectiveCondition → SubfieldSubringCondition → subalgebraInProof_2 → MvPolynomialTopCondition → SubringContainsSpecialLinear_3
def SubringContainsSpecialLinear_2 : Prop := ∀ g M M' e R (V V' : Set (Pt g)), subringInProof g M → subringInProof g M' → M ∣ M' → ContainsSpecialLinearImpl R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → fixedFieldMemIcc (adjoinLeSubmodule g M) V' = V → differentiableOnGtEval M' V' = differentiableOnGtEval M V → MvPolynomialEvalCondition_10 Set.univ M (zilberPinkConjectureEqToL M V) e V → MvPolynomialUnivCondition_2 M' R V' →
  MvPolynomialUnivCondition_2 M (E 1 R) V
def SubalgebraSubringCondition_3 : Prop := subalgebraInProof_2 → MvPolynomialTopCondition → SubringSubCondition → SubringContainsSpecialLinear_2
def SubringContainsSpecialLinear_4 : Prop := ∀ g M b (f : ℕ → ℕ), subringInProof g M → MvPolynomialSubmoduleCondition_4 g M b → ContainsSpecialLinearImpl b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (Pt g)), Sub M V → MvPolynomialEvalCondition_10 Set.univ M (zilberPinkConjectureEqToL M V) (e : ℕ) V → MvPolynomialUnivCondition_2 M (f e) V) →
  ∀ δ, NcardUnivCondition_3 Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def SubringRangeCastCondition : Prop := (∀ g M δ, 0 < M → subMembership g ∣ M → subringInProof g M ∧ MvPolynomialSubmoduleCondition_4 g M (zilberPinkHeightsIdentity M) ∧ NcardUnivCondition_3 rangeCast g M δ (submoduleInProof g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), subringInProof g M → (∀ δ, NcardUnivCondition_3 Set.univ g M δ (C δ)) → SubgroupClosedCondition_2 g M fun δ => C δ ^ 2
def HImageDisjointAckConditionCondition : Prop := hImageDisjoint → SubringSubCondition → SubringContainsSpecialLinear_3 → SubringContainsSpecialLinear_2 → SubringContainsSpecialLinear_4 → SubringRangeCastCondition → AckCondition_2

end SiegelOptimalBounds.U
