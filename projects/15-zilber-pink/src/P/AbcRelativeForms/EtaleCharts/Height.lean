import P.AbcRelativeForms.EtaleCharts.Regular
import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.V.WittTaylorExpansion (IsPointInProof)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def IdealAbsNormCondition {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def FinitePlaceInfinitePlaceCondition {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, IdealAbsNormCondition w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def heightImpl {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c : 𝓛.γ → F)

def DerivationPderivCondition (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, derivationInProof_2 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure EtalePointTangentFrames (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, derivationInProof_2 c x (𝓛.ρ i) = 0
  hAevalNeZero : aeval x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : AevalPderivCondition (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, DerivationPderivCondition 𝓛 c x (V i)
  existsSubmoduleSpan : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  cInProof : ∀ k, DerivationPderivCondition 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, derivationInProof_2 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def MatrixIsSymmHermiteHermiteData {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def SubMatrixLowRelEqCases {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, DerivationPderivCondition 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ varLocalHeight m ≤ Λ ∧ (∀ w : FinitePlace F, MatrixIsSymmHermiteHermiteData x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, MatrixIsSymmHermiteHermiteData x A ν fun t => w t ≤ Real.exp Λ

def MatrixCardCondition_2 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧ SubMatrixLowRelEqCases 𝓛 c x A ν Λ

def arithmeticRelativeForm {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : PrimeSubfieldCondition ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def adjoinRootMaximalIdeal (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def NumberFieldMatrixCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → EtalePointTangentFrames 𝓛 c x V A → SubMatrixLowRelEqCases 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (cfInProof_2 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → FinitePlaceInfinitePlaceCondition x V (J / k) →
  let z := arithmeticRelativeForm ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (infinitePlaceInProof : InfinitePlace F → EtaleCoordinates σ s 𝓛.s r) (κ₁ : FinitePlace F → EtaleCoordinates σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range infinitePlaceInProof ∪ Set.range κ₁, κ.RegularImpl z W) ∧
    (∀ (w : InfinitePlace F) i, w (adjoinRootMaximalIdeal u (infinitePlaceInProof w).real ((infinitePlaceInProof w).evalIdentity_2 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (adjoinRootMaximalIdeal u (κ₁ w).real ((κ₁ w).evalIdentity_2 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ infinitePlaceMult_2 (fun κ : EtaleCoordinates σ s 𝓛.s r => adjoinRootMaximalIdeal u κ.real (κ.mvPolynomialInProof_4 z D W l')) infinitePlaceInProof κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def NumberFieldMatrixCondition_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.CardNatAbsCondition g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → EtalePointTangentFrames 𝓛 c₀ x V A →
  SubMatrixLowRelEqCases 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (MvPolynomialAevalCondition_2 (G g) (G g * (heightImpl c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ModelInProof γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), IsAdmissibleImpl (G g) 𝓜 I ∧ 𝒩.classes.CardNatAbsCondition (G g) ∧
    AevalCondition_2 I c ∧ (∀ k, ht (c k) ≤ G g * (heightImpl c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), AevalCondition_2 I c'' → IsPointInProof 𝓜 c'' T Θ v' →
      𝒩.MatrixPosCardBitsData 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPointInProof 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (heightImpl c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = arithmeticRelativeForm ε x V A ν ∧
    ∀ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularImpl (arithmeticRelativeForm ε x V A ν) W → κ ∈ Set.range 𝒩.chartImpl

def NumberFieldCardCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c x V A → MatrixCardCondition_2 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (heightImpl c + Λ + logFinrank (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → FinitePlaceInfinitePlaceCondition x V (J / k) →
    MvPolynomialAevalCondition_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def NumberFieldRelativeInequalityAt : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.CardNatAbsCondition (2 ^ 2 ^ L) →
  EtalePointTangentFrames 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ arithmeticOne_2 K k L : ℕ) * (heightImpl c + logFinrank (2 ^ 2 ^ arithmeticOne_2 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → FinitePlaceInfinitePlaceCondition x V (J / k) → MvPolynomialAevalCondition_2 (2 ^ 2 ^ arithmeticOne_2 K k L) (J / (Q + 1)) (x ∘ .inl)

def ArithmeticRelativeFormCondition_5 : Prop := NumberFieldFinitePlaceCondition_2 → NumberFieldInfinitePlaceCondition_13 → NumberFieldMatrixCondition_4
def ArithmeticRelativeFormCondition : Prop := MvPolynomialBoundedDegreeCondition → MonotoneConditionCondition → ∀ a G G', GrowthSteps.MatrixTranslateIsSymmPhaseCases a G G' → NumberFieldMvPolynomialCondition_7 a G → NumberFieldMatrixCondition_26 a G'
def ArithmeticRelativeFormCondition_7 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → NumberFieldMatrixCondition_4 → ModelIdealCondition_8 → ∀ a G G', GrowthSteps.MatrixTranslateIsSymmPhaseCases a G G' →
  NumberFieldMatrixCondition_26 a G → ModelIsAdmissibleCondition_2 a G → NumberFieldCardCondition a G'
def ArithmeticRelativeFormCondition_3 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → (∀ a, NumberFieldCardCondition a (existsLogCard a 8)) → NumberFieldRelativeInequalityAt

end Arithmetic.RelativeForm
