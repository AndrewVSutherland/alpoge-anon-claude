import P.FixedDegreeWittMethod.WittCoordinateIdeals.AbcRelativeFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveForm modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open Arithmetic.One (lead AbsoluteValueMatrixCondition)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def matrixInProof_153 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def matrixInProof_138 (κ : DepTauCardDepData ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def DetMulVecCondition (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → IdealAbsNormCondition w x v

def MatrixDetCondition_13 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = matrixInProof_153 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (matrixInProof_153 x V l b) + 2 * cfInProof_2 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfInProof_2 F)

def InfinitePlaceShiftConditionCondition (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι)
    (κ₁ : FinitePlace F → DepTauCardDepData ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (infinitePlaceInProof w).ShiftCondition W ∧ (infinitePlaceInProof w).real = true ∧ (infinitePlaceInProof w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(infinitePlaceInProof w).e l)) ≤ 1 ∧ w (u true ^ ((infinitePlaceInProof w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).ShiftCondition W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (infinitePlaceInProof w).valuationEqOne_2 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).valuationEqOne_2 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def MatrixRelativeInequalityAtCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.CardNatAbsCondition g → s + r ≤ g →
  EtalePointTangentFrames 𝓛 c x V A → ∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def NumberFieldInfinitePlaceCondition_6 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι)
  (κ₁ : FinitePlace F → DepTauCardDepData ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S → DetMulVecCondition x (fun w => matrixInProof_138 (κ₁ w) (u false)) S

def NumberFieldMatrixCondition_52 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  DetMulVecCondition x Φ S → ¬ MatrixVecMulCondition_2 x V (J / k) →
  ∃ ν L, MatrixDetCondition_13 x V Φ ν L ∧ ∀ a, J / k < L a

def CardShiftConditionCondition : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → DepTauCardDepData (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).ShiftCondition W) ∧
      ∀ κ' : DepTauCardDepData (Fin s ⊕ Fin r), κ'.ShiftCondition W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def NumberFieldHeightCondition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * cfInProof_2 F ≤ J

def NumberFieldInfinitePlaceCondition_29 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (infinitePlaceInProof : InfinitePlace F → DepTauCardDepData (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → DepTauCardDepData (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c x V A → G g * (heightImpl c + cfInProof_2 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ MatrixVecMulCondition_2 x V (J / k) → (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S → MatrixDetCondition_13 x V (fun w => matrixInProof_138 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : ShapeKindData s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.NumberFieldLogHeightCondition W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : IterateClass s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.SignIdentityWittVectorCondition z D W T e (G g) ∧ P.FieldIdentitySubmatrixCondition z (· ≠ 0) ∧
      P.EvalIdentityShapeCondition z (ht · ≤ G g * J) ∧ (∀ i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.evalIdentity_2 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.evalIdentity_2 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ infinitePlaceMult_2 (z.β j) a b

def ArithmeticFixedDegreeCondition_18 : Prop := NumberFieldMatrixCondition_28 → NumberFieldMatrixCondition_52
def ArithmeticFixedDegreeCondition_21 : Prop := MonotoneConditionCondition → NumberFieldHeightCondition_13
def ArithmeticFixedDegreeCondition_53 : Prop := MonotoneConditionCondition → MvPolynomialBoundedDegreeCondition → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) → AbsoluteValueMatrixCondition →
  MatrixLeadCondition → CardShiftConditionCondition → NumberFieldInfinitePlaceCondition_29 (existsLogCard 0 2)

end Arithmetic.FixedDegree
