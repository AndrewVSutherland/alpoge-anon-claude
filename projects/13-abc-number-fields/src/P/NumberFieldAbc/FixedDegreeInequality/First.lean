import P.NumberFieldAbc.FixedDegreeInequality.Chart
import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition

namespace Arithmetic.FixedDegree

theorem spanLinear (chain : SubmoduleLenCondition_2) (mono : PrimeCharPCondition_54) (wittVectorMatrix : PrimeShiftCondition_2)
    (change : PrimeCharPCondition_5) (weight : PrimeSupportCondition_2) (degree : PrimeCondition_14)
    (submoduleLeSum : PrimeCondition_17)
    (wittVectorCoeffCondition : PrimeCharPCondition_71) (primeCondition_28 : PrimeCondition_8) (top : PrimeConditionCondition_3) (matrixInProof_75 : PrimeConditionCondition_8)
    (polynomialMvPolynomial_2 : WittVectorCondition_8) (mvPolynomialInProof_4 : WittVectorCondition_7) (inverse : WittVectorCondition_9)
    (algebraicIndependentGtIdeal : PrimeConditionCondition_9)
    (shift : PrimeConditionCondition_2) (step : PrimeConditionCondition_7) (midCells : PrimeConditionCondition_4) (lLeSubring : PrimeConditionCondition_5) :
    LenConditionCardConditionCondition := by
  intro span linear existsMvPolynomialAeval_3 normal chartImpl polyInProof_3 G hG
  have inv := inverse span
  exact lLeSubring chain span weight wittVectorCoeffCondition primeCondition_28 degree
    (step span existsMvPolynomialAeval_3 weight (top span normal mono weight primeCondition_28)
      (mvPolynomialInProof_4 span linear existsMvPolynomialAeval_3 polyInProof_3 weight (matrixInProof_75 span chartImpl submoduleLeSum weight)
        (polynomialMvPolynomial_2 span linear change))
      (algebraicIndependentGtIdeal span linear change inv))
    (shift span linear wittVectorMatrix weight inv) G (midCells span degree G hG)

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree
open NumberField Matrix

theorem matrixDetEqZeroOfColumnEqZero (hD : NumberFieldMatrixCondition_7) (hF : ArithmeticFixedDegreeCondition_5)
    (hE : ArithmeticFixedDegreeCondition_11) (hI : NumberFieldMatrixCondition_13) (hM : NumberFieldMatrixCondition_21)
    (hA : ArithmeticFixedDegreeCondition_15) (hP : NumberFieldMatrixCondition_14) : CardConditionLenConditionCondition_4 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : InjectiveMulVecCondition V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < infinitePlaceInProof_2 V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (infinitePlaceInProof_2 V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end Arithmetic.FixedDegree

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

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (AbsoluteValueMatrixCondition)
open AbcStatement (ht)
open Fintype (card)

def NumberFieldMatrixCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → MatrixVecMulCondition_2 x V X

def NumberFieldRelativeInequalityAt_2 : Prop := MonotoneConditionCondition → NumberFieldAbcStatementCondition → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → EtalePointTangentFrames 𝓛 c x V A →
    (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) ≤ J → ¬ MatrixVecMulCondition_2 x V (J / k) →
    ∃ l, J ≤ existsLogCard 0 2 g * ht (x l)

def NumberFieldInfinitePlaceCondition_7 : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι)
  (κ₁ : FinitePlace F → DepTauCardDepData ι) (S : Finset (FinitePlace F)) (sh : φ → DepTauCardDepData ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S → (∀ w, sh (a w) = infinitePlaceInProof w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    infinitePlaceMult_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def NumberFieldInfinitePlaceCondition_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι)
  (κ₁ : FinitePlace F → DepTauCardDepData ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def ArithmeticFixedDegreeCondition_6 : Prop := MonotoneConditionCondition → MvPolynomialBoundedDegreeCondition → NumberFieldAbcStatementCondition →
  NumberFieldQuotOfSizeCondition (existsLogCard 0 1) → AbsoluteValueMatrixCondition → MatrixLeadCondition → CardShiftConditionCondition → NumberFieldInfinitePlaceCondition_29 (existsLogCard 0 2)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.GrowthSteps Arithmetic.RelativeForm
open Arithmetic.One (AbsoluteValueMatrixCondition)

theorem hbalancedNeZero (hq : MatrixRelativeInequalityAtCondition) (hf : NumberFieldInfinitePlaceCondition_6)
    (hm : ArithmeticFixedDegreeCondition_18) (hc : CardShiftConditionCondition) (hs : ArithmeticFixedDegreeCondition_21) (hp : ArithmeticFixedDegreeCondition_6) :
    CardConditionLenConditionCondition := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK hbalanced hTSubsetIcc hKW
    hθ hT hTotalDegreeLeG hL isIntegralInProof_181 hJImpl hx hsvImpl
  have hx0 := isIntegralInProof_181.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have hLeTransIdentity_106 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, infinitePlaceInProof, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J hLeTransIdentity_106 hTotalDegreeLeG hJImpl) hx
  have hΦ := hf F _ K D W x J u infinitePlaceInProof κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 isIntegralInProof_181.dual hΦ hsvImpl
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u infinitePlaceInProof κ₁ S ν L hk hs0 hK hbalanced
    hTSubsetIcc hKW hθ hT hTotalDegreeLeG hL isIntegralInProof_181 hJImpl hx hsvImpl (hq F s r g 𝓛 c x V A hL (by omega) isIntegralInProof_181) hk' hν hL'

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead adjugateEqPerm)
open AbcStatement (ht)
open Fintype (card)

structure NumberFieldMatrixInfinitePlaceData (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  infinitePlaceInProof : InfinitePlace F → DepTauCardDepData (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → DepTauCardDepData (Fin s ⊕ Fin r)

structure ShapeOrderClsShapeData (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → DepTauCardDepData (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : DepTauCardDepData (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace NumberFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldMatrixInfinitePlaceData F s r)

def evalIff : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logEvalIff : ℝ := Real.log d.evalIff

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logEvalIff⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logEvalIff⌉₊

def polynomialMvPolynomial_2 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    polynomialMvPolynomial_2 (j + 1) + (2 * polynomialMvPolynomial_2 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def sizeInProof_6 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def sizeInProof_7 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def existsSubalgebraAlgebraicIndependent (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.polynomialMvPolynomial_2 j + 3) * d.sizeInProof_6 j -
      d.T * d.sizeInProof_6 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.polynomialMvPolynomial_2 j * d.sizeInProof_7 j -
      d.polynomialMvPolynomial_2 (j - 1) * d.sizeInProof_7 j

end NumberFieldMatrixInfinitePlaceData

namespace NumberFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldMatrixInfinitePlaceData F s r) {φ : Type}

def fieldIdentity (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def factorialInProof_19 (b : Bool) : F := if b then ((d.evalIff : ℕ) : F)⁻¹ else 1

def matrixInProof_173 (ch : ShapeOrderClsShapeData s r φ) (κ : DepTauCardDepData (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  matrixInProof_138 κ (d.u κ.real) * d.fieldIdentity (ch.π j) j *
    Matrix.diagonal fun k => d.factorialInProof_19 κ.real ^ d.size j k
end NumberFieldMatrixInfinitePlaceData

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def ComputableMatrixCondition (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def mulEqFactorial (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => ComputableMatrixCondition M τ p.1 p.2 else (M, 1)

def epsilonFinSumFinEquiv {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace NumberFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldMatrixInfinitePlaceData F s r) {φ : Type}

def matrixInProof_155 (ch : ShapeOrderClsShapeData s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  mulEqFactorial (d.matrixInProof_173 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def cardBound_3 (ch : ShapeOrderClsShapeData s r φ) : ShapeKindData s r φ :=
  ⟨d.first, ch.π, d.size, d.polynomialMvPolynomial_2, d.existsSubalgebraAlgebraicIndependent, ch.shape, ch.l₁⟩

def finrankEqLogHeight (ch : ShapeOrderClsShapeData s r φ) (e : ℕ) : IterateClass s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.factorialInProof_19
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.matrixInProof_155 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.matrixInProof_155 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.matrixInProof_155 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixInProof_155 ch f j).2 i i) ^
          (d.T - 2 * d.polynomialMvPolynomial_2 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).valuationEqOne_2 d.D d.W *
          d.factorialInProof_19 (ch.shape f).real ^ d.existsSubalgebraAlgebraicIndependent j)

def clsInfinitePlace (ch : ShapeOrderClsShapeData s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.infinitePlaceInProof w) fun j => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.infinitePlaceInProof w) j)

def clsMatrix (ch : ShapeOrderClsShapeData s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.κ₁ w) j)
end NumberFieldMatrixInfinitePlaceData
end Arithmetic.FixedDegree

end
