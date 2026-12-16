module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticDepthCondition
public import P.ArithmeticVariants.UniformEffectiveAlgebra.ArithmeticCondition
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition CharZeroMvPolynomialCondition_8)
open Fintype (card)

def size (L : ℕ) : ℕ := 2 ^ 2 ^ L

def dimInProof (a k : ℕ) : ℕ := (1000 * (a + 1)) ^ k

def SizedImpl (X L : ℕ) {σ K : Type} [CommRing K] (y : σ → K) (f : K) : Prop :=
  ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ MatrixDerivationCondition X (size L) P ∧ aeval (fun o : Option σ => o.elim f y) P = 0

structure Germ (F : Type) [Field F] : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis ℚ T
  D : Fin s → Derivation ℚ K K
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
  z : PointImpl K F
  isLocal : SubmonoidEtaleCoordinatesIsOpenData z
  mvPolynomialEqEval : Subfield.closure (z.A : Set K) = ⊤
  mem : ∀ i, T i ∈ z.A

attribute [instance] Germ.field Germ.charZero

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def CoeffEvalCondition (X L : ℕ) (f : 𝒢.K) : Prop := f ∈ 𝒢.z.A ∧ SizedImpl X L 𝒢.T f

def LeadInlCarrier (X L : ℕ) {κ : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  LinearIndependent 𝒢.K v ∧ ∀ a i, 𝒢.CoeffEvalCondition X L (v a (𝒢.T i))

def AevalIdentityCondition_2 (X L : ℕ) {κ β : Type} [Fintype κ] [Fintype β] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop := 𝒢.LeadInlCarrier X L (Sum.elim v u) ∧ card κ + card β = 𝒢.s

def mvPolynomialIffEval {κ ι : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) : Matrix κ ι F :=
  Matrix.of fun a l => 𝒢.z.val (v a (f l))

def IntermediateFieldValMaskMaskData (a X L k : ℕ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 2 ≤ X ∧
  ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → MatrixDerivationCondition X (size (L + dimInProof a k)) H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def DisjointSubgroupEquivCondition (a X L L' : ℕ) (J : ℝ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 0 < L ∧ 2 ≤ X ∧
  ∃ m : ℕ, ((m + 2) ^ size L' : ℕ) * Real.log X ≤ J ∧
    ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → Arithmetic.CharZeroCondition (size L') m J H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def FieldIdentitySubmatrixCondition (a X L : ℕ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  card ι ≤ a ∧ ∀ l, 𝒢.CoeffEvalCondition X L (f l) ∧ 𝒢.z.val (f l) ≠ 0

def GenElimCondition (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  𝒢.FieldIdentitySubmatrixCondition a X L f ∧ ∑ l, logHeight₁ (𝒢.z.val (f l)) ≤ a * J

structure EtaleCoordinatesCoordConstPrimesData {F' : Type} [Field F'] [Algebra F F'] (𝒢' : Germ F') where
  j : 𝒢.K →+* 𝒢'.K
  e : Fin 𝒢.s ↪ Fin 𝒢'.s
  coord : ∀ i, 𝒢'.T (e i) = j (𝒢.T i)
  val : ∀ x ∈ 𝒢.z.A, j x ∈ 𝒢'.z.A ∧ 𝒢'.z.val (j x) = algebraMap F F' (𝒢.z.val x)
  deriv : ∀ x, (∀ i, 𝒢'.D (e i) (j x) = j (𝒢.D i x)) ∧ ∀ k ∉ Set.range e, 𝒢'.D k (j x) = 0
end Germ

def CharZeroMvPolynomialCondition_47 : Prop := ∀ (a X L : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (h : MvPolynomial ι ℤ) (x : ι → K), card ι ≤ 2 ^ (a + 2) → a ≤ L → 2 ≤ X →
  (∀ i, MatrixDerivationCondition X (size L) (ρ i)) → MatrixDerivationCondition X (size L) h → AevalPderivCondition T ρ x →
    SizedImpl X (L + 900 * (a + 1)) (fun t : T => x t) (aeval x h)

def CharZeroIsTranscendenceBasis : Prop := ∀ (a X L s : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Fin s → K) (y : ι → K),
  IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, SizedImpl X L T (y l)) →
    (∀ P, MatrixDerivationCondition X (size L) P → SizedImpl X (L + dimInProof a 1) T (aeval y P)) ∧ ∀ f, SizedImpl X L T f → AlgebraicIndependent ℚ y →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f → SizedImpl X (L + dimInProof a 1) y f

def CharZeroIsTranscendenceBasis_3 : Prop := ∀ (a X L s : ℕ) (K μ : Type) [Field K] [CharZero K] [Fintype μ] (T : Fin s → K) (y : μ → K)
  (b : K), IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, SizedImpl X L T (y m)) → SizedImpl X L T b →
  IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → ∃ (P : Polynomial (MvPolynomial μ ℤ)) (N : ℕ), 0 < N ∧
    P.leadingCoeff = C (N : ℤ) ∧ WittVectorMethod.NumberFieldSide.NatDegreeCoeffCondition X (size (L + dimInProof a 3)) P ∧ P.eval₂ (aeval y).toRingHom b = 0

def CharZeroGermCondition : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.CoeffEvalCondition X L f → 𝒢.CoeffEvalCondition X' L' f) ∧ (2 ≤ X → 𝒢.LeadInlCarrier X L 𝒢.D ∧ ∀ i, 𝒢.CoeffEvalCondition X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a →
    (∀ l, 𝒢.CoeffEvalCondition X L (y l)) → MatrixDerivationCondition X (size L) P → 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (aeval y P)) ∧
  (∀ f, 𝒢.IntermediateFieldValMaskMaskData a X L 0 → 𝒢.CoeffEvalCondition X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.CoeffEvalCondition X (L + 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a X L 2 → 𝒢.CoeffEvalCondition X L f → (∀ i, 𝒢.CoeffEvalCondition X L (v (𝒢.T i))) →
    𝒢.CoeffEvalCondition X (L + dimInProof a 2) (v f)) ∧
  ∀ L' J, 𝒢.DisjointSubgroupEquivCondition a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧ ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ →
    (L₁' ≤ L' → 𝒢.DisjointSubgroupEquivCondition a₁ X L₁ L₁' J) ∧ (∀ k, L₁ + dimInProof a₁ k ≤ L' → 𝒢.IntermediateFieldValMaskMaskData a₁ X L₁ k) ∧
    ∀ k, L₁ + dimInProof a₁ k < L' → 𝒢.IntermediateFieldValMaskMaskData a₁ (X ^ 2 ^ size L₁) L₁ k

def PrimeCharPCondition_4 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ), 𝒢.IntermediateFieldValMaskMaskData a X L 2 →
  (∀ (μ ν : Type) [Fintype μ] [Fintype ν] (M : Matrix μ ν 𝒢.K), card ν ≤ a → (∀ i j, 𝒢.CoeffEvalCondition X L (M i j)) →
    (M.map 𝒢.z.val).rank = M.rank) ∧
  (∀ (μ : Type) [Fintype μ] [DecidableEq μ] (M : Matrix μ μ 𝒢.K), card μ ≤ a → (∀ i j, 𝒢.CoeffEvalCondition X L (M i j)) →
    𝒢.CoeffEvalCondition X (L + dimInProof a 2) M.det ∧ (∀ i j, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (M⁻¹ i j)) ∧ M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹) ∧
  ∀ (κ : Type) [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X L v → card κ ≤ 𝒢.s ∧
    (∀ c : κ → 𝒢.K, (∀ i, 𝒢.CoeffEvalCondition X L ((∑ b, c b • v b) (𝒢.T i))) → ∀ b, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (c b)) ∧
    ∀ (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K), (∀ m i, 𝒢.CoeffEvalCondition X L (A m i)) → (∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X (L + dimInProof a 2) (Sum.elim v u) ∧ ∀ d : Derivation ℚ 𝒢.K 𝒢.K,
        d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔ ∀ m, ∑ i, A m i * d (𝒢.T i) = 0

def CharZeroGermCondition_2 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (t : κ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.IntermediateFieldValMaskMaskData a X L 3 → 𝒢.FieldIdentitySubmatrixCondition a X L t → 𝒢.LeadInlCarrier X L v →
  matrixDet_2 v t ≠ 0 → ∃ P : Matrix κ κ 𝒢.K, let v' := fun i => ∑ b, P i b • v b
    (∀ i b, 𝒢.CoeffEvalCondition X (L + dimInProof a 3) (P i b)) ∧ P.map 𝒢.z.val = (matrixInProof_80 (𝒢.z.val ∘ t) (𝒢.mvPolynomialIffEval v t) id)⁻¹ ∧
    (matrixInProof_80 (𝒢.z.val ∘ t) (𝒢.mvPolynomialIffEval v t) id).det ≠ 0 ∧ 𝒢.LeadInlCarrier X (L + dimInProof a 3) v' ∧
    (∀ i k, v' i (t k) = if i = k then t k else 0) ∧
    (ArithmeticCondition_18 (Submodule.span 𝒢.K (Set.range v)) → ∀ i k, ⁅v' i, v' k⁆ = 0)

def InrInlCarrier : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (β : Type) [Fintype β] (y : β → 𝒢.K),
  (AlgebraicIndependent ℚ y ↔ LinearIndependent 𝒢.K fun b i => 𝒢.D i (y b)) ∧ ∀ (a X L : ℕ) (f : 𝒢.K),
    𝒢.IntermediateFieldValMaskMaskData a X L 2 → AlgebraicIndependent ℚ y → (∀ b, 𝒢.CoeffEvalCondition X L (y b)) → 𝒢.CoeffEvalCondition X L f →
    (∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0) → ∃ P : MvPolynomial (Option β) ℤ,
      MatrixDerivationCondition X (size (L + dimInProof a 2)) P ∧ aeval (fun o : Option β => o.elim f y) P = 0 ∧
        aeval (fun o : Option β => 𝒢.z.val (o.elim f y)) (pderiv none P) ≠ 0

def CharZeroGermCondition_7 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L d : ℕ) (μ : Type) [Fintype μ]
  (y : μ → 𝒢.K) (b : 𝒢.K) (w : AbsoluteValue F ℝ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, 𝒢.CoeffEvalCondition X L (y m)) →
  𝒢.CoeffEvalCondition X L b → IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → (∀ n : ℕ, n ≠ 0 → 1 ≤ w n * n ^ d) →
  (∀ m, w (𝒢.z.val (y m)) ≤ 1) → w (𝒢.z.val b) ≤ X ^ ((d + 1) * size (L + dimInProof a 4))

def CharZeroGermCondition_4 : Prop := ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (a X L : ℕ)
  (π τ : Type) [Fintype π] [Fintype τ] (p : π → 𝒢.K) (U : Finset τ) (ρ : τ → MvPolynomial (π ⊕ τ) ℤ) (ω : τ → F),
  𝒢.s ≤ a → a ≤ L → 2 ≤ X → card π + card τ ≤ 2 ^ a → (∀ k, 𝒢.CoeffEvalCondition X L (p k)) → (∀ i, MatrixDerivationCondition X (size L) (ρ i)) →
  AevalPderivCondition U (fun i => subst (fun k => algebraMap F₀ F (𝒢.z.val (p k))) (ρ i)) ω →
    ∃ (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : τ → 𝒢'.K) (e : Fin 𝒢.s ⊕ U ≃ Fin 𝒢'.s),
      (∀ i, 𝒢'.CoeffEvalCondition X (L + dimInProof a 1) (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧ (∀ i, e (.inl i) = ε.e i) ∧
      (∀ i, 𝒢'.T (e (.inr i)) = c i) ∧ ∀ i ∉ U, aeval (Sum.elim (ε.j ∘ p) c) (ρ i) = 0

def EtaleCoordinatesCardCondition : Prop := ∀ (𝒢 : Germ ℚ) (a X L A : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), 𝒢.s + card τ ≤ a →
  dimInProof a 3 ≤ A → 𝒢.DisjointSubgroupEquivCondition a X L (A ^ (2 * card τ + 2) * L) J →
    ∃ (𝒢' : Germ ℚ) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : τ → 𝒢'.K) (X' L' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' ≤ A ^ (2 * card τ + 1) * L ∧
      𝒢'.s ≤ 𝒢.s + card τ ∧ (∀ i, 𝒢'.CoeffEvalCondition X' L' (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧
      (∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) ∧ 𝒢'.DisjointSubgroupEquivCondition a X' L' (A * L') J

def GermSizeCondition : Prop := (∀ (F₀ F : Type) [Field F₀] [Field F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
    (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (X L : ℕ) f, 𝒢.CoeffEvalCondition X L f → 𝒢'.CoeffEvalCondition X L (ε.j f)) ∧
  ∃ 𝒢 : Germ ℚ, 𝒢.s = 0 ∧ ∀ a L L' (J : ℝ), a ≤ L → 0 < L → (2 ^ size L' : ℕ) ≤ J → 𝒢.DisjointSubgroupEquivCondition a 2 L L' J

def MatrixDetNumberFieldCondition : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < a → 𝒢.DisjointSubgroupEquivCondition a X L (dimInProof a 9 * L) J →
  𝒢.GenElimCondition a X L J f → 𝒢.AevalIdentityCondition_2 X L v u → (∀ i l, v i (f l) = 0) → LinearIndependent ℚ (𝒢.mvPolynomialIffEval u f).row →
    ¬ ComputableFactorialCondition (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPolynomialIffEval u f) (J / a)

def DualConditionCondition_4 : Prop := GrowthSteps.MonotoneConditionCondition → (∀ a, GrowthSteps.CharZeroMvPolynomialCondition_4 a (GrowthSteps.arithmeticInProof a)^[81]) → CharZeroMvPolynomialCondition_47
def DualConditionCondition_3 : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroMvPolynomialCondition_47 → CharZeroIsTranscendenceBasis
def DualConditionCondition_6 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroIsTranscendenceBasis → CharZeroGermCondition
def DualConditionCondition_7 : Prop := CharZeroGermCondition → PrimeCharPCondition_4
def DualConditionLiftConditionCondition_3 : Prop := CharZeroGermCondition → PrimeCharPCondition_4 → CharZeroGermCondition_2
def LiftCountCondition_3 : Prop := DualCondition_2 → CharZeroIsTranscendenceBasis → CharZeroGermCondition → InrInlCarrier
def DualConditionLiftConditionCondition_2 : Prop := GrowthSteps.MonotoneConditionCondition → (∀ a, GrowthSteps.NumberFieldMvPolynomialCondition_21 a (GrowthSteps.arithmeticInProof a)^[81]) → CharZeroIsTranscendenceBasis →
  CharZeroIsTranscendenceBasis_3
def DualConditionLiftConditionCondition : Prop := CharZeroIsTranscendenceBasis_3 → CharZeroGermCondition_7
def DualConditionLiftConditionCondition_4 : Prop := CharZeroPointCondition → DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroMvPolynomialCondition_47 → CharZeroGermCondition_4
def LiftCondition_9 : Prop := CharZeroMvPolynomialCondition_8 → CharZeroGermCondition → CharZeroGermCondition_4 → EtaleCoordinatesCardCondition
def UnivDualConditionCondition : Prop := One.NumberFieldRelativeInequalityAt → MatrixCondition_19 → CharZeroGermCondition → PrimeCharPCondition_4 → InrInlCarrier → MatrixDetNumberFieldCondition

end Arithmetic.V.SharpForm
