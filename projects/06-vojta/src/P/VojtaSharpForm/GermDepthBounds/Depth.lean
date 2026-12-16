import P.AbcRelativeForms.PlaceDeformations.ArithmeticRelativeFormCondition
import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
import P.VojtaSharpForm.JacobianHeightDescent.GermDerivation
import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.TowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)
open AbcStatement (tower)
open Fintype (card)

def InfinitePlaceFinitePlaceCondition_2 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, matrixDet_3 x V (a w) ≠ 0) →
  (∀ w, matrixDet_3 x V (b w) ≠ 0) → infinitePlaceMult (matrixDet_3 x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c

def CardFinrankCondition (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, Bounded (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ TangentImpl (dualNumber_3 R) x V

def minpolyInl {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2

def arithmeticInProof_35 (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))

def arithmeticExplicitInequalities_2 (a β : ℕ) : ℕ := logInProof_15 0 (arithmeticInProof_35 a β) ^ 4

def depth (a β : ℕ) : ℕ := dimInProof (arithmeticExplicitInequalities_2 a β) 9 * finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β)

def depthInProof_12 (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * arithmeticExplicitInequalities_2 a β

def MvPolynomialBoundedDegreeCondition_11 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), Bounded g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))

def CharZeroGermCondition_6 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.IntermediateFieldValMaskMaskData a X L k → 𝒢'.IntermediateFieldValMaskMaskData a X L k

def NumberFieldMvPolynomialCondition_134 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  CardFinrankCondition a β R x V → arithmeticInProof_35 a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.CoeffEvalCondition X L (c k) ∧ 𝒢.z.val (c k) = minpolyInl x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.FieldIdentitySubmatrixCondition (arithmeticInProof_35 a β) X (L + dimInProof a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (dualNumber_3 R l) = 0) ∧
        MvPolynomialBoundedDegreeCondition_4 (arithmeticInProof_35 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ

def NumberFieldGermCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.AbsoluteValueCastCondition n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.mvPolynomialIffEval u f = U.map Rat.cast → (∀ w i, CoeffCondition_6 w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      InfinitePlaceExpCondition N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.mvPolynomialIffEval u ξ)

def CharZeroGermCondition_12 : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.IntermediateFieldValMaskMaskData a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.CoeffEvalCondition X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → TangentImpl ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.mvPolynomialIffEval 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        MatrixDerivationCondition X (size (L + dimInProof a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0

def NumberFieldGermCondition_5 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.DisjointSubgroupEquivCondition (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.CoeffEvalCondition X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.FieldIdentitySubmatrixCondition (arithmeticInProof_35 a β) X (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) ξ →
  MvPolynomialBoundedDegreeCondition_4 (arithmeticInProof_35 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        InfinitePlaceExpCondition N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.mvPolynomialIffEval 𝒢'.D ξ)

def NumberFieldMvPolynomialCondition_149 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  CardFinrankCondition a β R x V → 𝒢.DisjointSubgroupEquivCondition (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.CoeffEvalCondition X L (c k) ∧ 𝒢.z.val (c k) = minpolyInl x k ∧ logHeight₁ (minpolyInl x k) ≤ 2 * J) →
    Exceptional (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ InfinitePlaceFinitePlaceCondition_2 x V (J / 2 ^ β)

def NumberFieldMvPolynomialCondition_112 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, CardFinrankCondition a β R x V →
  (2 ^ size (depthInProof_12 a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    Exceptional (2 ^ size (depthInProof_12 a β)) (x ∘ .inl) ∨ InfinitePlaceFinitePlaceCondition_2 x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)

def NumberFieldMvPolynomialCondition_154 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, CardFinrankCondition a β R x V →
    InfinitePlaceFinitePlaceCondition_2 x V (arithmeticInProof_35 a β * (1 + ∑ i, logHeight₁ (x (.inl i))))

def SizeDepthCondition_2 : Prop := ∀ a β, arithmeticInProof_35 a β * (1 + 2 ^ size (depthInProof_12 a β)) ≤ towerInProof a β

def OneCondition : Prop := MonotoneConditionCondition → MvPolynomialBoundedDegreeCondition → (∀ a, CharZeroMvPolynomialCondition_4 a (arithmeticInProof a)^[81]) → GermSizeCondition → CharZeroGermCondition_4 →
  NumberFieldMvPolynomialCondition_134
def OneCondition_2 : Prop := UltrafilterLogDerivatives.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4 → One.MatrixPrimeCondition_2 → PrimesMatrixCondition_2 → NumberFieldGermCondition_10
def LangConditionCondition_2 : Prop := CharZeroGermCondition → PrimeCharPCondition_4 → InrInlCarrier → CharZeroGermCondition_12
def LangConditionCondition : Prop := CharZeroGermCondition → GermSizeCondition → LogFinInfCondition → MvPolynomialBoundedDegreeCondition_11 → CharZeroGermCondition_6 → CharZeroGermCondition_3 → GermFinInfCondition →
  NumberFieldGermCondition_10 → NumberFieldGermCondition_5
def LangCondition_17 : Prop := MvPolynomialBoundedDegreeCondition → CharZeroGermCondition → LogFinInfCondition → CharZeroGermCondition_6 → NumberFieldMvPolynomialCondition_134 → NumberFieldGermCondition_5 → CharZeroGermCondition_12 → NumberFieldMvPolynomialCondition_6 →
  NumberFieldMatrixCondition_12 → NumberFieldMvPolynomialCondition_149
def LangCondition_12 : Prop := EffectiveLogDerivatives.mvPolynomialMatrix.NumberFieldMinpolyCondition → CharZeroGermCondition → GermSizeCondition → LogFinInfCondition → EtaleCoordinatesCardCondition → NumberFieldMvPolynomialCondition_149 →
  NumberFieldMvPolynomialCondition_112
def LangCondition_10 : Prop := MonotoneConditionCondition → MvPolynomialBoundedDegreeCondition → CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → IntermediateFieldSubmoduleMatrixData NumberFieldQuotOfSizeCondition → IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_9 →
  IntermediateFieldSubmoduleMatrixData LangImpl.NumberFieldPolynomialCondition → NumberFieldMvPolynomialCondition_154
def TowerConditionCondition_3 : Prop := LogFinInfCondition → SizeDepthCondition_2
def TowerConditionCondition_4 : Prop := NumberFieldMvPolynomialCondition_112 → NumberFieldMvPolynomialCondition_154 → SizeDepthCondition_2 → TowerCondition_5

end Arithmetic.V.SharpForm
