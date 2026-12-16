module
public import P.DiophantineApplications.PowerSeriesAtPoints.Base
public import P.DiophantineApplications.LocalHeightEstimates.AbsoluteValueIsNonarchimedean
public import P.DiophantineApplications.LocalHeightEstimates.NumberFieldFinitePlaceCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent
open NumberField Module Polynomial IntermediateField Arithmetic.V AbcStatement Corollaries.Curves

def NumberFieldDerivationCondition_2 : Prop := ∀ (k L F : Type) [Field k] [Field L] [Algebra k L] [Field F] [NumberField F] (M : Type)
  [Fintype M] (D : M → Derivation k L L) (z : PointImpl L F) (S : Finset L) (Ξ : M → Finset L) (E : ℝ),
    (∀ i, (Ξ i).Nonempty) → (∀ i, ∀ u ∈ Ξ i, z.val (D i u / u) ≠ 0) →
    (∀ (w : FinitePlace F) i, (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ i, w (z.val u) = 1) →
    MatrixDerivationCondition D z S Ξ E → ∃ (μ : M → InfinitePlace F → ℝ) (ν : M → FinitePlace F → ℝ),
      (∀ i v, 0 < μ i v) ∧ (∀ i w, 0 < ν i w) ∧ (∀ i, (Function.mulSupport (ν i)).Finite) ∧
      (∀ i v, ∀ u ∈ Ξ i, v (z.val (D i u / u)) ≤ μ i v) ∧
      (∀ i w, ∀ u ∈ Ξ i, ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) → w (z.val (D i u / u)) ≤ ν i w) ∧
      (∀ i v, ∃ u ∈ Ξ i, v (z.val (D i u / u)) = μ i v) ∧
      ∑ i, (∑ v, v.mult * Real.log (μ i v) + ∑ᶠ w, Real.log (ν i w)) / finrank ℚ F ≤ E

open Classical in
def CharZeroSmoothCondition_6 : Prop := CharZeroCardCarrierCondition → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : MatrixIsSymmHermiteHermiteData k K, 𝓑.SmoothImpl → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M))
    (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier), o ∉ Set.range j → a₀ ≠ a₁ → ∀ (finiteSet_6 : M → Finset P.L)
    (finiteSet_2 fixInProof_5 : Finset K), (∀ i, ∀ u ∈ finiteSet_6 i, u ∈ P.intermediateFieldGt (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ finiteSet_2, 𝓑.D u ≠ 0) → (∀ u ∈ fixInProof_5, 𝓑.D u ≠ 0) → ∃ Ξ hyInProof_2 : M → Finset P.L,
      FromBlocksDetCondition (P.pd ∘ Sum.inr) Ξ ∧ FromBlocksDetCondition (P.pd ∘ Sum.inr) hyInProof_2 ∧
      (∀ i, finiteSet_6 i ∪ (finiteSet_2 ∪ fixInProof_5).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ hyInProof_2 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ hyInProof_2 i) ∧
      ∀ i ∉ insert o (Set.range j), matrixIdentity_3 P j o a₀ a₁ i ∈ Ξ i

def ArithmeticFrameCondition_10 : Prop := CharZeroSmoothCondition_6 → NumberFieldDerivationCondition_2 → ArithmeticCondition_66 → MaxCondition_6 → ArithmeticCondition_99 → AbsoluteValueIsNonarchimedean_2 →
  Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition → CardConditionErrCondition

end Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent
