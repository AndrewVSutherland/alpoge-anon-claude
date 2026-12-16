module
public import P.PrimeDigitModels.FibRadiusFormulas.SetoidIdentity
public import P.PrimeDigitModels.FibRadiusFormulas.ToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

theorem powEqSum_7 {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ElimInrCondition_2 B γ (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => (ω v • OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ v ⊞₂ β v • OnePointMeasurableRealToNNRealTheory.V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (onePointZMod_7 N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + radius (fibZMod p N y s) ^ 2 := by
  rw [OnePointConeTheory_2.setoidIdentity_11 B hγ hI N ω β hy s]
  have hV : L2Filtration.IsOpposite (V B γ) (V' B γ) := zeroNeOneSub B hγ
  set Y := fibZMod p N y s with hAlgebraMapEqAeval
  set u := onePointZMod_14 N ω s
  set δ := onePointZMod_7 N ω
  set c := ∑ v ∈ N, (ω v * (1 / 2) + β v) with hc
  obtain ⟨logInProof_161, hLogHeightIdentity_2, hPowIdentity_50, hMatrixIdentity_249⟩ := OnePointConeTheory_2.matrixIdentity_330 B hγ hy s u
  obtain ⟨t, ht⟩ := OnePointConeTheory_2.fieldNeZero hγ u
  obtain ⟨hDetIdentity_4, hByIdentity_65, -, -⟩ := OnePointConeTheory_2.matrixIdentity_330 B hγ hy s t
  have hAevalIdentity_19 : conePairing Y (setoidInProof B γ u) = 0 := OnePointConeTheory_2.matrixEqZero_12 B hγ ht logInProof_161 hLogHeightIdentity_2 hDetIdentity_4 hByIdentity_65
  obtain ⟨hBoundaryEqCanonicalHeights, hLocIdentity_10⟩ := OnePointConeTheory_2.matrixEqZero_28 B hγ u
  have hSetoidIdentity_3 : RadialMetricAction.IdealIndRenameBindData (V B γ) (V' B γ) (δ • setoidInProof B γ u ⊞₂ Y) :=
    OnePointConeTheory_2.unfoldMatrixBound hV (OnePointConeTheory_2.monoFderiv (setoidInProof_7 B hγ hγ u).1 _) (invFunCard N s hV fun v hvImpl => ElimInrCondition_2.setoidInProof_7 hγ (hy v hvImpl))
  have hWV : conePairing (δ • setoidInProof B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := matrixBound (V B γ) (δ • setoidInProof B γ u) Y
    have h2 := matrixBound (V' B γ) (δ • setoidInProof B γ u) Y
    rw [matrixIdentity (V B γ) (δ • setoidInProof B γ u), matrixIdentity (V B γ) Y, matrixIdentity (V B γ) (_ ⊞₂ _), matrixIdentity_4, hBoundaryEqCanonicalHeights, hPowIdentity_50] at h1
    rw [matrixIdentity (V' B γ) (δ • setoidInProof B γ u), matrixIdentity (V' B γ) Y, matrixIdentity (V' B γ) (_ ⊞₂ _), matrixIdentity_4, hLocIdentity_10, hMatrixIdentity_249] at h2
    unfold RadialMetricAction.IdealIndRenameBindData at hSetoidIdentity_3
    linarith
  have hNeInProof : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have hVV : radius (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(setoidMembershipSetoidEq B hγ hNeInProof).1, powEqMatrix, ← matrixEqPow, ← matrixEqPow, matrixEqIntegral_4 B hγ hγ, matrixEqIntegral_4 B hγ hγ,
      matrixEqIntegral_4 B hγ hγ, if_pos rfl, if_pos rfl, if_neg hNeInProof]
    ring
  have hlength : radius (setoidInProof B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x => radius x ^ 2) (setoidIdentity_2 B hγ u).1
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, hBoundaryEqCanonicalHeights, ← matrixEqPow (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ u), matrixEqIntegral_4 B hγ hγ,
      if_pos rfl] at h
    rw [mul_pow, hVV] at h
    push_cast at h
    linarith
  rw [powEqMatrix, powEqMatrix, valuationIdentity_3, valuationIdentity_3, matrixIdentity_2, hWV, matrixIdentity_4, matrixIdentity (setoidInProof B γ u) Y, hAevalIdentity_19,
    mul_pow, mul_pow, hVV, hlength, hc]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem sumMembership_2 {ι : Type} (γ : ι → ℝ → ℝ≥0) (hγ : ∀ i, IsBoundedWeight p (γ i)) (a : ι → ℝ≥0) (S : Finset ι) :
    IsBoundedWeight p (∑ i ∈ S, a i • γ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact IsBoundedWeight.const 0
  | insert i S _ ih =>
    rw [Finset.sum_insert ‹_›]
    exact ((hγ i).smul (a i)).add ih

theorem sumEqZero_13 {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, hdisj i j hij μ, mul_zero]

theorem valueEqZero_93 : V B 0 = 0 := by
  have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h0 : IsBoundedWeight p (0 : ℝ → ℝ≥0) := IsBoundedWeight.const 0
  rw [(setoidMembershipSetoidEq B h0 h01Impl).1]
  have hz : ∀ t, B.F 0 (pointVector t) = 0 := fun t => valueEqZero_121 B h0 (valueNeZero_5 t) (fun _ _ => rfl)
  show B.F 0 (pointVector _) ⊞₂ B.F 0 (pointVector _) = 0
  rw [hz, hz, boxEqTop]

theorem valueEqZero_448 (N : Finset (OnePoint (ZMod p))) (μ : ℝ) :
    toNNRealInProof_14 N (fun _ => (0 : ℝ → ℝ≥0)) (fun _ => 0) μ = 0 := by
  simp [toNNRealInProof_14, valueEqZero_172]

theorem sumEqToNNReal {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, IsBoundedWeight p γ → ElimInrCondition_2 B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, IsBoundedWeight p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    radius (fibZMod p N (fun v => (natDegreeNeEval B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, toNNRealInProof_14 N (fun v => ∑ i ∈ S, a v i • γ i) (fun v => ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        radius (fibZMod p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (natDegreeNeEval B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := by
      intro v _
      show (B.F 0 (pointVector v) ⊞₂ V B 0) ⊞₂ y v = y v
      have h0 : IsBoundedWeight p (0 : ℝ → ℝ≥0) := IsBoundedWeight.const 0
      rw [valueEqZero_121 B h0 (valueNeZero_5 v) (fun _ _ => rfl), valueEqZero_93, boxEqTop, boxMidIdentityEq,
        boxEqTop]
    rw [memMapInvFunEq N s e]
    simp only [valueEqZero_448, integral_zero, zero_add]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hIsRatBound : ∀ v, IsBoundedWeight p (∑ j ∈ S, a v j • γ j) := fun v => sumMembership_2 γ hγ (a v) S
    have hSb : ∀ v, IsBoundedWeight p (∑ j ∈ S, b v j • γ j) := fun v => sumMembership_2 γ hγ (b v) S
    have e1 : fibZMod p N (fun v => (natDegreeNeEval B (a v i • γ i + ∑ j ∈ S, a v j • γ j) v ⊞₂
        V B (b v i • γ i + ∑ j ∈ S, b v j • γ j)) ⊞₂ y v) s =
        fibZMod p N (fun v => (a v i • natDegreeNeEval B (γ i) v ⊞₂ b v i • V B (γ i)) ⊞₂
          ((natDegreeNeEval B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v)) s :=
      memMapInvFunEq N s fun v hvImpl => zMod_8 B (hγ i) (hγ i) (hIsRatBound v) (hSb v) _ _ (hy v hvImpl) v
    have hy' : ∀ v ∈ N, ElimInrCondition_2 B (γ i) ((natDegreeNeEval B (∑ j ∈ S, a v j • γ j) v ⊞₂ V B (∑ j ∈ S, b v j • γ j)) ⊞₂ y v) :=
      fun v hvImpl => zModOnePoint_5 B (hγ i) (hIsRatBound v) (hSb v) (sumEqZero_13 γ hdisj (a v) hi)
        (sumEqZero_13 γ hdisj (b v) hi) (hy v hvImpl) v
    have h2 := powEqSum_7 B (hγ i) (hI i) N (fun v => a v i) (fun v => b v i) hy' s
    beta_reduce at h2
    rw [e1, h2, ih]
    have e3Impl : ∫ μ, toNNRealInProof_14 N (fun v => a v i • γ i + ∑ j ∈ S, a v j • γ j)
        (fun v => b v i • γ i + ∑ j ∈ S, b v j • γ j) μ ∂B.m =
        (2 * ((∑ v ∈ N, (a v i : ℝ)) / 2 + ∑ v ∈ N, (b v i : ℝ)) ^ 2 + (onePointZMod_7 N (fun v => a v i) : ℝ) ^ 2 / 2) *
          ∫ μ, (γ i μ * γ i μ : ℝ) ∂B.m +
        ∫ μ, toNNRealInProof_14 N (fun v => ∑ j ∈ S, a v j • γ j) (fun v => ∑ j ∈ S, b v j • γ j) μ ∂B.m := by
      rw [← integral_const_mul, ← integral_add ((integrableGtGaussianReal (hγ i) (hγ i) B.icoEqZero).const_mul _)
        (integrableToNNReal B N hIsRatBound hSb)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun μ =>
        toNNRealIdentity_15 N (hI i) (fun v => a v i) (fun v => b v i) _ _
          (fun v μ => sumEqZero_13 γ hdisj (a v) hi μ) (fun v μ => sumEqZero_13 γ hdisj (b v) hi μ) μ)
    rw [e3Impl]
    ring

end ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
