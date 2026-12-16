module
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AevalIdentityCondition
public import P.PrimeDigitModels.StableGLModPrimePower.Shift
public import P.PrimeDigitModels.StableGLModPrimePower.CardMapLeOfEqGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

theorem matrixEqZero_105 {n n' z : M.F} (h : RadialMetricAction.IdealIndRenameBindData n n' z) (h₁ : 0 ≤ conePairing z n) (h₂ : 0 ≤ conePairing z n') :
    conePairing z n = 0 := by
  unfold RadialMetricAction.IdealIndRenameBindData at h; linarith

theorem unfoldMatrixBound {n n' x y : M.F} (hn : L2Filtration.IsOpposite n n') (hx : RadialMetricAction.IdealIndRenameBindData n n' x) (hy : RadialMetricAction.IdealIndRenameBindData n n' y) :
    RadialMetricAction.IdealIndRenameBindData n n' (x ⊞₂ y) := by
  unfold RadialMetricAction.IdealIndRenameBindData at *
  have h0 : n ⊞₂ n' = 0 := hn
  have h1 := matrixBound (x ⊞₂ y) n n'
  rw [h0, matrixEqZero] at h1
  have h2 := matrixBound n x y
  have h3 := matrixBound n' x y
  rw [matrixIdentity n x, matrixIdentity n y, matrixIdentity n (x ⊞₂ y)] at h2
  rw [matrixIdentity n' x, matrixIdentity n' y, matrixIdentity n' (x ⊞₂ y)] at h3
  linarith

theorem monoFderiv {n n' x : M.F} (hx : RadialMetricAction.IdealIndRenameBindData n n' x) (a : ℝ≥0) : RadialMetricAction.IdealIndRenameBindData n n' (a • x) := by
  unfold RadialMetricAction.IdealIndRenameBindData at *
  rw [matrixIdentity_4, matrixIdentity_4, ← mul_add, hx, mul_zero]


section Plane
variable (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {y : M.F}
include hγ

theorem fieldNeZero (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  by_cases hs : s = OnePoint.infty
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, Ne.symm hs⟩

theorem topInProof_39 {s t : OnePoint (ZMod p)} (h : t ≠ s) : L2Filtration.IsOpposite (natDegreeNeEval B γ s) (hyp B γ t) :=
  B.topInProof hγ (linearMapZeroApply t) (valueNeZero_72 h)

theorem ElimInrCondition_2.matrixEqStar (hy : ElimInrCondition_2 B γ y) (s : OnePoint (ZMod p)) : conePairing y (natDegreeNeEval B γ s) = 0 ∧ conePairing y (hyp B γ s) = 0 := by
  obtain ⟨t, ht⟩ := fieldNeZero hγ s
  have h1 := ElimInrCondition_2.topSetoid hγ hy ht
  have h2 := ElimInrCondition_2.topSetoid hγ hy (Ne.symm ht)
  exact ⟨matrixEqZero_105 h1 (hy s).1 (hy t).2,
    by have := matrixEqZero_105 h2 (hy t).1 (hy s).2; unfold RadialMetricAction.IdealIndRenameBindData at h2; linarith⟩

theorem ElimInrCondition_2.topSetoidMembershipEq (hy : ElimInrCondition_2 B γ y) : conePairing y (V B γ) = 0 ∧ conePairing y (V' B γ) = 0 := by
  have hNeInProof : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  obtain ⟨hV, hV'⟩ := setoidMembershipSetoidEq B hγ hNeInProof
  have h1 := matrixBound y (natDegreeNeEval B γ ((0 : ZMod p) : OnePoint (ZMod p))) (natDegreeNeEval B γ OnePoint.infty)
  have h2 := matrixBound y (hyp B γ ((0 : ZMod p) : OnePoint (ZMod p))) (hyp B γ OnePoint.infty)
  rw [← hV] at h1; rw [← hV'] at h2
  have hp := ElimInrCondition_2.setoidInProof_7 hγ hy
  unfold RadialMetricAction.IdealIndRenameBindData at hp
  have a0 := hy ((0 : ZMod p) : OnePoint (ZMod p)); have a1 := hy OnePoint.infty
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, ElimInrCondition_2 B γ (z v))
include hz

theorem matrixIdentity_330 (s u : OnePoint (ZMod p)) : conePairing (fibZMod p N z s) (natDegreeNeEval B γ u) = 0 ∧ conePairing (fibZMod p N z s) (hyp B γ u) = 0 ∧
    conePairing (fibZMod p N z s) (V B γ) = 0 ∧ conePairing (fibZMod p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := fieldNeZero hγ u
  have hlh : natDegreeNeEval B γ u ⊞₂ hyp B γ t = 0 := topInProof_39 B hγ ht
  have hToNNRealEqToNNRealLeToNNReal : natDegreeNeEval B γ t ⊞₂ hyp B γ u = 0 := topInProof_39 B hγ (Ne.symm ht)
  have hVV : V B γ ⊞₂ V' B γ = 0 := zeroNeOneSub B hγ
  refine ⟨OnePointIcoTheory.valueEqZero_115 hlh (fun v hvImpl => ⟨(ElimInrCondition_2.matrixEqStar B hγ (hz v hvImpl) u).1, (ElimInrCondition_2.matrixEqStar B hγ (hz v hvImpl) t).2⟩) s,
    OnePointIcoTheory.valueEqZero_115 ((boxMidIdentityEq _ _).trans hToNNRealEqToNNRealLeToNNReal) (fun v hvImpl => ⟨(ElimInrCondition_2.matrixEqStar B hγ (hz v hvImpl) u).2,
      (ElimInrCondition_2.matrixEqStar B hγ (hz v hvImpl) t).1⟩) s,
    OnePointIcoTheory.valueEqZero_115 hVV (fun v hvImpl => ElimInrCondition_2.topSetoidMembershipEq B hγ (hz v hvImpl)) s,
    OnePointIcoTheory.valueEqZero_115 ((boxMidIdentityEq _ _).trans hVV) (fun v hvImpl => (ElimInrCondition_2.topSetoidMembershipEq B hγ (hz v hvImpl)).symm) s⟩

end Plane


theorem sumIdentity_83 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hk : ∀ v ∈ N, RadialMetricAction.IdealIndRenameBindData n n' (z v)) (c : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => z v ⊞₂ c v • n) s = fibZMod p N z s ⊞₂ (∑ v ∈ N, c v) • n := by
  unfold fibZMod
  have h := PrimePowerModules.InftyIsDenseTheory.toNatIdentity (p := p) (N := N.map (onePointEmbedding p)) (z := fun u => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) u)) hn
    (by intro u hu; obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_map.1 hu; simpa using hk v hvImpl)
    (fun u => c (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) u)) (onePointEmbedding p s)
  rw [h, Finset.sum_map]
  simp

section IndicatorProfiles
variable (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
include hγ

theorem matrixEqZero_12 {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : conePairing z (natDegreeNeEval B γ u) = 0)
    (hh : conePairing z (hyp B γ u) = 0) (hl' : conePairing z (natDegreeNeEval B γ t) = 0) (hh' : conePairing z (hyp B γ t) = 0) : conePairing z (setoidInProof B γ u) = 0 := by
  have e1 : 0 ≤ conePairing z (setoidInProof B γ u) := by
    unfold setoidInProof; rw [matrixIdentity_2]
    have := matrixBound z (natDegreeNeEval B γ u) (hyp B γ u); exact mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ conePairing z (setoidInProof B γ t) := by
    unfold setoidInProof; rw [matrixIdentity_2]
    have := matrixBound z (natDegreeNeEval B γ t) (hyp B γ t); exact mul_nonneg (by positivity) (by linarith)
  have h0 : setoidInProof B γ u ⊞₂ setoidInProof B γ t = 0 := setoidInProof_14 B hγ (Ne.symm ht)
  have e3Impl := matrixBound z (setoidInProof B γ u) (setoidInProof B γ t)
  rw [h0, matrixEqZero] at e3Impl
  linarith

theorem matrixEqZero_28 (u : OnePoint (ZMod p)) : conePairing (setoidInProof B γ u) (V B γ) = 0 ∧ conePairing (setoidInProof B γ u) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := fieldNeZero hγ u
  obtain ⟨hV, hV'⟩ := setoidMembershipSetoidEq B hγ (Ne.symm ht)
  have hparImpl := (setoidInProof_7 B hγ hγ u).1
  unfold RadialMetricAction.IdealIndRenameBindData at hparImpl
  have hOnePoint_4 := matrixEqIntegral_4 B hγ hγ u u
  have hOnePoint_2 := matrixEqIntegral_6 B hγ hγ t u
  have hByIdentity_47 := matrixEqIntegral_6 B hγ hγ u u
  have hOnePoint_7 := matrixEqIntegral_6 B hγ hγ u t
  have logHeightInProof_13 := matrixEqIntegral_5 B hγ hγ u u
  have hOnePoint_3 := matrixEqIntegral_5 B hγ hγ u t
  have hOnePoint_6 := matrixEqIntegral_4 B hγ hγ u t
  simp only [if_true, ↓reduceIte, if_neg ht, if_neg (Ne.symm ht)] at hOnePoint_4 hOnePoint_2 hByIdentity_47 hOnePoint_7 logHeightInProof_13 hOnePoint_3 hOnePoint_6
  have a1 : 0 ≤ conePairing (setoidInProof B γ u) (V B γ) := by
    rw [matrixIdentity]; unfold setoidInProof; rw [matrixIdentity_2]
    have b1Impl := matrixBound (V B γ) (natDegreeNeEval B γ u) (hyp B γ u)
    have b2Impl := matrixBound (hyp B γ u) (natDegreeNeEval B γ u) (natDegreeNeEval B γ t)
    rw [← hV] at b2Impl
    have b3Impl := matrixBound (natDegreeNeEval B γ u) (natDegreeNeEval B γ u) (natDegreeNeEval B γ t)
    rw [← hV] at b3Impl
    rw [matrixIdentity (V B γ) (natDegreeNeEval B γ u), matrixIdentity (V B γ) (hyp B γ u)] at b1Impl
    rw [matrixIdentity (hyp B γ u) (natDegreeNeEval B γ u), matrixIdentity (hyp B γ u) (natDegreeNeEval B γ t)] at b2Impl
    have : 0 ≤ conePairing (V B γ) (natDegreeNeEval B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  have a2 : 0 ≤ conePairing (setoidInProof B γ u) (V' B γ) := by
    rw [matrixIdentity]; unfold setoidInProof; rw [matrixIdentity_2]
    have b1Impl := matrixBound (V' B γ) (natDegreeNeEval B γ u) (hyp B γ u)
    have b2Impl := matrixBound (natDegreeNeEval B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at b2Impl
    have b3Impl := matrixBound (hyp B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at b3Impl
    rw [matrixIdentity (V' B γ) (natDegreeNeEval B γ u), matrixIdentity (V' B γ) (hyp B γ u)] at b1Impl
    have : 0 ≤ conePairing (V' B γ) (natDegreeNeEval B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  constructor <;> linarith

end IndicatorProfiles

end ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
