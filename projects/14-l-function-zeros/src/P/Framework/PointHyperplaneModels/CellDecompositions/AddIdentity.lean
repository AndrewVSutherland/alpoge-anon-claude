module

public import P.Framework.PointHyperplaneModels.CellDecompositions.OnePointZMod
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K}
namespace PerfectRingInftyTheory

section CoprimeCardCondition
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  rw [show Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) from rfl,
    Fintype.card_option, ZMod.card]
theorem onePointEqAdd (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, onePointIdentity, nsmul_eq_mul]; push_cast; ring
theorem leftInverseInvFunInjective (z : OnePoint (ZMod p) → M.F) (s) : onePoint_6 p z (onePointEmbedding (K := K) p s) = z s := by
  simp only [onePoint_6]; rw [Function.leftInverse_invFun (onePointEmbedding (K := K) p).injective s]
theorem sumIdentity_77 {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ onePoint_7 p K, F v = ∑ s, F (onePointEmbedding p s) :=
  Finset.sum_map _ _ _
theorem memMapZModMem {P : OnePoint K → Prop} (h : ∀ s, P (onePointEmbedding p s)) : ∀ v ∈ onePoint_7 p K, P v :=
  fun _ hvImpl => by obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl; exact h s
theorem zModEqOnePoint : onePointEmbedding p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  change OnePoint.map (algebraMap (ZMod p) K) ((0 : ZMod p) : OnePoint (ZMod p)) = _
  simp
theorem onePointIdentity_4 : onePointEmbedding p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem rationalPointSmul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    onePointEmbedding (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • onePointEmbedding (K := K) p s :=
  OnePoint.map_smul (algebraMap (ZMod p) K) γ s
private theorem onePointEqAdd_2 : (onePoint_7 p K).card = p + 1 := by
  simp only [onePoint_7, Finset.card_map, Finset.card_univ, onePointIdentity]
end CoprimeCardCondition

variable (z z' : OnePoint (ZMod p) → M.F)
theorem onePointMatrixEq : univInvFun_2 z = submoduleInProof_34 p (onePoint_7 p K) (onePoint_6 p z) := rfl
theorem matrixEq_4 (t : OnePoint K) : (univInvFun_2 z).ringHomBound t = frobeniusLimitFp z t := submoduleIdentity_2 p _ _ t
theorem matrixSumIdentity : submonoidEnd.DegMatrixCondition (onePoint_7 p K) (onePoint_6 p z) (univInvFun_2 z) := submoduleInProof_52 p _ _
theorem matrixIdentity_188 : radius (univInvFun_2 z) = matrixInProof_54 z := submoduleIdentity_7 p _ _ OnePoint.infty
theorem sumIdentity_228 (ξ : MonotoneCharZeroCondition p M) :
    submonoidEnd.TotalDegreeTopCondition (onePoint_7 p K) (onePoint_6 p z) ξ = ∑ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (z s) ξ - ξ.ringHomEqSupport := by
  unfold submonoidEnd.TotalDegreeTopCondition; rw [sumIdentity_77]; simp only [leftInverseInvFunInjective]
theorem distBound_118 : dist (univInvFun_2 z) (univInvFun_2 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sumIdentity_77, leftInverseInvFunInjective] using (matrixSumIdentity z).filterLeDist (matrixSumIdentity z')
theorem matrixLeSum_2 : matrixInProof_54 z ≤ ∑ s, radius (z s) := by
  have h := sumBound_5 p (onePoint_7 p K) (onePoint_6 p z) OnePoint.infty
  simp only [sumIdentity_77, leftInverseInvFunInjective] at h; exact h
theorem matrixBound_36 : matrixInProof_54 z ≤ matrixInProof_54 z' + ∑ s, dist (z s) (z' s) := by
  rw [← matrixIdentity_188 z, ← matrixIdentity_188 z']; unfold radius
  linarith [dist_triangle (univInvFun_2 z) (univInvFun_2 z') 0, distBound_118 z z']
theorem sumIdentity_174 (t : OnePoint K) : (frobeniusLimitFp z t).firstMoment = ∑ s, (z s).firstMoment := by
  have h := sumIdentity_12 p (onePoint_7 p K) (onePoint_6 p z) t
  simp only [sumIdentity_77, leftInverseInvFunInjective] at h; exact h
theorem matrixBound_125 (y : M.F) : ∑ s, conePairing (z s) y ≤ conePairing (univInvFun_2 z) (submonoidEnd.coeffEqSupport _ y) := by
  have h := (matrixSumIdentity z).le (submonoidEnd.coeffEqSupport _ y) (by simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9])
  rw [submonoidEnd.matrixIdentity_49, sumIdentity_77] at h; simp only [leftInverseInvFunInjective] at h
  exact h.trans_eq (matrixIdentity _ _)
theorem appZMod (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    univInvFun_2 (fun s => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z s)) = (univInvFun_2 z).hom φ hφ :=
  appSubmodule p _ _ φ hφ
theorem algebraMapIdentity_101 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    univInvFun_2 (fun s => z (γ • s)) = (univInvFun_2 z).algebraMapInProof_7 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  refine submonoidEnd.submonoidEndStepEq _ _ fun t => ?_
  rw [submonoidEnd.algebraMapEqAdd, matrixEq_4, matrixEq_4]
  set γ' := γ.map (algebraMap (ZMod p) K)
  have hinv : ∀ u, γ'⁻¹ • onePointEmbedding (K := K) p u = onePointEmbedding p (γ⁻¹ • u) := fun u => by rw [rationalPointSmul, map_inv]
  have himgImpl : (onePoint_7 p K).image (γ' • ·) = onePoint_7 p K := by
    ext v
    simp only [onePoint_7, Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu⟩, hvImpl⟩ => ⟨γ • u, by rw [rationalPointSmul, hu, hvImpl]⟩,
      fun ⟨u, hu⟩ => ⟨onePointEmbedding p (γ⁻¹ • u), ⟨_, rfl⟩, by rw [← rationalPointSmul, smul_inv_smul, hu]⟩⟩
  have h := imageIdentity p (onePoint_7 p K) (onePoint_6 p fun s => z (γ • s)) t γ'
  rw [himgImpl] at h
  refine h.symm.trans (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_)
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [hinv, leftInverseInvFunInjective, smul_inv_smul]; exact (leftInverseInvFunInjective z u).symm
theorem addIdentity_513 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (t : ℝ≥0) :
    univInvFun_2 (fun s => z s ⊞₂ t • n) = univInvFun_2 z ⊞₂ submonoidEnd.coeffEqSupport _ (((p + 1) * t) • n) := by
  have h := submoduleIdentity_28 p (onePoint_7 p K) (onePoint_6 p z) hn
    (memMapZModMem fun s => by rw [leftInverseInvFunInjective]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, onePointEqAdd_2, nsmul_eq_mul] at h; push_cast at h; exact h
theorem addIdentity_201 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (t : ℝ≥0)
    (v : OnePoint K) :
    frobeniusLimitFp (fun s => z s ⊞₂ t • n) v = frobeniusLimitFp z v ⊞₂ ((p + 1) * t) • n := by
  have h := sumIdentity_6 p (onePoint_7 p K) (onePoint_6 p z) v hn
    (memMapZModMem fun s => by rw [leftInverseInvFunInjective]; exact hk s) (fun _ => t)
  rw [Finset.sum_const, onePointEqAdd_2, nsmul_eq_mul] at h; push_cast at h; exact h
theorem matrixIdentity_216 (γ : GL (Fin 2) (ZMod p)) : matrixInProof_54 (fun s => z (γ • s)) = matrixInProof_54 z :=
  ResidueGeometry.matrixIdentity_216 γ z
theorem appMatrix (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    matrixInProof_54 (fun s => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z s)) = matrixInProof_54 z :=
  appOnePoint φ hφ z

omit [Infinite K] in
theorem yIdentity_11 (c : TopIntSmulSubData M) {y : M.F} (h : L2Filtration.PairingsCancelOnSteps c.z c.z' y) : c.valueNonnegPolynomialLe.mapFiltration y = y :=
  L2Filtration.xEqY_3 dense_univ fun a _ => by rw [FiniteMassSubmoduleSystem.LaxHom.stepEqApp]; exact c.sIdentity_8 (h a)
omit [Infinite K] in
theorem appTopInProof (c : TopIntSmulSubData M) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    ∃ c' : TopIntSmulSubData N, c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z ∧ c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z' := by
  obtain ⟨h₁, h₂, h₃⟩ := c.int
  refine ⟨⟨FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z, FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z', c.R, FiniteMassSubmoduleSystem.coneInProof_5 φ hφ c.topInProof,
    ⟨fun a => ?_, ?_, ?_⟩⟩, rfl, rfl⟩ <;> simp only [FiniteMassSubmoduleSystem.coneEqApp]
  · rw [h₁ a]
  · rw [h₂, SubmoduleSystem.Hom.appEqTop]
  · rw [h₃, SubmoduleSystem.Hom.appEqBot]
theorem appHz_4 (c : TopIntSmulSubData M) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (c' : TopIntSmulSubData N)
    (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') (y : M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ (c.valueNonnegPolynomialLe.mapFiltration y) = c'.valueNonnegPolynomialLe.mapFiltration (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) := by
  have e : (submonoidEnd.coeffEqSupport (Frobenius.ackMembership K) y).hom φ hφ = submonoidEnd.coeffEqSupport _ (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) :=
    L2Filtration.ext (funext fun _ => rfl)
  have h := submonoidEnd.appHz (submonoidEnd.coeffEqSupport (Frobenius.ackMembership K) y) 0 OnePoint.infty c φ hφ c' hz hz'
  rwa [e, submonoidEnd.submonoidEndComapBoundEq_2, submonoidEnd.submonoidEndComapBoundEq_2, eq_comm] at h

variable (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M)
theorem subAppGt (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (univInvFun_2 fun s => z (γ • s)).subInProof_12 j (onePointEmbedding p u) c = (univInvFun_2 z).subInProof_12 j (onePointEmbedding p (γ • u)) c := by
  classical
  rw [algebraMapIdentity_101, submonoidEnd.algebraMapIdentity_29, rationalPointSmul]
theorem appHz_2 (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (c' : TopIntSmulSubData N) (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ ((univInvFun_2 z).subInProof_12 j s c) =
      (univInvFun_2 fun s => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z s)).subInProof_12 j s c' := by
  rw [appZMod z φ hφ, submonoidEnd.appHz _ _ _ _ φ hφ c' hz hz']
theorem onePointIdentity_16 : ((univInvFun_2 z).subInProof_12 j s c).rankMeasure = (frobeniusLimitFp z OnePoint.infty).rankMeasure := by
  rw [submonoidEnd.matrixIdentityMatrixEq_2, ← matrixEq_4, submonoidEnd.arithmeticActionDistinct_2]
theorem matrixIdentity_211 : radius ((univInvFun_2 z).subInProof_12 j s c) = matrixInProof_54 z := by
  rw [submonoidEnd.matrixIdentityMatrixEq_3, matrixIdentity_188]
variable {c}
omit [Algebra (ZMod p) K] in
theorem matrixBound_150 (ξ : MonotoneCharZeroCondition p M) {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps c.z c.z' y) :
    conePairing ξ (submonoidEnd.coeffEqSupport _ y) ≤ conePairing (ξ.subInProof_12 j s c) y := by
  simpa only [submonoidEnd.submonoidEndComapBoundEq_2, yIdentity_11 c hy] using submonoidEnd.matrixBound_60 ξ (submonoidEnd.coeffEqSupport _ y) j s c
theorem matrixBound_81 {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps c.z c.z' y) :
    ∑ s, conePairing (z s) y ≤ conePairing ((univInvFun_2 z).subInProof_12 j s c) y :=
  (matrixBound_125 z y).trans (matrixBound_150 j s (univInvFun_2 z) hy)
variable {z} {n n' : M.F}
theorem matrixIdentity_323 (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s))
    (h₁ : L2Filtration.PairingsCancelOnSteps c.z c.z' n) (h₂ : L2Filtration.PairingsCancelOnSteps c.z c.z' n') :
    conePairing ((univInvFun_2 z).subInProof_12 j s c) n = ∑ s, conePairing (z s) n ∧
      conePairing (univInvFun_2 z) (submonoidEnd.coeffEqSupport _ n) = ∑ s, conePairing (z s) n ∧ IdealIndRenameBindData n n' ((univInvFun_2 z).subInProof_12 j s c) := by
  have : ∑ s, conePairing (z s) n + ∑ s, conePairing (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun u _ => (hn.sEqStep (z u)).1 (hk u)
  have := matrixBound_81 z j s h₁
  have := matrixBound_81 z j s h₂
  have := hn.matrixNonpos ((univInvFun_2 z).subInProof_12 j s c)
  have := matrixBound_150 j s (univInvFun_2 z) h₁
  have := matrixBound_125 z n
  refine ⟨by linarith, by linarith, ?_⟩
  change conePairing _ n + conePairing _ n' = 0; linarith
theorem addIdentity_261 (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s))
    (h₁ : L2Filtration.PairingsCancelOnSteps c.z c.z' n) (h₂ : L2Filtration.PairingsCancelOnSteps c.z c.z' n') (t : ℝ≥0) :
    (univInvFun_2 fun s => z s ⊞₂ t • n).subInProof_12 j s c ⊞₂ ((p + 1) * t) • n' =
      (univInvFun_2 z).subInProof_12 j s c := by
  obtain ⟨e₁, e₂, hparImpl⟩ := matrixIdentity_323 j s hn hk h₁ h₂
  set m : ℝ≥0 := (p + 1) * t
  have hc : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) (m • n)).subInProof_12 j s c = m • n := by
    rw [submonoidEnd.submonoidEndComapBoundEq_2, yIdentity_11 c (c.topInProof.smulStep h₁ m)]
  have hip : conePairing ((univInvFun_2 z).subInProof_12 j s c) ((submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) (m • n)).subInProof_12 j s c) =
      conePairing (univInvFun_2 z) (submonoidEnd.coeffEqSupport _ (m • n)) := by
    rw [hc, submonoidEnd.matrixLintegralCongrEq, matrixIdentity_2, matrixIdentity_2, e₁, e₂]
  have h := L2Filtration.distIdentityEq (submonoidEnd_2.submonoidEndSub j s c) (submonoidEnd_2.onePointSubmonoidEndEq j s c) (submonoidEnd_2.submonoidEndEqTop_4 j s c) _ _ hip
  change submonoidEnd.subInProof_12 _ j s c = submonoidEnd.subInProof_12 _ j s c ⊞₂ submonoidEnd.subInProof_12 _ j s c at h
  rw [addIdentity_513 z hn hk t, h, hc]
  exact (hn.smul m).xIdentity_4 (hn.smulStepCondition ((hn.iffStepAddComm).2 hparImpl) m)

end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry
