module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.IsAdmissibleWindow

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (IsNonzeroFinitelySupported FpDual SmulBoxSpanDisjointUnionRightData submoduleInProof_34 rangeConditionOnePointEq sumIdentity_6)
export _root_.ArithmeticProofFramework.ResidueGeometry (onePointLab distBound_8 matrixBound_6 invFunEqU onePointEmbedding)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

private theorem invFunEqU (u : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding p : OnePoint (ZMod p) ↪ OnePoint (PrimeFieldClosure p)) (onePointEmbedding p u) = u :=
  Function.leftInverse_invFun (onePointEmbedding p).injective u

private theorem invFunInProof_2 (v : OnePoint (ZMod p)) : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v) = v :=
  Function.leftInverse_invFun (onePointEmbedding p).injective v

section PlaceSumIdentityCondition

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

private theorem invFunInProof {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) :
    ∀ v ∈ C.map (onePointEmbedding p), L2Filtration.PairingsCancelOnSteps n n' (z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) := by
  intro v hvImpl
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [invFunInProof_2]
  exact (L2Filtration.IsOpposite.iffStepAddComm hn).2 (hk u hu)

theorem memMapInvFunEq (h : ∀ v ∈ C, z v = z' v) : fibZMod p C z s = fibZMod p C z' s := by
  unfold fibZMod
  exact rangeConditionOnePointEq _ _ _ _ _ fun v hvImpl => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl; rw [invFunEqU]; exact h u hu

theorem distBound_33 : dist (fibZMod p C z s) (fibZMod p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  unfold fibZMod
  refine (distBound_8 _ _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, invFunEqU]

theorem sumBound_10 (u : M.F) : ∑ v ∈ C, conePairing (z v) u ≤ conePairing (fibZMod p C z s) u := by
  unfold fibZMod
  refine le_of_eq_of_le ?_ (matrixBound_6 _ _ _ _ u)
  simp only [Finset.sum_map, invFunEqU]

theorem invFunCard {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) :
    RadialMetricAction.IdealIndRenameBindData n n' (fibZMod p C z s) := by
  unfold fibZMod
  refine (L2Filtration.IsOpposite.iffStepAddComm hn).1 (onePointLab _ _ _ _ hn fun v hvImpl => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [invFunEqU]; exact (L2Filtration.IsOpposite.iffStepAddComm hn).2 (hk u hu)

theorem cardIdentity_36 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, RadialMetricAction.IdealIndRenameBindData n n' (z v)) (c : ℝ≥0) :
    fibZMod p C (fun v => z v ⊞₂ c • n) s = fibZMod p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold fibZMod
  have := sumIdentity_6 p _ (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) hn (fun v hvImpl => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [invFunEqU]; exact (L2Filtration.IsOpposite.iffStepAddComm hn).2 (hk u hu)) (fun _ => c)
  simpa [Finset.sum_const, Finset.card_map, nsmul_eq_mul] using this

end PlaceSumIdentityCondition

structure KeepKeepData (n₀ n₀' n₁ n₁' : M.F) : Prop where
  hValueEqZero_7 : n₀ ⊞₂ n₀' = 0
  hValueEqZero_2 : n₁ ⊞₂ n₁' = 0
  keep : RadialMetricAction.IdealIndRenameBindData n₀ n₀' n₁

def KeepCondition (n₀ n₀' n₁ n₁' x : M.F) : Prop := RadialMetricAction.IdealIndRenameBindData n₀ n₀' x ∧ RadialMetricAction.IdealIndRenameBindData n₁ n₁' x

namespace KeepKeepData

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : KeepKeepData n₀ n₀' n₁ n₁')

include T

private theorem boxKeep_2 (hx : RadialMetricAction.IdealIndRenameBindData n₀ n₀' x) (c : ℝ≥0) : RadialMetricAction.IdealIndRenameBindData n₀ n₀' (x ⊞₂ c • n₁) :=
  IdealIndRenameBindData.box T.hValueEqZero_7 hx (T.keep.smul c)

theorem boxOnePoint (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) : KeepCondition n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨IdealIndRenameBindData.box T.hValueEqZero_7 hx.1 hy.1, IdealIndRenameBindData.box T.hValueEqZero_2 hx.2 hy.2⟩

theorem boxKeep {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, KeepCondition n₀ n₀' n₁ n₁' (z v)) (s) : KeepCondition n₀ n₀' n₁ n₁' (fibZMod p C z s) := by
  exact ⟨invFunCard C s T.hValueEqZero_7 fun v hvImpl => (hz v hvImpl).1, invFunCard C s T.hValueEqZero_2 fun v hvImpl => (hz v hvImpl).2⟩

theorem shift (hx : RadialMetricAction.IdealIndRenameBindData n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [boxIdentity, boxMidIdentityEq (c • n₀), (IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_7 c) (hx.stepCondition c) ((T.keep.smul c).stepCondition c)).symm]

theorem elimInProof (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (IdealIndRenameBindData.box T.hValueEqZero_7 hx.1 hy.1), T.shift hy.1, IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_2 c) (hx.2.stepCondition c)
    (hy.2.stepCondition c), IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_7 c) (hx.1.stepCondition c)
    ((IdealIndRenameBindData.box T.hValueEqZero_7 hy.1 (T.keep.smul c)).stepCondition c)]

theorem distBound (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, IdealIndRenameBindData.distBound (valueEqZero_12 T.hValueEqZero_7 c) ((IdealIndRenameBindData.box T.hValueEqZero_7 hx.1 (T.keep.smul c)).stepCondition c)
    ((IdealIndRenameBindData.box T.hValueEqZero_7 hy.1 (T.keep.smul c)).stepCondition c), IdealIndRenameBindData.distBound (valueEqZero_12 T.hValueEqZero_2 c) (hx.2.stepCondition c)
    (hy.2.stepCondition c)]

theorem shiftElimEq (hx : KeepCondition n₀ n₀' n₁ n₁' x) (hy : KeepCondition n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (IdealIndRenameBindData.box T.hValueEqZero_7 hx.1 hy.1), boxMidIdentityEq (c • n₀) x, boxMidIdentityEq (c • n₁) y, boxMidIdentityEq (x ⊞₂ c • n₀),
    ← IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_7 c) ((IdealIndRenameBindData.box T.hValueEqZero_7 hy.1 (T.keep.smul c)).stepCondition c) (hx.1.stepCondition c),
    boxMidIdentityEq (y ⊞₂ c • n₁) x, ← IdealIndRenameBindData.elimInProof (valueEqZero_12 T.hValueEqZero_2 c) (hx.2.stepCondition c) (hy.2.stepCondition c)]

theorem topSetoidMembershipEq (hx : RadialMetricAction.IdealIndRenameBindData n₀ n₀' x) : conePairing x (n₀ ⊞₂ n₁) = conePairing x n₀ + conePairing x n₁ := by
  rw [boxMidIdentityEq, IdealIndRenameBindData.matrixBound T.hValueEqZero_7 T.keep hx, add_comm]

theorem cardIdentity_31 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, KeepCondition n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    fibZMod p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = fibZMod p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [memMapInvFunEq (z' := fun v => z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v hvImpl => T.shift (hz v hvImpl).1 c]
  have h1 := cardIdentity_36 (z := fun v => z v ⊞₂ c • n₁) C s T.hValueEqZero_7
    (fun v hvImpl => IdealIndRenameBindData.box T.hValueEqZero_7 (hz v hvImpl).1 (T.keep.smul c)) c
  have h2 := cardIdentity_36 (z := z) C s T.hValueEqZero_2 (fun v hvImpl => (hz v hvImpl).2) c
  rw [h1, h2, ← T.shift (T.boxKeep hz s).1]

end KeepKeepData

theorem valueEqZero_115 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, conePairing (z v) n = 0 ∧ conePairing (z v) n' = 0) (s) : conePairing (fibZMod p C z s) n = 0 := by
  have h1 := sumBound_10 C s n (z := z)
  have h2 := sumBound_10 C s n' (z := z)
  rw [Finset.sum_eq_zero fun v hvImpl => (h v hvImpl).1] at h1
  rw [Finset.sum_eq_zero fun v hvImpl => (h v hvImpl).2] at h2
  have h3 := invFunCard C s hn fun v hvImpl => (by simp [RadialMetricAction.IdealIndRenameBindData, (h v hvImpl).1, (h v hvImpl).2] : RadialMetricAction.IdealIndRenameBindData n n' (z v))
  unfold RadialMetricAction.IdealIndRenameBindData at h3; linarith

theorem constMeasure : IsBoundedWeight p 0 := by
  exact IsBoundedWeight.const 0

theorem integrableGtGaussianReal {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have : (γ * γ') μ ≤ C := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

private theorem existsExistsNatSubsetRangeSupport {d d' : FpSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → FpDual p, (∀ α, IsNonzeroFinitelySupported p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : FpSpace p →ₗ[ZMod p] FpSpace p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ => Finsupp.filter_add,
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β => (Finsupp.filter_eq_self_iff _ _).2 fun n hn =>
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α => LinearMap.exists_extend (b.coord α)
  have hvImpl : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β => by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α => g α ∘ₗ π, fun α => ⟨fun h0 => ?_, ?_⟩, fun α β => by simp [hπ, hvImpl]⟩
  · simpa [hπ, hvImpl] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section WeightedProjectiveModel

variable (B : WeightedProjectiveModel p M) {d d' : FpSpace p} {a b a' b' : ℝ → ℝ≥0}

theorem valueEqZero_25 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.smulEq constMeasure 0 hd

private theorem constMeasureSmulEq (hd : d ≠ 0) : SmulBoxSpanDisjointUnionRightData {x | ∃ a, IsBoundedWeight p a ∧ B.F a d = x} := by
  refine ⟨⟨0, constMeasure, valueEqZero_25 B hd⟩, ?_, ?_⟩
  · rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, ha.smul c, B.smulEq ha c hd⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, B.addIdentity_13 ha hb hd⟩

theorem distIdentity_42 (ha : IsBoundedWeight p a) (ha' : IsBoundedWeight p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, IsBoundedWeight p g → IsBoundedWeight p g' → Integrable (fun μ => (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' => integrableGtGaussianReal B.icoEqZero hg hg'
  rw [RadialMetricAction.integrableOnEqIoi, ← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow, B.matrixEqIntegral ha ha hd, B.matrixEqIntegral ha' ha' hd, B.matrixEqIntegral ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

theorem distIdentity_33 (hd : LinearIndependent (ZMod p) ![d, d']) (ha : IsBoundedWeight p a) (hb : IsBoundedWeight p b)
    (ha' : IsBoundedWeight p a') (hb' : IsBoundedWeight p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, hDifferentiableAtEqDifferentiable_2⟩ := existsExistsNatSubsetRangeSupport hd
  obtain ⟨K, hK, hm, -⟩ := B.flatIdentity ![d, d'] φ hφ hDifferentiableAtEqDifferentiable_2
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → conePairing (x ⊞₂ y) z = conePairing x z + conePairing y z := @fun x y z hx hy hz => by
    rw [matrixIdentity, hK.add _ hx _ hy _ hz, matrixIdentity z x, matrixIdentity z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y := fun hx hy hz => hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have e3Impl := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at e3Impl
  simp only [RadialMetricAction.integrableOnEqIoi, ← RadialMetricAction.matrixEqPow]
  rw [e1, e2, e3Impl]
  linarith [B.matrixEqZero_7 ha hb hd, B.matrixEqZero_7 ha hb' hd, B.matrixEqZero_7 ha' hb hd, B.matrixEqZero_7 ha' hb' hd, matrixIdentity (B.F b d') (B.F a d),
    matrixIdentity (B.F b' d') (B.F a' d), matrixIdentity (B.F b d') (B.F a' d), matrixIdentity (B.F a' d) (B.F a d), matrixIdentity (B.F b' d') (B.F b d')]

end WeightedProjectiveModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
