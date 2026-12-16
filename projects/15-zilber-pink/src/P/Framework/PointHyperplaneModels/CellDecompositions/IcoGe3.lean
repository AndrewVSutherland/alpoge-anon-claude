module

public import P.Framework.PointHyperplaneModels.CellDecompositions.SupportMonomialDistinct

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}
theorem SupportMonomialTopRangeKyData.clsIdentity_2 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : BinaryForms.TopIntSmulSubData M}
    (he : SupportMonomialTopRangeKyData V V' κ θ R e) (hκ : κ ≠ 0) (d : FiniteMassSubmoduleSystem.LaxHom M N)
    (hd : L2Filtration.IsOpposite (d.mapFiltration V) (d.mapFiltration V')) : ∃ e' : BinaryForms.TopIntSmulSubData N, SupportMonomialTopRangeKyData (d.mapFiltration V) (d.mapFiltration V') κ θ R e' ∧
      e'.z = d.mapFiltration e.z ∧ e'.z' = d.mapFiltration e.z' := by
  obtain ⟨e', heImpl⟩ := existsCellIffInvNeZero hd hκ θ R
  have hz : e'.z = d.mapFiltration e.z := by rw [heImpl.z, he.z]; exact (zIdentityIdentity _ _ _ R κ θ V).symm
  have mulLeCast := matrixIdentity_36 d hd he.comapBoundZeroLeOneLe.2
  have hip : conePairing (d.mapFiltration e.z) (d.mapFiltration e.z') = conePairing e.z e.z' :=
    L2Filtration.matrixIdentity_311 _ _ _ (by rw [matrixIdentity]; exact (mulLeCast.2.1.trans (matrixIdentity _ _)).le)
      (he.stepIdentity_45 hκ)
  have topInProof : L2Filtration.IsOpposite e'.z (d.mapFiltration e.z') := by
    rw [hz]; exact (d.continuousContinuousEq hip).symm.trans ((congrArg d.mapFiltration e.topInProof).trans d.valueEqZero_66)
  exact ⟨e', heImpl, hz, heImpl.yIdentity_9 topInProof mulLeCast.1⟩
theorem iteratedPreimageIdentity_3 {e : BinaryForms.TopIntSmulSubData M} {e' : BinaryForms.TopIntSmulSubData N} (d : FiniteMassSubmoduleSystem.LaxHom M N) (hR : e'.R = e.R)
    (hz : e'.z = d.mapFiltration e.z) (hz' : e'.z' = d.mapFiltration e.z') {S : M.Sub Unit}
    (hS : L2Filtration.PairingsCancelAt e.z e.z' S)
    (hS' : L2Filtration.PairingsCancelAt e'.z e'.z' (d.app Unit S)) {m : ℤ} (hm : m ∈ mulMemLinearMap e') :
    d.app Unit S ⊓ iteratedPreimage e' m = d.app Unit (S ⊓ iteratedPreimage e m) := by
  have g := (d.app Unit).mono
  have le : ∀ m, d.app Unit (S ⊓ iteratedPreimage e m) ≤ d.app Unit S ⊓ iteratedPreimage e' m := fun m => by
    unfold iteratedPreimage; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : mulMemLinearMap e' = mulMemLinearMap e := by rw [mulMemLinearMap, mulMemLinearMap, hR]
  have sum : ∑ m ∈ mulMemLinearMap e, val (d.app Unit (S ⊓ iteratedPreimage e m)) =
      ∑ m ∈ mulMemLinearMap e, val (d.app Unit S ⊓ iteratedPreimage e' m) := by
    rw [← hr, ← iteratedPreimageIdentity hS', hr, show val (d.app Unit S) = val S from d.rank_app Unit S,
      iteratedPreimageIdentity hS]
    exact Finset.sum_congr rfl fun m _ => d.rank_app Unit _
  exact (RealValuedLattice.aEqB_3 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => RealValuedLattice.strictMonotoneLe (le m)).1 sum m (hr ▸ hm)).ge).symm
theorem matrixIdentity_609 {ι : Type} [Fintype ι] {e : BinaryForms.TopIntSmulSubData M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, L2Filtration.PairingsCancelOnSteps e.z e.z' (x i)) (hy : ∀ i, L2Filtration.PairingsCancelOnSteps e.z e.z' (y i))
    (hz : L2Filtration.PairingsCancelOnSteps e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ mulMemLinearMap e, ∀ t, (x i).step t ⊓ iteratedPreimage e m = (y (σ m i)).step t ⊓ iteratedPreimage e m) :
    ∑ i, conePairing (x i) z = ∑ i, conePairing (y i) z := by
  have step : ∀ a, ∑ i, conePairing (L2Filtration.ofLatticeElement ((x i).step a)) z = ∑ i, conePairing (L2Filtration.ofLatticeElement ((y i).step a)) z :=
    fun a => by
    simp only [matrixIdentity_189 (hx _ a) hz, matrixIdentity_189 (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm => ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i => conePairing (L2Filtration.ofLatticeElement ((y i).step a ⊓ iteratedPreimage e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [L2Filtration.integrableEqStep (x _), L2Filtration.integrableEqStep (y _)]
  rw [← integral_finsetSum _ fun i _ => L2Filtration.integrableGtStep_2 _ _,
    ← integral_finsetSum _ fun i _ => L2Filtration.integrableGtStep_2 _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem atTopIdentity_2 {J : ℕ} (hJImpl : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast hJImpl
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i => ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i => ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e => Fin.ext ?_, fun i => ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : Frobenius K} {α α' β β' : M.F}
theorem icoGe_3 (hM : M.mass = 1) (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β)
    (ξ : submonoidEnd Λ M) (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K)
    (d : FiniteMassSubmoduleSystem.LaxHom M N) (hd : L2Filtration.IsOpposite (d.mapFiltration (α ⊞₂ β)) (d.mapFiltration (α' ⊞₂ β'))) (z : N.F)
    (hz : L2Filtration.PairingsCancelOnSteps (d.mapFiltration (α ⊞₂ β)) (d.mapFiltration (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ realInProof_75 : ℕ, ∀ ϱ ≥ realInProof_75, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p hβ j θ ϱ))) z - ε ≤
        conePairing (d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p H.hValueEqZero_2 j θ ϱ))) z := by
  have n0 := valueNonneg z
  obtain ⟨realInProof_75, J, hJImpl, isOpenMemTarget⟩ := supportMonomialDistinct (p := p) hM H hβ ξ hξ s (ε := ε / (radius z + 1))
    (div_pos hε (by linarith))
  refine ⟨realInProof_75, fun ϱ hLamBound_3 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, normLeBoundedContinuousFunction, hsum⟩ := isOpenMemTarget ϱ hLamBound_3 j
  obtain ⟨e', heImpl, hz₁, hz₂⟩ := he.clsIdentity_2 hκ d hd
  have ke : ∀ {X}, L2Filtration.PairingsCancelOnSteps e.z e.z' X → L2Filtration.PairingsCancelOnSteps e'.z e'.z' (d.mapFiltration X) := fun hX => by
    rw [hz₁, hz₂]; exact (matrixIdentity_36 d (hz₁ ▸ hz₂ ▸ e'.topInProof) hX).1
  have hInlIdentity_6 : ∀ t, L2Filtration.PairingsCancelOnSteps e.z e.z' (ξ.ringHomBound t) := fun t => he.comapBound (hξ t)
  have hMulLeMulIdentity := fun τ => H.supportMonomial_6 (p := p) he j τ ϱ
  have neBotIffMemIff := fun {c : BinaryForms.TopIntSmulSubData M} (hc : L2Filtration.PairingsCancelOnSteps e.z e.z' c.z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' c.z') =>
    ξ.submonoidEndHz j s c e.topInProof hInlIdentity_6 hc.1 hc.2
  choose σ hσ hfr using atTopIdentity_2 hJImpl
  have perm := matrixIdentity_609 (x := fun i => d.mapFiltration (ξ.subInProof_12 j s (c i)))
    (y := fun k : Fin J => d.mapFiltration (ξ.subInProof_12 j s (supportMonomial_3 p H.hValueEqZero_2 j ((k : ℕ) / J) ϱ)))
    (fun i => ke (neBotIffMemIff (normLeBoundedContinuousFunction i).comapBound)) (fun k => ke (neBotIffMemIff (hMulLeMulIdentity _))) (heImpl.comapBound hz) hσ fun i m hm t => by
      have gp := fun {c : BinaryForms.TopIntSmulSubData M} hc => iteratedPreimageIdentity_3 d (heImpl.range.trans he.range.symm) hz₁ hz₂
        (neBotIffMemIff (c := c) hc t) (ke (neBotIffMemIff hc) t) hm
      rw [FiniteMassSubmoduleSystem.LaxHom.stepEqApp, FiniteMassSubmoduleSystem.LaxHom.stepEqApp, gp (normLeBoundedContinuousFunction i).comapBound, gp (hMulLeMulIdentity _),
        stepIdentity_43 j s ξ hInlIdentity_6 (normLeBoundedContinuousFunction i).comapBound (hMulLeMulIdentity _)
          (fun t => by simpa only [hfr m i] using (normLeBoundedContinuousFunction i).eq m t) t]
  have bound : ∀ x y, conePairing (d.mapFiltration x) z ≤ conePairing (d.mapFiltration y) z + radius z * dist y x := fun x y => by
    have := d.lipschitzWithInProof_2.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [matrixIdentity, matrixIdentity (d.mapFiltration y)]
    nlinarith [matrixLeDist z (d.mapFiltration x) (d.mapFiltration y), dist_comm x y]
  have q : radius z * (J * (ε / (radius z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hJImpl⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ =>
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast hJImpl)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) =>
    bound (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) (ξ.subInProof_12 j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
end ArithmeticProofFramework.ResidueGeometry
