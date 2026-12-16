module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumMemSubmodule
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

structure SupportMonomialTopRangeKyData (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : BinaryForms.TopIntSmulSubData M) : Prop where
  topInProof : L2Filtration.IsOpposite n n'
  range : c.R = R
  z : c.z = roundedTruncation R ((κ • n).shift θ)
  appInProof_2 : ∀ S, L2Filtration.PairingsCancelAt n n' S → L2Filtration.PairingsCancelAt c.z c.z' S
theorem existsCellIffInvNeZero {n n' : M.F} (h : L2Filtration.IsOpposite n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, SupportMonomialTopRangeKyData n n' κ θ R c := by
  obtain ⟨c, hR, hz, hk⟩ := cellIff h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem supportMonomialGe (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : L2Filtration.IsOpposite n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : SupportMonomialTopRangeKyData n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (supportMonomial_3 p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (cellIff h (powNeZero_3 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
theorem zIdentityIdentity (f : M.Sub Unit →o N.Sub Unit) (hvImpl ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : L2Filtration.mapRankPreserving f hvImpl ht (roundedTruncation R ((κ • n).shift θ)) =
      roundedTruncation R ((κ • L2Filtration.mapRankPreserving f hvImpl ht n).shift θ) := by
  rw [roundedTruncation, roundedTruncation, ← L2Filtration.lipschitzWithMkOneEq]
  ext a
  simp only [L2Filtration.stepIdentity_2, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, L2Filtration.natAbsEqStep, apply_ite f, ht,
    L2Filtration.botIdentity_2 f hvImpl]
namespace SupportMonomialTopRangeKyData
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : BinaryForms.TopIntSmulSubData M} (h : SupportMonomialTopRangeKyData n n' κ θ R c)
include h
theorem comapBound {x} (hx : L2Filtration.PairingsCancelOnSteps n n' x) : L2Filtration.PairingsCancelOnSteps c.z c.z' x := fun a => h.appInProof_2 _ (hx a)
theorem comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps n n' c.z ∧ L2Filtration.PairingsCancelOnSteps n n' c.z' :=
  h.topInProof.matrixNonposMatrixIdentity_2 c.topInProof (h.comapBound h.topInProof.constSmul) (h.comapBound h.topInProof.constSmulConst)
theorem topComapBound {u u'} (hu : L2Filtration.IsOpposite u u') (h₁ : L2Filtration.PairingsCancelOnSteps u u' n) (h₂ : L2Filtration.PairingsCancelOnSteps u u' n') :
    L2Filtration.PairingsCancelOnSteps u u' c.z ∧ L2Filtration.PairingsCancelOnSteps u u' c.z' :=
  (fun k => hu.matrixNonposMatrixIdentity_2 c.topInProof (h.comapBound k.1) (h.comapBound k.2)) (h.topInProof.matrixNonposMatrixIdentity_2 hu h₁ h₂)
theorem yIdentity_9 {y} (hy : L2Filtration.IsOpposite c.z y) (hk : L2Filtration.PairingsCancelOnSteps n n' y) : c.z' = y :=
  (c.topInProof.yIdentity_14 hy (h.comapBound hk)).symm
theorem stepIdentity_45 (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem filterLeDist (hM : M.mass = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.truncate ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.truncate ϱ) + 2 / κ := by
  have hm : ArithmeticProofFramework.totalRank (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).shift θ).truncate R) ≤ 1 := by
    have := L2Filtration.distLeMul (θ := 0) one_pos (((κ • n).shift θ).truncate R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← roundedTruncation, ← h.z] at this
  have hc : (κ • n).truncate R = κ • n.truncate ϱ := by rw [hR, L2Filtration.mulIdentity_66 hκ]
  have l := (L2Filtration.lipschitzWithGtLam (L := M.Sub Unit) R).dist_le_mul ((κ • n).shift θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).shift θ).truncate R) ((κ • n).truncate R) (κ • n)
  rw [NNReal.coe_one, one_mul, L2Filtration.distIdentity_14 hm, hc] at l
  rw [hc, RadialMetricAction.distIdentity] at t
  refine ⟨?_, ((c.topInProof.smul κ⁻¹).distIdentity_11 h.topInProof (h.topInProof.smulStep h.comapBoundZeroLeOneLe.2 κ⁻¹)
    fun a => (h.comapBound h.topInProof.constSmul a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, RadialMetricAction.distIdentity, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.truncate ϱ) n] at this
    linarith
end SupportMonomialTopRangeKyData

section hGInProof_12
variable (e : BinaryForms.TopIntSmulSubData M) {x : ℤ → M.F} {R : ℕ}
private theorem affineEqSpecMap (hx : ∀ m, IsIntegerStepWithin (x m) R) : ∃ y : M.F, IsIntegerStepWithin y R ∧
    L2Filtration.PairingsCancelOnSteps e.z e.z' y ∧ ∀ m t, y.step t ⊓ iteratedPreimage e m = (x m).step t ⊓ iteratedPreimage e m := by
  set s : ℝ → M.Sub Unit := fun a => (mulMemLinearMap e).sup fun m => iteratedPreimage e m ⊓ (x m).step a
  have hStepIdentity_7 : ∀ a, val (s a) = ∑ m ∈ mulMemLinearMap e, val (iteratedPreimage e m ⊓ (x m).step a) :=
    fun a => supEqSum _ fun _ => inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha => (Finset.sup_congr rfl fun m _ => by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (supEqTop e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha => (Finset.sup_eq_bot_iff _ _).2 fun m _ =>
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a => Finset.sup_congr rfl fun m _ => by
    rw [(hx m).1 a]
  refine ⟨L2Filtration.ofIsL2Filtration s (L2Filtration.antitoneAnti_2 (fun j : mulMemLinearMap e => x j)
    (fun a b hab => Finset.sup_mono_fun fun m _ => inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab => ?_) (fun a => ?_) (fun a => ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a => supInProof_2 (mulMemLinearMap e) fun m => inf_le_left, fun m t => ?_⟩
  · simp only [Finset.sum_coe_sort (mulMemLinearMap e) fun m => val ((x m).step a) - val ((x m).step b)]
    rw [hStepIdentity_7, hStepIdentity_7, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => RealValuedLattice.subLeAdd _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (mulMemLinearMap e) fun m => val ((x m).step a)]
    rw [hStepIdentity_7]
    exact Finset.sum_le_sum fun m _ => RealValuedLattice.strictMonotoneLe inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ mulMemLinearMap e) =>
      RealValuedLattice.subLeAdd (iteratedPreimage e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← hStepIdentity_7] at this
    simp only [inf_top_eq] at this
    rw [← supEqSum _ fun _ => le_rfl, supEqTop] at this
    simp only [Finset.sum_coe_sort (mulMemLinearMap e) fun m => totalRank (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [supEqBot (mulMemLinearMap e) (A := fun m => iteratedPreimage e m ⊓ (x m).step t) (fun m => inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [iteratedPreimageEqBot hm, inf_bot_eq]
theorem existsIntMono (cs : ℤ → BinaryForms.TopIntSmulSubData M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' (cs m).z') :
    ∃ c, SupportMonomialComapBoundStepStep e c cs := by
  obtain ⟨y, hy, grpOverEqSpan, pyImpl⟩ := affineEqSpecMap e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hRpowPosOfPosIdentity_3⟩ := affineEqSpecMap e fun m => (cs m).isIntegralIff.mono (hR m)
  have topInProof : L2Filtration.IsOpposite y y' := by
    refine L2Filtration.leOrGtConstIdentity (fun a b hab => ?_) ?_
    · refine sEqT (e.topInProof.unfoldMatrixNonpos (grpOverEqSpan a) (ky' b)).2 (L2Filtration.mapInProof_2 _ _)
        fun m _ => ?_
      rw [bot_inf_eq, inf_inf_distrib_right, pyImpl, hRpowPosOfPosIdentity_3, ← inf_inf_distrib_right,
        (cs m).topInProof.stepIdentity_11 hab, bot_inf_eq]
    · rw [← L2Filtration.topIdentity_3, ← L2Filtration.topIdentity_3, matrixIdentity_189 e.topInProof.mapInProof grpOverEqSpan,
        matrixIdentity_189 e.topInProof.mapInProof ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ => ?_).ge
      have toSubringInProof := (cs m).topInProof.matrixNonposMatrixIdentity_2 e.topInProof (hk m).1 (hk m).2
      rw [top_inf_eq, matrixIdentity_393 (pyImpl m), matrixIdentity_393 (hRpowPosOfPosIdentity_3 m)]
      exact iteratedPreimage_3 (cs m).topInProof toSubringInProof.1 toSubringInProof.2 m
  exact ⟨⟨y, y', R, topInProof, hy⟩, ⟨grpOverEqSpan, ky'⟩, fun m t => ⟨pyImpl m t, hRpowPosOfPosIdentity_3 m t⟩⟩
end hGInProof_12
def supportMonomial_11 (c : BinaryForms.TopIntSmulSubData M) (k : ℤ) : BinaryForms.TopIntSmulSubData M :=
  ⟨c.z.shift k, c.z'.shift (-k), c.R + k.natAbs, c.topInProof.natAbsInProof k, c.int.natAbsInProof k⟩
theorem supportMonomial_12 {c : BinaryForms.TopIntSmulSubData M} {n n' : M.F}
    (h : L2Filtration.PairingsCancelOnSteps n n' c.z ∧ L2Filtration.PairingsCancelOnSteps n n' c.z') (k : ℤ) :
    L2Filtration.PairingsCancelOnSteps n n' (supportMonomial_11 c k).z ∧ L2Filtration.PairingsCancelOnSteps n n' (supportMonomial_11 c k).z' :=
  ⟨fun a => h.1 (a - k), fun a => h.2 (a - -k)⟩
end ArithmeticProofFramework.ResidueGeometry
