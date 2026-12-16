module

public import P.GaussianGeometryEstimates.Ultralimits.EvalIff
import P.GaussianGeometryEstimates.Ultralimits.DistLeStep
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice AddMonoidAlgebraCondition

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}

theorem supIdentityIdentity_20 (x : S.X) (β : ℝ) {ϱ : ℝ} (hLamBound_3 : 0 < ϱ) : ∃ T, S.matrixInProof_24 T ∧
    (S.supIdentity x).step (β + 2 * ϱ) ≤ S.idealInclusion T ∧ S.idealInclusion T ≤ (S.supIdentity x).step (β - ϱ) ∧
    ∀ z, S.valuationLePow_3.Top (P₀ R) z → S.indepCondition x z = S.D x →
      -(idealEqLog z * √(val ((S.supIdentity x).step (β - ϱ)) - val ((S.supIdentity x).step (β + 2 * ϱ)))) ≤ S.matrixPowerSeries z T := by
  lift ϱ to ℝ≥0 using hLamBound_3.le
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity x
  obtain ⟨ρ, lab, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.idealInclusionLeCls (tendstoGtLam_6 ha) (sub_le_self β hLamBound_3.le)
  have low := rep.supIdentityLeIdealInclusion (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendstoGtLam_6 ha).add (tendstoGtLam_6 hk')) (by linarith)
  obtain ⟨inlInProof, hm, valuationPrimesMulVecLin⟩ := inlIdentity_29 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.lamBound_3.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' powMemO using fun i => aLtDeg (a i) (k i) (rep.1.fin i) (lab i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := matrixBound_70 hm.1 hLamBound_3 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (powMemO i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.idealInclusion fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.idealInclusion fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have isOpenMemTarget := (distLeStep_3 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (strictMonotoneLe high) (strictMonotoneLe low))) hLamBound_3.le)
  have evalBoundInProof := (subLeDist_19 inlInProof _ z).trans (mul_le_mul_of_nonneg_right isOpenMemTarget dist_nonneg)
  rw [mulIdentity_329] at evalBoundInProof
  refine le_of_mul_le_mul_left ?_ hLamBound_3
  rw [matrixPowerSeries]
  linarith [valuationPrimesMulVecLin z top e]

private theorem matrixInProof_24.valueNonpos_14 (h : S.matrixInProof_24 T) (top : S.valuationLePow_3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  have le : S.indepCondition (S.isAlgClosedIsLocalRing T) z ≤ S.D (S.isAlgClosedIsLocalRing T) := top _
  rw [matrixPowerSeries]
  linarith [h.inlConditionTransEqLe]

private theorem matrixInProof_24.subBound_43 (h : S.matrixInProof_24 T) (z : S.X) : S.matrixPowerSeries z T - idealEqLog z ≤ S.ringHomEqSupport T := by
  have one : dist (S.isAlgClosedIsLocalRing T) 0 ≤ 1 := by
    refine (supIdentity_8.idealEqLog _).ge.trans (h.supIdentityEqIdealInclusion ▸ (L2Filtration.rBound_2 oneIdentity_61 _).trans ?_)
    exact (sq_le_one_iff₀ (valueNonneg _)).1 ((L2Filtration.powIdentity_5 _).trans_le ((L2Filtration.leTopOrdNonnegLe _).trans_eq oneIdentity_61))
  have zero : S.indepCondition 0 z = 0 := by simpa only [MetricSpaceZeroMulActionCombClass.zero_smul', NNReal.coe_zero, zero_mul] using mulIdentity_329 0 0 z
  have evalBoundInProof := (subLeDist_19 (S.isAlgClosedIsLocalRing T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [matrixPowerSeries]
  linarith

private theorem filterLePow_2 {T : ℕ → S.subalgebraInProof_3} (tm : ∀ n, S.matrixInProof_24 (T n)) {s : S.SubGtCarrier}
    (lim : Tendsto (fun n => rankDistance (S.idealInclusion (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.ringHomEqSupport (T n)) :
    ∃ V, S.matrixInProof_24 V ∧ S.idealInclusion V = s ∧ ∀ δ, Tendsto (fun n => S.ringHomEqSupport (T n)) atTop (𝓝 δ) → S.ringHomEqSupport V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := tendstoBound_2 R.U R.hU (fun n i =>
      dist (S.ringHomEqSupport (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      rankDistance (T n i) (S.matrixAckMembership s i) ≤ rankDistance (S.idealInclusion (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have isOpenMemTarget := S.hyperfilterNeMul.tendstoGtStep_2 (T n) (S.matrixAckMembership s)
    rw [S.idealInclusionEqT] at isOpenMemTarget
    exact ((Metric.tendsto_nhds.1 (tm n).tendstoGtDeg _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (isOpenMemTarget.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have hMatrixEqBy_28 : S.matrixInProof_24 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.lamBound_3, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, hMatrixEqBy_28, ?_, fun δ hδ => tendsto_nhds_unique hMatrixEqBy_28.tendstoGtDeg ((hδ.comp top).congr_dist ?_)⟩
  · refine (aEqB_5 (tendsto_nhds_unique (S.hyperfilterNeMul.tendstoGtStep_2 _ (S.matrixAckMembership s)) ?_)).trans (S.idealInclusionEqT s)
    exact squeeze_zero' (.of_forall fun _ => valueNonneg_8 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

theorem finrankEqSpan (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supIdentity x).step c)) β) {z₀ : S.X}
    (h₀ : S.valuationLePow_3.Top (P₀ R) z₀) (e₀ : S.indepCondition x z₀ = S.D x) : ∃ T, S.idealInclusion T = (S.supIdentity x).step β ∧
    ∀ z, S.valuationLePow_3.Top (P₀ R) z → S.indepCondition x z = S.D x → S.valuationPrimes z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => supIdentityIdentity_20 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.supIdentity x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.supIdentity x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have isOpenMemTarget : ∀ n, rankDistance (S.idealInclusion (T n)) ((S.supIdentity x).step β) ≤ ε n := fun n =>
    sub_le_sub (strictMonotoneLe (sup_le (high n) ((S.supIdentity x).anti (by linarith [pos n]))))
      (strictMonotoneLe (le_inf (low n) ((S.supIdentity x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (L2Filtration.padicValRatNonneg _)).trans ((L2Filtration.leTopOrdNonnegLe _).trans_eq oneIdentity_61))
  obtain ⟨V, hMatrixEqBy_28, cls, deg⟩ := filterLePow_2 tm (squeeze_zero (fun _ => valueNonneg_8 _ _) isOpenMemTarget hε)
    (C := 2 * idealEqLog z₀) fun n => by
      linarith [(tm n).subBound_43 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ idealEqLog z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨hMatrixEqBy_28, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.matrixPowerSeries z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (idealEqLog z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).valueNonpos_14 top
  have limUnderAtTop : Tendsto (fun n => S.indepCondition (S.isAlgClosedIsLocalRing (T n)) z) atTop (𝓝 (S.indepCondition (S.isAlgClosedIsLocalRing V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (idealEqLog z)))
    have close : dist (S.isAlgClosedIsLocalRing (T n)) (S.isAlgClosedIsLocalRing V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).distLeIdealInclusion hMatrixEqBy_28).trans (cls ▸ isOpenMemTarget n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ idealEqLog z)
    exact abs_sub_le_iff.2 ⟨(subLeDist_19 _ _ z).trans this, (subLeDist_19 _ _ z).trans (dist_comm (S.isAlgClosedIsLocalRing V) _ ▸ this)⟩
  rw [matrixPowerSeries, deg _ (by simpa only [matrixPowerSeries, add_sub_cancel_right] using psi.sub limUnderAtTop), zero_sub, neg_add_cancel]

end IndepCondition
end ArithmeticProofFramework.Ultralimits
