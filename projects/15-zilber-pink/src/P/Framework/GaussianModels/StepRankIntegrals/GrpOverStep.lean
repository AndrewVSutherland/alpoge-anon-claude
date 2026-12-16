module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.CmpPure
public import P.Framework.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop
public import P.Framework.SubmoduleSystems.CAT0Geometry.DistEqShift

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 L2Filtration
namespace ClosedSubmoduleSystem
namespace ClosedMatrixIdentityGrpOverCmpData
variable {T : ClosedSubmoduleSystem}

theorem integralIdentityIdentity_34 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toLatticeSystem.logIndex (A ⊔ B) + T.toLatticeSystem.logIndex (A ⊓ B) = T.toLatticeSystem.logIndex A + T.toLatticeSystem.logIndex B :=
  T.toLatticeSystem.addIdentity_78 ⟨A, hA⟩ ⟨B, hB⟩

theorem integralIdentityLeDist (F G : T.toLatticeSystem.X) : |T.toLatticeSystem.logIndex F.pt.1 - T.toLatticeSystem.logIndex G.pt.1| ≤ dist F G := by
  have h := (RealValuedLattice.subBound F.pt G.pt).trans (L2Point.rankBound F G)
  rwa [rankEqOne_2, Real.sqrt_one, one_mul] at h

theorem distCardUnit {S : T.Sub Unit} (hS : T.IsPure S) (F G : T.toLatticeSystem.X) :
    |T.limUnderAtTop_2 S F.pt.1 - T.limUnderAtTop_2 S G.pt.1| ≤ dist F G := by
  have h₁ := T.subLeCard_3 hS F.pt.2 G.pt.2
  have h₂ := T.subLeCard_3 hS G.pt.2 F.pt.2
  have d₁ := T.relLeDist_2 F G
  have d₂ := T.relLeDist_2 G F
  rw [dist_comm] at d₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem integralIdentityIdentity_10 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.limUnderAtTop_2 T.o n = T.toLatticeSystem.logIndex n := by
  simpa [nIdentity] using T.cardIdentity_6 (ι := Unit) hn

theorem boundedDegree_80 {φ : ℝ} (hφ : 0 ≤ φ) : T.BoundedDegreeImpl T.o φ := by
  refine ⟨T.scale_le φ hφ _ lubMem, ?_⟩
  have h := T.scale_le φ hφ _ (T.scale_mem_C (-φ) _ lubMem)
  have e := aIdentity_33 (T := T) lubMem (-φ)
  rw [neg_neg] at e
  rwa [e] at h

theorem pureSubNonnegEq {S : T.Sub Unit} (hS : T.IsPure S) {φ M : ℝ} (h : φ ≤ M) :
    T.scale (-M) S ⊓ T.scale (-φ) T.o = T.scale (-φ) S := by
  have e := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [nIdentity] at e
  have e' := congrArg (T.scale (-M)) e
  rwa [infMemHSEq _ hS.1 (T.scale_mem_C _ _ lubMem), ← singleEqMul _ _ lubMem, ← singleEqMul _ _ hS.1,
    show -M + (M - φ) = -φ by ring] at e'

private theorem integralIdentityIdentity_28 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.IsPure S) (hG : G ∈ T.L Unit)
    (hn : n ∈ T.L Unit) (hb : T.BoundedDegreeImpl n φ) (hM : φ ≤ M) (low : T.scale (-φ) S ≤ G)
    (high : G ≤ T.scale (-M) S ⊔ T.scale φ T.o) :
    T.toLatticeSystem.logIndex (n ⊓ G) = T.limUnderAtTop_2 S n + (T.toLatticeSystem.logIndex (T.scale (-φ) S ⊔ G ⊓ T.scale φ T.o) - φ * T.localRank S) := by
  obtain ⟨hL, hidx⟩ := T.comapDistinctEqIntegralIdentity_2 hS hn φ
  have hb' := T.comapDistinctIdentity hS hn hb.2
  rw [nIdentity] at hL hidx hb'
  have hD : n ⊓ T.scale (-M) S ≤ T.scale (-φ) S :=
    (inf_le_inf_right _ hb.2).trans (by rw [inf_comm, pureSubNonnegEq hS hM])
  have key : (n ⊔ T.scale (-φ) S) ⊓ G = T.scale (-φ) S ⊔ G ⊓ T.scale φ T.o := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_right low)
      (le_inf (inf_le_right.trans (hb.1.trans le_sup_left)) inf_le_left))
    rw [sup_comm, sup_inf_assoc_of_le n low]
    refine sup_le le_sup_left ?_
    have h₁ : n ⊓ G ≤ T.scale (-φ) S ⊔ T.scale φ T.o :=
      (inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hb.1]; exact sup_le_sup_right hD _)
    calc n ⊓ G ≤ (T.scale (-φ) S ⊔ T.scale φ T.o) ⊓ G := le_inf h₁ inf_le_right
      _ = T.scale (-φ) S ⊔ G ⊓ T.scale φ T.o := by rw [sup_inf_assoc_of_le _ low, inf_comm]
  have m₁ := integralIdentityIdentity_34 hn hG
  have m₂ := integralIdentityIdentity_34 hL hG
  rw [key, sup_assoc, sup_eq_right.2 low] at m₂
  rw [hb', hidx]
  linarith

variable {𝔏 : Type} [CompleteRankLattice 𝔏] {P : T.ClosedMatrixIdentityGrpOverCmpData 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem RangeStepCondition_3.integralIdentityEqGrpOver (h : P.RangeStepCondition_3 s G) (hs : AntiAntitoneLowAntiData s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.BoundedDegreeImpl n φ) (e : s (-φ) = s φ) :
    T.toLatticeSystem.logIndex (n ⊓ G) - T.toLatticeSystem.logIndex (T.o ⊓ G) = T.limUnderAtTop_2 (P.grpOver (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.filterLePow
  have hS := P.pure (s φ)
  have up : G ≤ T.scale (-(φ + R)) (P.grpOver (s φ)) ⊔ T.scale φ T.o := h.xLeY fun β => by
    by_cases hβ : β < -φ
    · refine le_sup_of_le_right (((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) lubMem).2 (P.subIdentityMonoLe _)).trans ?_)
      exact subAddCancelSubNonnegLe (by linarith) lubMem
    have le : P.grpOver (s β) ≤ P.grpOver (s φ) := P.grpOver.monotone (e ▸ hs.anti (not_lt.1 hβ))
    by_cases hβ' : β ≤ φ + R
    · exact le_sup_of_le_left (((monotoneInProof _ (P.mvPolynomialNeIsHomogeneous _) hS.1).2 le).trans (subAddCancelSubNonnegLe (by linarith) hS.1))
    · rw [hi β (by linarith), P.subEqBot, subEqBot_4]
      exact bot_le
  have e₁ := integralIdentityIdentity_28 hS (h.appMembership hs) hn hb (by linarith) (h.le φ) up
  have e₂ := integralIdentityIdentity_28 hS (h.appMembership hs) nIdentityMem (boundedDegree_80 hφ) (by linarith) (h.le φ) up
  rw [T.valueEqZero_163 hS] at e₂
  linarith

variable (P) in
def grpOverStep (y : L2Filtration 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.limUnderAtTop_2 (P.grpOver (y.step β)) n - if β < 0 then T.toLatticeSystem.logIndex n else 0

theorem valueEqZero_557 {y : L2Filtration 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.grpOverStep y n β = 0 := by
  rcases h with ⟨hβ, e⟩ | ⟨hβ, e⟩
  · rw [grpOverStep, e, P.subIdentity_2, integralIdentityIdentity_10 hn, ite_eq_left hβ, sub_self]
  · rw [grpOverStep, e, P.subEqBot, T.subEqZero_2 hn, ite_eq_right (not_lt.2 hβ), sub_self]

variable {y : L2Filtration 𝔏} {F : T.toLatticeSystem.X} {ξ : ℝ≥0} {φ : ℝ}

variable {γ : ℝ≥0 → T.toLatticeSystem.X} {c : ℝ}

private theorem measurableGtStep_6 (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := by
  have e : (fun β => g (y.step β)) = fun β => ∑ v ∈ hy.toFinset, (y.step ⁻¹' {v}).indicator (fun _ => g v) β := by
    funext β
    rw [Finset.sum_eq_single (y.step β) (fun v _ hvImpl => indicator_of_notMem (fun h => hvImpl h.symm) _)
      (fun h => absurd (hy.mem_toFinset.2 (mem_range_self β)) h),
      indicator_of_mem (show β ∈ y.step ⁻¹' {y.step β} from rfl)]
  rw [e]
  refine Finset.measurable_sum _ fun v _ => measurable_const.indicator (Set.OrdConnected.measurableSet ⟨?_⟩)
  intro a (ha : y.step a = v) b (hb : y.step b = v) c hc
  exact le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))

theorem integrableInProof_10 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.grpOverStep y n) := by
  obtain ⟨R, hR, lo, hi⟩ := (stepInProof_2 hy).filterLePow
  have measurableGtENNReal : Measurable (P.grpOverStep y n) := (measurableGtStep_6 hy fun v => T.limUnderAtTop_2 (P.grpOver v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have valuationLePow : ∀ β, ‖P.grpOverStep y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.limUnderAtTop_2 (P.grpOver v) n| + |T.toLatticeSystem.logIndex n| := fun β => by
    have h₁ := Finset.single_le_sum (f := fun v => |T.limUnderAtTop_2 (P.grpOver v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))
    have h₂ : |(if β < 0 then T.toLatticeSystem.logIndex n else 0)| ≤ |T.toLatticeSystem.logIndex n| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne measurableGtENNReal.aestronglyMeasurable
    (Eventually.of_forall valuationLePow)).integrable_of_forall_notMem_eq_zero fun β hβ => ?_
  rcases not_and_or.1 hβ with h | h
  · exact valueEqZero_557 hn (.inl ⟨by linarith, lo β (by linarith)⟩)
  · exact valueEqZero_557 hn (.inr ⟨by linarith, hi β (by linarith)⟩)

private def ddImpl (F H : T.toLatticeSystem.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ ShiftLattice.shift β F.pt) - val ((L2Point.o : T.toLatticeSystem.X).pt ⊓ ShiftLattice.shift β F.pt) -
    if 0 < β then val H.pt - val (L2Point.o : T.toLatticeSystem.X).pt else 0

private theorem measurableInProof_39 (F H : T.toLatticeSystem.X) : Measurable (ddImpl F H) := by
  have m : ∀ A : T.toLatticeSystem.X, Measurable fun β => val (A.pt ⊓ ShiftLattice.shift β F.pt) := fun A =>
    (show Monotone fun β => val (A.pt ⊓ ShiftLattice.shift β F.pt) from
      fun a b h => RealValuedLattice.strictMonotoneLe (inf_le_inf_left _ (F.monotoneGtShift h))).measurable
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem distBound_267 (F H : T.toLatticeSystem.X) (β : ℝ) : |ddImpl F H β| ≤ 2 * dist H L2Point.o := by
  have d := L2Point.rankBound H L2Point.o
  rw [rankEqOne_2, Real.sqrt_one, one_mul] at d
  have a₁ := abs_le.1 (((RealValuedLattice.subBound _ _).trans (RealValuedLattice.relIdentityAddLeAddLe _ _ _)).trans d :
    |val (H.pt ⊓ ShiftLattice.shift β F.pt) - val ((L2Point.o : T.toLatticeSystem.X).pt ⊓ ShiftLattice.shift β F.pt)| ≤ _)
  have a₂ := abs_le.1 ((RealValuedLattice.subBound H.pt (L2Point.o : T.toLatticeSystem.X).pt).trans d)
  rw [ddImpl]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem distEqIntegral_6 (h₀ : γ 0 = L2Point.o) (H : T.toLatticeSystem.X) {t : ℝ≥0} (ht : 0 < t) :
    IsCompleteCAT0.distInProof_2 γ H t = ∫ a, ddImpl (γ t) H (-t * a) := by
  have e : (dist (γ t) L2Point.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, ddImpl (γ t) H β :=
    L2Point.distEqShift (γ t) H L2Point.o
  have ht' : (0 : ℝ) < t := ht
  rw [Measure.integral_comp_mul_left (ddImpl (γ t) H), ← e, IsCompleteCAT0.distInProof_2, h₀, dist_comm L2Point.o, dist_comm H,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
  field_simp

private theorem shiftEqIntegralIdentity_3 (A F : T.toLatticeSystem.X) (r : ℝ) :
    val (A.pt ⊓ ShiftLattice.shift r F.pt) = T.toLatticeSystem.logIndex (A.pt.1 ⊓ T.scale (-r) F.pt.1) := by
  rw [← shiftIdentity_7]
  rfl

private theorem mulIdentity_1258 (hy : (range y.step).Finite) (h : P.RangeStepCondition_3 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.toLatticeSystem.X} (hφ : 0 ≤ φ) (hb : T.BoundedDegreeImpl H.pt.1 φ) {a : ℝ}
    (e₁ : y.step (a - φ / ξ) = y.step a) (e₂ : y.step (a + φ / ξ) = y.step a) :
    ddImpl F H (-ξ * a) = P.grpOverStep y H.pt.1 a := by
  have hs : AntiAntitoneLowAntiData (ξ • y).step := stepInProof_2 (rangeStep_3 hy ξ)
  have hAevalIffEval : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [stepBoundInProof hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.finrankEqSubmodule hs (-(ξ * a))).integralIdentityEqGrpOver (hs.intermediateFieldGt _) H.pt.2 hφ hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e₁, e₂])
  rw [st, e₂, neg_neg] at key
  have hvImpl : val (L2Point.o : T.toLatticeSystem.X).pt = 0 := ShiftLattice.val_base
  rw [ddImpl, grpOverStep, shiftEqIntegralIdentity_3, shiftEqIntegralIdentity_3, shiftNegNegEq, hvImpl, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun h => by nlinarith, fun h => by nlinarith⟩ rfl rfl

private theorem integralIdentity_23 (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeStepCondition_3 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = L2Point.o) (H : T.toLatticeSystem.X) (hφ : 0 ≤ φ) (hb : T.BoundedDegreeImpl H.pt.1 φ) :
    limUnderAtTop γ H = ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (stepInProof_2 hy).filterLePow
  refine IsCompleteCAT0.bIdentity_6 (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => ddImpl (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H L2Point.o)
    (.of_forall fun t => ((measurableInProof_39 (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (distEqIntegral_6 h₀ H ht).symm
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hφ (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs]
      exact distBound_267 _ _ _
    rw [indicator_of_notMem ha]
    rcases not_and_or.1 ha with ha | ha
    · rw [mulIdentity_1258 hy (h t) (by positivity) hφ hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), valueEqZero_557 H.pt.2 (.inl ⟨by linarith, lo a (by linarith)⟩),
        norm_zero]
    · rw [mulIdentity_1258 hy (h t) (by positivity) hφ hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), valueEqZero_557 H.pt.2 (.inr ⟨by linarith, hi a (by linarith)⟩),
        norm_zero]
  · filter_upwards [stepIdentity_51 hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l₁ : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l₂ : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with t h₁ h₂ ht
    exact (mulIdentity_1258 hy (h t) ht hφ hb h₁ h₂).symm

private theorem continuousGtIntegral (hy : (range y.step).Finite) :
    Continuous fun H : T.toLatticeSystem.X => ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (stepInProof_2 hy).filterLePow
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (integrableInProof_10 hy H.pt.2) (integrableInProof_10 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.grpOverStep y H.pt.1 β - P.grpOverStep y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · rw [indicator_of_mem hβ, Real.norm_eq_abs, grpOverStep, grpOverStep]
      have a₁ := abs_le.1 (distCardUnit (P.pure (y.step β)) H H')
      have a₂ := abs_le.1 (integralIdentityLeDist H H')
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [valueEqZero_557 H.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩),
        valueEqZero_557 H'.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩), sub_zero, norm_zero]
    · rw [valueEqZero_557 H.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩),
        valueEqZero_557 H'.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩), sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

theorem integralIdentity_14 (hy : (range y.step).Finite) (h : ∀ ξ, P.RangeStepCondition_3 (ξ • y).step (γ ξ).pt.1)
    (mvPolynomialEqLam : DistLimUnderCondition γ c) (h₀ : γ 0 = L2Point.o) (H : T.toLatticeSystem.X) : limUnderAtTop γ H = ∫ β, P.grpOverStep y H.pt.1 β := by
  obtain ⟨tr, htrImpl, lim, -⟩ := T.tendstoIdentity_3 H
  have logHeightBound : ∀ k : ℕ, T.BoundedDegreeImpl (tr k).pt.1 k := fun k => by
    rw [htrImpl k]
    exact ⟨le_sup_right, sup_le inf_le_right (subAddCancelSubNonnegLe (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) lubMem)⟩
  exact tendsto_nhds_unique (((mvPolynomialEqLam.continuousGt_3.tendsto H).comp lim).congr fun k =>
    integralIdentity_23 hy h h₀ (tr k) (Nat.cast_nonneg k) (logHeightBound k)) (((continuousGtIntegral hy).tendsto H).comp lim)

end ClosedMatrixIdentityGrpOverCmpData
end ClosedSubmoduleSystem
end ArithmeticProofFramework
