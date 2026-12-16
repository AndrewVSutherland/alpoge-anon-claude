module
public import P.GaussianGeometryEstimates.Ultralimits.InfFin
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2
import P.GaussianGeometryEstimates.Ultralimits.FinInf

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
theorem depthBound_5 {ι : Type} [Fintype ι] (𝔭 : ι → valuationSubringInProof) (p : ∀ a, (S.surjectiveIffValuation (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).SubringLamCondition R) (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.surjectiveIffValuation _).limUnderAtTop x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.surjectiveIffValuation _).limUnderAtTop z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a) := by
  have key := depthLeAdd h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

theorem distLeE (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (valuationSubringInProof.fin fun i => ∏ P ∈ Ps i, P).SubringLamCondition R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.surjectiveIffValuation (.fin P)).ν x) ((S.surjectiveIffValuation (.fin P)).ν y) ≤ e) :
    dist ((S.surjectiveIffValuation (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.surjectiveIffValuation (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, hAsIdealIff, hle⟩ := S.filterLeDist_3 h (fun i => squarefreeMembership (hP i)) x y
  refine hle.trans (he P ?_)
  filter_upwards [hAsIdealIff] with i hi
  rwa [Nat.primeFactors_prod (hP i)] at hi

private theorem tendstoBound_30 {v : ℕ → ℕ} (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) {x z x' z' : S.X} {y w y' w' : ℕ → S.A.M.F}
    (hy : S.InlCondition y x.1) (hw : S.InlCondition w z.1) (hy' : S.InlCondition y' x'.1) (hw' : S.InlCondition w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin v).depth R * (dist x x' * idealEqLog z + idealEqLog x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mvPolynomialInProof_4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.mvPolynomialInProof_4 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  have differentiableOnEqExp : Tendsto (fun i => Real.log (v i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin v).depth R)) :=
    hvImpl.filterGtLog.1
  refine ⟨_, differentiableOnEqExp.mul (((InlCondition.tendstoGtDist_5 hy hy').mul (InlCondition.tendstoGtLam_23 hw)).add
    ((InlCondition.tendstoGtLam_23 hy').mul (InlCondition.tendstoGtDist_5 hw hw'))), ?_⟩
  filter_upwards [S.lamBound_22] with i hi
  have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hi.1]
  have hJImpl : R.J i ≠ 0 := by linarith [hi.2]
  have h := S.A.mvPolynomialLeLog_2 (v i) (y i) (y' i) (w i) (w' i)
  rw [Int.cast_natCast, Nat.abs_cast] at h
  rw [← sub_div, div_le_iff₀ (mul_pos (pow_pos (by linarith [hi.1]) 2) (by linarith [hi.2]))]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem tendstoGtMvPolynomial_2 {v : ℕ → ℕ} (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) {x z : S.X} {y y'} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1) :
    Tendsto (fun i => S.A.mvPolynomialInProof_4 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.tendstoGtMvPolynomial v x z)) := by
  have hr := S.inlConditionRep x
  have hr' := S.inlConditionRep z
  have h0 : S.InlCondition (fun _ => 0) (0 : S.X).1 := S.repEqZero_2
  obtain ⟨f₁, t₁, b₁⟩ := tendstoBound_30 S hvImpl hr hr' h0 h0
  obtain ⟨f₂, t₂, b₂⟩ := tendstoBound_30 S hvImpl h0 h0 hr hr'
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₁ i ≤ C :=
    ⟨_, (t₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₂ i ≤ C :=
    ⟨_, (t₂.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  have hlim : Tendsto (fun i => S.A.mvPolynomialInProof_4 (v i) (S.rep x i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.tendstoGtMvPolynomial v x z)) := by
    refine UltrafilterFilterAtTopUniformOnData.tendstoFilter_2 (C := max C₁ C₂) ?_
    filter_upwards [b₁, b₂, hC₁, hC₂] with i h1 h2 h3 h4
    simp only [ArithmeticGaussianGeometry.mvPolynomialEqZero_22, zero_div, sub_zero, zero_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
  obtain ⟨f₃, t₃, b₃⟩ := tendstoBound_30 S hvImpl h h' hr hr'
  obtain ⟨f₄, t₄, b₄⟩ := tendstoBound_30 S hvImpl hr hr' h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at t₃ t₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hlim.sub t₄)
    (by simpa only [add_zero] using hlim.add t₃) ?_ ?_
  · filter_upwards [b₄] with i hi
    linarith
  · filter_upwards [b₃] with i hi
    linarith

theorem subLeValuationSubring (v) (y z y' z' : S.X) (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) : S.tendstoGtMvPolynomial v y z - S.tendstoGtMvPolynomial v y' z' ≤
    (valuationSubringInProof.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z') := by
  obtain ⟨f, hf, hb⟩ := tendstoBound_30 S hvImpl (S.inlConditionRep y) (S.inlConditionRep z) (S.inlConditionRep y') (S.inlConditionRep z')
  exact le_of_tendsto_of_tendsto ((S.tendstoGtMvPolynomial_2 hvImpl (S.inlConditionRep y) (S.inlConditionRep z)).sub
    (S.tendstoGtMvPolynomial_2 hvImpl (S.inlConditionRep y') (S.inlConditionRep z'))) hf hb

theorem valuationSubringIdentity_4 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (valuationSubringInProof.fin u).SubringLamCondition R)
    (hd : (valuationSubringInProof.fin v').depth R = 0) (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.tendstoGtMvPolynomial v y z = (valuationSubringInProof.fin u).depth R * (S.surjectiveIffValuation _).limUnderAtTop y ((S.surjectiveIffValuation (.fin u)).ν ((r : ℝ≥0) • z)) := by
  have hryImpl := S.inlConditionRep y
  have hu2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := hu.1
  obtain ⟨w, hw, -, valuationAlgebraMap_5, -⟩ := InlCondition.smul (S.inlConditionRep z) (r : ℝ≥0)
  have hL := S.finInProof_3 hu
  obtain ⟨hbdImpl, hν⟩ := hL.inlCondition_2 ((r : ℝ≥0) • z) w hw
  have hDistLeIdeal := hL.hTendstoGt y (S.rep y) _ hryImpl hbdImpl
  rw [← hν] at hDistLeIdeal
  have hSphereMembership := S.tendstoGtLam_14 hu (f := fun i => S.A.mvPolynomialInProof_4 (u i) (S.rep y i) (w i)) (hDistLeIdeal.congr' (by
    filter_upwards [hu2] with i hi
    have hNeInProof : ((u i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 by omega)
    rw [ArithmeticGaussianGeometry.mvPolynomialEqSum_2 hNeInProof _ _ (valueEqZero_7 (u i)) fun ℓ hℓ =>
      primeFactorsIff_2.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ArithmeticGaussianGeometry.logPadicValInt, padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2]))
  have t₁ : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hvImpl.filterGtLog.1
    rwa [show R.logHeightLeFinrank_2 (fun i => Real.log (v' i : ℝ)) = 0 from hd] at this
  have t₂ : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin u).depth R)) :=
    hu.tendstoGtLog
  have matrixInProof_26 := InlCondition.tendstoGtLam_23 hryImpl
  have tendstoGtAtTop_2 := InlCondition.tendstoGtLam_23 (S.inlConditionRep z)
  have aevalLeMul : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right (valuationAlgebraMap_5 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendstoGtLam_18)
  have hb := (t₁.mul (matrixInProof_26.mul tendstoGtAtTop_2)).add (t₂.mul (matrixInProof_26.mul aevalLeMul))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hb
  have hdiff : Tendsto (fun i => S.A.mvPolynomialInProof_4 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
      S.A.mvPolynomialInProof_4 (u i) (S.rep y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu2, h0, S.lamBound_22] with i hi hv0Impl hs
    have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have hJImpl : R.J i ≠ 0 := by linarith [hs.2]
    have hpos : (0 : ℝ) < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (by positivity) (by linarith [hs.2])
    have key := S.A.mvPolynomialLog_2 (v' := v' i) (u := u i) (by exact_mod_cast hv0Impl)
      (by exact_mod_cast (show u i ≠ 0 by omega)) r (S.rep y i) (S.rep z i) (w i)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at key
    rw [e i, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    push_cast
    refine key.trans (le_of_eq ?_)
    field_simp
  have hsum := hSphereMembership.add hdiff
  rw [add_zero] at hsum
  exact (hsum.congr fun i => by ring).limUnder_eq

theorem valueEqZero_252 (v) (y z : S.X) (hd : (valuationSubringInProof.fin v).depth R = 0) (hvImpl : R.FilterExpCondition_2 (coeffEqSupport v)) : S.tendstoGtMvPolynomial v y z = 0 := by
  have h0 : S.tendstoGtMvPolynomial v 0 z = 0 := tendsto_nhds_unique (S.tendstoGtMvPolynomial_2 hvImpl (x := 0) S.repEqZero_2 (S.inlConditionRep z))
    (by simpa only [ArithmeticGaussianGeometry.mvPolynomialEqZero_22, zero_div] using tendsto_const_nhds)
  have h1 := S.subLeValuationSubring v y z 0 z hvImpl
  have h2 := S.subLeValuationSubring v 0 z y z hvImpl
  rw [hd, zero_mul] at h1 h2
  linarith

private theorem oneLeLog_37 :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 2 ≤ u₀ R i ∧
      R.J i ≤ Real.log (u₀ R i) ∧ Real.log (u₀ R i) ≤ R.J i + 1 := by
  filter_upwards [R.hU (R.hJImpl.eventually_ge_atTop 1)] with i hi
  have hle : Real.exp (R.J i) ≤ (u₀ R i : ℝ) := Nat.le_ceil _
  have hlt : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (R.J i)
  have h2 : Real.exp (R.J i) + 1 ≤ Real.exp (R.J i + 1) := by
    rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hi, by exact_mod_cast (show (2 : ℝ) ≤ u₀ R i by linarith), ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hle
  · simpa using Real.log_le_log (by linarith) (hlt.le.trans h2)

theorem valuationSubringEqOne : (valuationSubringInProof.inf (u₀ R)).SubringLamCondition R ∧ (valuationSubringInProof.inf (u₀ R)).depth R = 1 := by
  have hJImpl : Tendsto (fun i => (R.J i)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp R.hJImpl).mono_left R.hU
  have primeCondition_24 : (valuationSubringInProof.inf (u₀ R)).depth R = 1 := by
    refine UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using hJImpl.const_add (1 : ℝ)) ?_ ?_) <;>
      filter_upwards [oneLeLog_37] with i hi <;> simp only [valuationSubringInProof.u]
    · rw [le_div_iff₀ (by linarith [hi.1])]; linarith [hi.2.2.1]
    · rw [div_le_iff₀ (by linarith [hi.1]), add_mul, one_mul, inv_mul_cancel₀ (by linarith [hi.1])]
      linarith [hi.2.2.2]
  refine ⟨⟨?_, ⟨2, ?_⟩, fun _ _ => by rw [primeCondition_24]; exact one_pos⟩, primeCondition_24⟩ <;>
    filter_upwards [oneLeLog_37] with i hi
  · exact hi.2.1
  · have hpos : (0 : ℝ) < u₀ R i := Nat.cast_pos.2 (by omega)
    have := (Real.log_le_iff_le_exp hpos).1 (show Real.log (u₀ R i) ≤ 2 * R.J i by linarith)
    simpa [valuationSubringInProof.u] using this

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.FilterExpCondition_2 (coeffEqSupport c))
include hac hc

private theorem tendstoLeLog :
    Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (c i / a i))) ∧
      0 ≤ R.logHeightLeFinrank_2 fun i => Real.log (c i / a i) := by
  obtain ⟨C, hC⟩ := hc
  have hbdImpl : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ C := by
    filter_upwards [hC, R.hU (R.hJImpl.eventually_gt_atTop 0)] with i hi hJImpl
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast (hac i).1
    have hAddLeA : (a i : ℝ) ≤ c i := by exact_mod_cast (hac i).2
    have hc1 : (0 : ℝ) < c i := by linarith
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 hAddLeA)) hJImpl.le, (div_le_iff₀ hJImpl).2 ?_⟩
    calc Real.log (c i / a i) ≤ Real.log (c i) := Real.log_le_log (by positivity) (div_le_self hc1.le ha)
      _ ≤ C * R.J i := (Real.log_le_log hc1 (by simpa using hi)).trans_eq (Real.log_exp _)
  have ht := UltrafilterFilterAtTopUniformOnData.tendstoFilter_2 (hbdImpl.mono fun i hi => abs_le.2 ⟨by linarith [hi.1], hi.2⟩)
  exact ⟨ht, ge_of_tendsto ht (hbdImpl.mono fun i hi => hi.1)⟩

omit hc in
private theorem tendstoGtLam_13 {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R) {ξ : ℝ≥0}
    (hlim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (ξ * (valuationSubringInProof.inf u).depth R)))
    {x z : S.X} {w w' : ℕ → S.A.M.F} {ρ ρ' : ℕ → ℕ} {C : ℝ} (hw : S.InlCondition w x.1) (hw' : S.InlCondition w' z.1)
    (hlab : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (w i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i) :
    Tendsto (fun i => S.d.logBound_16 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation (.inf u)).limUnderAtTop x ((S.surjectiveIffValuation (.inf u)).ν (ξ • z)))) := by
  have hpos : 0 < (valuationSubringInProof.inf u).depth R := hu.2.2 u rfl
  have infinitePlaceInProof_41 : Tendsto (fun i => Real.log |(((c i : ℚ) / a i : ℚ) : ℝ)| / Real.log (u i))
      (R.U : Filter ℕ) (𝓝 (ξ : ℝ)) := by
    have := hlim.div hu.tendstoGtLog hpos.ne'
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    refine this.congr' ?_
    filter_upwards [R.hU (R.hJImpl.eventually_gt_atTop 0)] with i hJImpl
    have hq : |(((c i : ℚ) / a i : ℚ) : ℝ)| = (c i : ℝ) / a i := by
      push_cast; exact abs_of_nonneg (by positivity)
    simp only [Pi.div_apply, hq, div_div_div_cancel_right₀ hJImpl.ne']
    rfl
  have honeImpl : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (w i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i ∧ 1 ≤ |((c i : ℚ) / a i)| := by
    filter_upwards [hlab] with i h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((one_le_div (by exact_mod_cast (hac i).1)).2
      (by exact_mod_cast (hac i).2)).trans (le_abs_self _)⟩
  refine S.tendstoGtLam_14 hu (f := fun i => S.d.logBound_16 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i))
    (((S.infInProof_3 hu).logBound_16 x z w w' ρ ρ' C (fun i => (c i : ℚ) / a i) ξ hw hw' honeImpl infinitePlaceInProof_41).congr fun i => ?_)
  show _ / _ = _ / _
  rw [mul_comm]
  rfl

theorem tendstoGtLam_15 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBound_16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.infLog a c x z)) := by
  obtain ⟨-, hs0⟩ := tendstoLeLog hac hc
  obtain ⟨minimalPeriodInProof, hd₀⟩ := valuationSubringEqOne (R := R)
  have := tendstoGtLam_13 S hac minimalPeriodInProof (ξ := (R.logHeightLeFinrank_2 fun i => Real.log (c i / a i)).toNNReal)
    (by rw [hd₀, mul_one, Real.coe_toNNReal _ hs0]; exact (tendstoLeLog hac hc).1) h h' hρ
  rwa [hd₀, one_mul] at this

theorem valuationSubringIdentity_3 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (valuationSubringInProof.inf u).SubringLamCondition R)
    (hξ : R.logHeightLeFinrank_2 (fun i => Real.log (c i / a i)) = ξ * (valuationSubringInProof.inf u).depth R) :
    S.infLog a c y z = (valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation _).limUnderAtTop y ((S.surjectiveIffValuation (.inf u)).ν (ξ • z)) := by
  obtain ⟨hs, hs0⟩ := tendstoLeLog hac hc
  obtain ⟨minimalPeriodInProof, hd₀⟩ := valuationSubringEqOne (R := R)
  set s := R.logHeightLeFinrank_2 fun i => Real.log (c i / a i)
  have hSupIdentity (A : ℝ≥0) : (S.surjectiveIffValuation (.inf (u₀ R))).limUnderAtTop (S.inlConditionLeDist A y)
      ((S.surjectiveIffValuation (.inf (u₀ R))).ν (s.toNNReal • S.inlConditionLeDist A z)) =
      (valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation (.inf u)).limUnderAtTop (S.inlConditionLeDist A y) ((S.surjectiveIffValuation (.inf u)).ν (ξ • S.inlConditionLeDist A z)) := by
    obtain ⟨w, hw, -, hwl⟩ := inlConditionEqSupportMonomial_2 (mulMembership_8 A y) (Nat.le_ceil (2 * A))
    obtain ⟨w', hw', -, padicAlgClAlgebraMap_3⟩ := inlConditionEqSupportMonomial_2 (mulMembership_8 A z) (Nat.le_ceil (2 * A))
    have hlab : ∀ᶠ i in (R.U : Filter ℕ),
        BinaryForms.IsIntegerStepWithin (w i) (⌈2 * A⌉₊ * S.lam i) ∧ BinaryForms.IsIntegerStepWithin (w' i) (⌈2 * A⌉₊ * S.lam i) ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i :=
      Eventually.of_forall fun i => ⟨hwl i, padicAlgClAlgebraMap_3 i, by push_cast; rfl, by push_cast; rfl⟩
    have := tendsto_nhds_unique
      (tendstoGtLam_13 S hac minimalPeriodInProof (by rwa [hd₀, mul_one, Real.coe_toNNReal _ hs0]) hw hw' hlab)
      (tendstoGtLam_13 S hac hu (by rwa [← hξ]) hw hw' hlab)
    rwa [hd₀, one_mul] at this
  have hl := (S.bGt minimalPeriodInProof).tendstoGtAtTop_24 s.toNNReal y z
  simp only [hSupIdentity] at hl
  exact tendsto_nhds_unique hl (((S.bGt hu).tendstoGtAtTop_24 ξ y z).const_mul _)
end IndepCondition

end ArithmeticProofFramework.Ultralimits
