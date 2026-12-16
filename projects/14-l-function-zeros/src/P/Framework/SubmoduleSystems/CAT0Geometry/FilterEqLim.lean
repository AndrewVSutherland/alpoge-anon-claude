module

public import P.CellFunctionalCalculus.SlopeMaximisers.IioBotMem
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.GaussianModels.StepRankIntegrals.StepGt
public import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ValBotLintegralLiminfLeTheory
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L] {P : Sublattice L} {d : L → ℝ}

private theorem antitoneGt_6 {s : ℝ → L} (h : Antitone s) : Antitone fun t => val (s t) :=
  fun _ _ e => RealValuedLattice.strictMonotoneLe_2 (h e)

theorem subLeIntegral {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have key : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      V (a + n * t) - V a ≤ (∫ b in a..(a + n * t), r b) + t * (r a - r (a + n * t)) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a + ((n + 1 : ℕ) : ℝ) * t = a + n * t + t := by push_cast; ring
      rw [e, ← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable
        anti.intervalIntegrable]
      have h1 := h (a + n * t) (a + n * t + t) (by linarith)
      have h2 := (mulLeIntegral_2 anti (show a + n * t ≤ a + n * t + t by linarith)).1
      rw [add_sub_cancel_left] at h1 h2
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) * (r a - r c) / ε)
  have valuePos_20 : (0 : ℝ) < n + 1 := by positivity
  have k := key (n + 1) (div_nonneg (sub_nonneg.2 hac) valuePos_20.le)
  rw [Nat.cast_succ, mul_div_cancel₀ _ valuePos_20.ne', add_sub_cancel] at k
  rw [div_lt_iff₀ hε] at hn
  have small : (c - a) / (n + 1) * (r a - r c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ valuePos_20]
    nlinarith
  linarith

theorem mulEqIntegral_3 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, IioCondition P d a (s a)) {a c : ℝ}
    (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have k := subEqIntegral (V := fun b => -(d (s b) - b * val (s b)))
    (antitoneGt_6 anti) h
    (fun x y _ hxy => by
      have m1 := (max x).2 (s y) (max y).1
      have prodEqMul := (max y).2 (s x) (max x).1
      constructor <;> linarith)
  linarith

theorem topGtMatrix (x : L2Filtration L) (a : ℝ) : IioCondition ⊤ (fun S => conePairing (ofLatticeElement S) x) a (x.step a) :=
  ⟨by simp, fun T _ => (sLeStep_2 x a T).1⟩

theorem matrixEqZero_16 (x : L2Filtration L) : conePairing (ofLatticeElement ⊥) x = 0 := by
  rw [botEqZero, matrixEqZero_2]

private theorem powIdentitySqrtSqEq (S : L) : radius (ofLatticeElement S) = √(val S) := by
  rw [← powIdentity_5 S, Real.sqrt_sq (valueNonneg _)]

private theorem integralIdentity_52 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
    rw [uIoc_of_le hab] at ht; exact h t ht.1 ht.2)

private theorem antitoneGtStep_3 (x : L2Filtration L) (S : L) : Antitone fun t => val (S ⊓ x.step t) :=
  antitoneGt_6 fun _ _ h => inf_le_inf_left _ (x.anti h)

private theorem antitoneGt_9 {v : ℝ} (hvImpl : 0 ≤ v) : Antitone fun t : ℝ => if t ≤ 0 then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> linarith

private theorem integralEqMul_7 {v : ℝ} (hvImpl : 0 ≤ v) {n : ℝ} (hn : 0 ≤ n) :
    ∫ t in (-n)..n, (if t ≤ 0 then v else 0) = n * v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (antitoneGt_9 hvImpl).intervalIntegrable (antitoneGt_9 hvImpl).intervalIntegrable,
    integralIdentity_52 (g := fun _ => v) (by linarith) fun t _ h => by simp [h],
    integralIdentity_52 (g := fun _ => 0) hn fun t h _ => by simp [h]]
  simp

theorem matrixBound_113 (S : L) (x : L2Filtration L) : conePairing (ofLatticeElement S) x ≤ radius x * √(val S) :=
  (le_abs_self _).trans ((matrixLeMul _ _).trans (by rw [powIdentitySqrtSqEq, mul_comm]))

theorem readGt_2 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ}
    (hR : 0 ≤ R) :
    IsL2Filtration fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  have lo : ∀ a ≤ -R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊤ : L) :=
    fun a ha => ite_eq_left ha
  have hi : ∀ a > R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊥ : L) := fun a ha =>
    (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))
  have mid : ∀ a, -R < a → a ≤ R → (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = s a :=
    fun a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have analyticAtGtPolynomial : Antitone fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else (⊥ : L) := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact anti hab | (exfalso; linarith)
  refine ⟨analyticAtGtPolynomial, fun a => ?_, ?_, ?_, (integrableOnGtIoi analyticAtGtPolynomial lo hi).1,
    (integrableOnGtIoi analyticAtGtPolynomial lo hi).2⟩
  · refine le_antisymm (le_iInf₂ fun b hb => analyticAtGtPolynomial (le_of_lt hb)) ?_
    rcases le_or_gt a (-R) with ha | ha
    · rw [lo a ha]; exact le_top
    rcases le_or_gt a R with ha' | ha'
    · rw [mid a ha ha', left a]
      refine le_iInf₂ fun b hb => ?_
      have hc : b ⊔ (a - R) / 2 < a := sup_lt_iff.2 ⟨hb, by linarith⟩
      refine iInf₂_le_of_le _ hc ?_
      rw [mid _ (lt_of_lt_of_le (by linarith) le_sup_right) (by linarith)]
      exact anti le_sup_left
    · exact iInf₂_le_of_le ((R + a) / 2) (by simp only [mem_Iio]; linarith)
        (by rw [hi _ (by linarith), hi a ha'])
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (by rw [lo _ le_rfl]))
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (by rw [hi _ (by linarith)]))

section Cut
variable {s : ℝ → L} (hd : SublatticeBotMemTopMemIioData P d) (anti : Antitone s) (max : ∀ a, IioCondition P d a (s a)) {R : ℝ}
  {x : L2Filtration L} (hx : LowStepFtopData x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem matrixBound_129 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    conePairing (ofLatticeElement (s a)) x ≤ d (s a) ∧ conePairing (ofLatticeElement (s a)) x - conePairing (ofLatticeElement ⊤) x ≤ d (s a) - d ⊤ := by
  have hR : 0 ≤ R := by linarith
  have F : ∀ S, conePairing (ofLatticeElement S) x = -R * val S + ∫ b in (-R)..R, val (x.step b ⊓ S) := fun S => by
    rw [matrixIdentity, matrixIdentity_60 hR (hx.low _ le_rfl) hx.high, matrixIdentityEq]
    simp only [matrixIdentity_29]
  have ii : ∀ (S : L) (u v : ℝ), IntervalIntegrable (fun b => val (x.step b ⊓ S)) volume u v :=
    fun S u v => (antitoneGt_6 fun b c hbc => inf_le_inf_right _ (x.anti hbc)).intervalIntegrable
  have S1 := mulEqIntegral_3 anti max h₂
  have S2Impl := mulEqIntegral_3 anti max (show -R ≤ R by linarith)
  have mvPolynomialInProof := (max R).2 ⊥ hd.bot_mem
  rw [hd.bot, CompleteRankLattice.val_bot] at mvPolynomialInProof
  have k1Impl := (max (-R)).2 ⊤ hd.top_mem
  have AddSubgroupDiffDifferentiableData := F (s a)
  have repEqTop := F ⊤
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ a) (ii _ a _),
    integralIdentity_52 h₁.le (g := fun _ => val (s a)) fun b h1 h2 => by
      rw [mid b h1 (h2.trans h₂), inf_eq_right.2 (anti h2)],
    integralIdentity_52 h₂ (g := fun b => val (s b)) fun b h1 h2 => by
      rw [mid b (h₁.trans h1) h2, inf_eq_left.2 (anti h1.le)],
    intervalIntegral.integral_const, smul_eq_mul] at AddSubgroupDiffDifferentiableData
  rw [integralIdentity_52 (by linarith) (g := fun b => val (s b)) fun b h1 h2 => by
    rw [inf_top_eq, mid b h1 h2]] at repEqTop
  constructor <;> linarith

theorem memStepLe (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : L2Filtration L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * radius y) :
    radius x ≤ |B| := by
  have insInProof : ∀ c, x.step c ∈ P := fun c => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; exact hd.top_mem
    rcases le_or_gt c R with h2 | h2
    · rw [mid c h1 h2]; exact (max c).1
    · rw [hx.high c h2]; exact hd.bot_mem
  have colIdentityMemValuationSubring : ∀ c, -R < c → conePairing (ofLatticeElement (x.step c)) x ≤ d (x.step c) := fun c hc => by
    rcases le_or_gt c R with h2 | h2
    · rw [mid c hc h2]; exact (matrixBound_129 hd anti max hx mid hc h2).1
    · rw [hx.high c h2, matrixEqZero_16, hd.bot]
  have BinaryPolynomialImpl : ∀ c ≤ R, conePairing (ofLatticeElement (x.step c)) x - conePairing (ofLatticeElement ⊤) x ≤ d (x.step c) - d ⊤ := fun c hc => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; simp
    · rw [mid c h1 hc]; exact (matrixBound_129 hd anti max hx mid h1 hc).2
  have bound : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      radius x ^ 2 ≤ |B| * radius x + (|B| + radius x) * √(2 * (R + δ) * (δ * totalRank L)) := by
    intro δ hδ algebraMapInProof_163
    have fin := hx.rangeInlBound_2 hδ
    have hInlBoundEqStep : ∀ a, (x.discretize δ 0 hδ).step a = x.step (δ * ⌈a / δ⌉) := fun a => by simp
    have continuousInProof_22 : ∀ a, a ≤ δ * ⌈a / δ⌉ := fun a => (div_le_iff₀' hδ).1 (Int.le_ceil _)
    have hAlgebraMapIffNorm : ∀ a, δ * ⌈a / δ⌉ < a + δ := fun a => by
      nlinarith [Int.ceil_lt_add_one (a / δ), mul_div_cancel₀ a hδ.ne']
    have key1Impl : conePairing x (x.discretize δ 0 hδ) ≤ B * radius (x.discretize δ 0 hδ) := by
      rw [matrixIdentity, degIdentityTopIdentityGt]
      refine (degIdentityPairIdentityLe (matrixEqZero_16 x) hd.bot fin (fun a ha => ?_) (fun a ha => ?_)).trans
        (hB _ fin fun a => by rw [hInlBoundEqStep]; exact insInProof _)
      · simp only [hInlBoundEqStep]; exact colIdentityMemValuationSubring _ (by linarith [continuousInProof_22 a])
      · simp only [hInlBoundEqStep]; exact BinaryPolynomialImpl _ (by linarith [hAlgebraMapIffNorm a])
    have hsh : ∀ a, (x.shift (-δ)).step a ≤ (x.discretize δ 0 hδ).step a := fun a => by
      rw [natAbsEqStep, hInlBoundEqStep]; exact x.anti (by linarith [hAlgebraMapIffNorm a])
    have mDiff : x.firstMoment - (x.discretize δ 0 hδ).firstMoment ≤ δ * totalRank L := by
      have k := measureIdentityIntegralMonoAeLe hsh
      rw [natAbsEqAdd] at k
      linarith
    have hMeasureEqInlBound : ∫ p, |p.1 - p.2| ∂jointRankMeasure (x.discretize δ 0 hδ) x = x.firstMoment - (x.discretize δ 0 hδ).firstMoment := by
      rw [measureIdentity_6 (x.discretize δ 0 hδ) x, measureIdentity_7 (x.discretize δ 0 hδ) x,
        ← integral_sub (integrableGtMeasure_2 _ _) (integrableGt_2 _ _)]
      exact integral_congr_ae ((nullIciLe (stepBoundInProof_7 x hδ)).mono fun p hp =>
        (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _))
    have finrankZMod : dist (x.discretize δ 0 hδ) x ^ 2 ≤ 2 * (R + δ) * (δ * totalRank L) := by
      have k := (distLeMeasure (hx.inlBound hδ) (hx.mono (by linarith : R ≤ R + δ))).1
      rw [hMeasureEqInlBound] at k
      exact k.trans (mul_le_mul_of_nonneg_left mDiff (by linarith))
    have detLeCard : dist x (x.discretize δ 0 hδ) ≤ √(2 * (R + δ) * (δ * totalRank L)) := by
      rw [dist_comm]; exact (le_abs_self _).trans (Real.abs_le_sqrt finrankZMod)
    have i1Impl := matrixLeDist x x (x.discretize δ 0 hδ)
    rw [matrixEqPow] at i1Impl
    have ny : radius (x.discretize δ 0 hδ) ≤ radius x + dist x (x.discretize δ 0 hδ) :=
      (dist_triangle_left _ 0 x).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (valueNonneg (x.discretize δ 0 hδ)),
      mul_le_mul_of_nonneg_left ny (abs_nonneg B), mul_le_mul_of_nonneg_left detLeCard (valueNonneg x),
      mul_le_mul_of_nonneg_left detLeCard (abs_nonneg B)]
  have main : radius x ^ 2 ≤ |B| * radius x := by
    have cont : Continuous fun δ : ℝ =>
        |B| * radius x + (|B| + radius x) * √(2 * (R + δ) * (δ * totalRank L)) := by fun_prop
    have T := (cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat R)
    simp only [add_zero, zero_mul, mul_zero, Real.sqrt_zero] at T
    refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun k hk => bound _ ?_ ?_⟩)
    · exact div_pos hR (by exact_mod_cast hk)
    · exact div_le_self hR.le (by exact_mod_cast hk)
  nlinarith [valueNonneg x, abs_nonneg B]
end Cut

private theorem eNNRealLeB {C : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (mF : ∀ n, Measurable (F n))
    (mG : Measurable G) (EvalEvalCondition : ∀ t > 0, 0 ≤ G t) (ev : ∀ t, ∀ᶠ n in atTop, F n t = G t)
    (hF : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (F n t) ≤ ENNReal.ofReal C) :
    IntegrableOn G (Ioi 0) := by
  refine And.intro mG.aestronglyMeasurable ((hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ EvalEvalCondition))).2 (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := C))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (G t)
      = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (F n t)) atTop := lintegral_congr fun t => by
        rw [liminf_congr ((ev t).mono fun n h => congrArg ENNReal.ofReal h), liminf_const]
    _ ≤ _ := lintegral_liminf_le fun n => (mF n).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hF)

theorem integrableOnGtIoi_10 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → L2Filtration L}
    (hx : ∀ n, radius (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (totalRank L - val (s a))) (Iio 0) := by
  have ev : ∀ t, ∀ᶠ n : ℕ in atTop, (x n).step t = s t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun n hn => by
      have := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
      exact mid n t (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have sq : ∀ n, ENNReal.ofReal (radius (x n) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun n =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (valueNonneg _) (hx n) 2)
  have hvImpl := antitoneGt_6 anti
  refine ⟨eNNRealLeB (fun n => measurable_id.mul (antitoneGt_6 (x n).anti).measurable)
    (measurable_id.mul hvImpl.measurable)
    (fun t ht => mul_nonneg ht.le (padicValRatNonneg _)) (fun t => (ev t).mono fun n h => by simp [h])
    fun n => (ioiLeENNReal _).trans (sq n), ?_⟩
  have hn := eNNRealLeB (G := fun t => t * (totalRank L - val (s (-t)))) (fun n => measurable_id.mul
    (measurable_const.sub ((antitoneGt_6 (x n).anti).measurable.comp measurable_neg)))
    (measurable_id.mul (measurable_const.sub (hvImpl.measurable.comp measurable_neg)))
    (fun t ht => mul_nonneg ht.le (sub_nonneg.2 (RealValuedLattice.strictMonotoneLe_2 le_top)))
    (fun t => (ev (-t)).mono fun n h => by simp [h]) fun n => (ioiLeENNReal_2 _).trans (sq n)
  rw [← integrable_indicator_iff measurableSet_Iio]
  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1
  ext a
  by_cases ha : a < 0 <;> simp [indicator_apply, ha]

private theorem tendstoGtLim (S : L) (h : L2Filtration L) : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..n,
    (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) atTop (𝓝 (conePairing (ofLatticeElement S) h)) := by
  rw [stepIdentity_3]
  exact intervalIntegral_tendsto_integral (integrableGtStep S h)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

section Max
variable (hd : SublatticeBotMemTopMemIioData P d) {h : L2Filtration L} (max : ∀ a, IioCondition P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem matrixBound_172 {S : L} (hS : S ∈ P) : d S ≤ conePairing (ofLatticeElement S) h := by
  have hu := antitoneGtStep_3 h S
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.infClosed hS (max b).1
  have vS := padicValRatNonneg S
  have comb : ∀ n : ℕ, d S ≤ (∫ t in (-(n : ℝ))..n,
      (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) + |B| * √(val (h.step n)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have w := subLeIntegral
      (V := fun t => -(d (S ⊓ h.step t) - t * val (S ⊓ h.step t))) hu (by linarith : -(n : ℝ) ≤ n)
      fun b c hbc => by
        have smImpl := hd.sup _ (mem b) _ (max c).1
        have valuationBound := (max c).2 _ (P.supClosed (mem b) (max c).1)
        have e1 : S ⊓ h.step b ⊓ h.step c = S ⊓ h.step c := by
          rw [inf_assoc, inf_eq_right.2 (h.anti hbc)]
        have finsuppAntidiagIffDegree := RealValuedLattice.val_sup_add_val_inf (S ⊓ h.step b) (h.step c)
        rw [e1] at smImpl finsuppAntidiagIffDegree
        linear_combination smImpl + valuationBound + c * finsuppAntidiagIffDegree
    have smImpl := hd.sup _ hS _ (max (-n)).1
    have valuationBound := (max (-n)).2 _ (P.supClosed hS (max (-n)).1)
    have finsuppAntidiagIffDegree := congrArg ((-(n : ℝ)) * ·) (RealValuedLattice.val_sup_add_val_inf S (h.step (-n)))
    have h1 := hB _ (mem n)
    have h2 : B * √(val (S ⊓ h.step n)) ≤ |B| * √(val (h.step n)) := by
      gcongr <;> first | exact le_abs_self B | exact RealValuedLattice.strictMonotoneLe_2 inf_le_right
    have h3 : 0 ≤ n * val (S ⊓ h.step n) := mul_nonneg hn (padicValRatNonneg _)
    rw [intervalIntegral.integral_sub hu.intervalIntegrable (antitoneGt_9 vS).intervalIntegrable,
      integralEqMul_7 vS hn]
    linarith
  have T := (tendstoGtLim S h).add
    (((Real.continuous_sqrt.tendsto 0).comp (tendstoGtStep_6 h)).const_mul |B|)
  rw [Real.sqrt_zero, mul_zero, add_zero] at T
  exact ge_of_tendsto T (Eventually.of_forall comb)

omit hB in
theorem matrixLeStep_4 (a : ℝ) : conePairing (ofLatticeElement (h.step a)) h ≤ d (h.step a) := by
  have vS := padicValRatNonneg (h.step a)
  refine le_of_tendsto (tendstoGtLim _ h) (eventually_atTop.2 ⟨⌈|a|⌉₊, fun n hn => ?_⟩)
  have hn' : |a| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
  have h2 : a ≤ n := by linarith [le_abs_self a]
  have ii := fun u v => (antitoneGtStep_3 h (h.step a)).intervalIntegrable (μ := volume) (a := u) (b := v)
  rw [intervalIntegral.integral_sub (ii _ _) (antitoneGt_9 vS).intervalIntegrable,
    integralEqMul_7 vS (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ a)
    (ii a _)]
  have S1 := mulEqIntegral_3 h.anti max h2
  have mvPolynomialInProof := (max n).2 ⊥ hd.bot_mem
  rw [hd.bot, CompleteRankLattice.val_bot] at mvPolynomialInProof
  rw [integralIdentity_52 h1 (g := fun _ => val (h.step a)) fun t _ ht => by rw [inf_eq_left.2 (h.anti ht)],
    integralIdentity_52 h2 (g := fun t => val (h.step t)) fun t ht _ => by rw [inf_eq_right.2 (h.anti ht.le)],
    intervalIntegral.integral_const, smul_eq_mul]
  linarith
end Max

theorem mulBoundInProof_101 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : L2Filtration L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * radius y)
    {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have k := hB (ofLatticeElement S) (ValBotLintegralLiminfLeTheory.rangeStep_5 S) (fun a => by
    rw [stepEqBot_2]
    split_ifs <;> assumption)
  rwa [ValBotLintegralLiminfLeTheory.stepIocEq h0, powIdentitySqrtSqEq] at k

theorem SublatticeBotMemTopMemIioData.filterEqLim (hd : SublatticeBotMemTopMemIioData P d) {B : ℝ}
    (hB : ∀ y : L2Filtration L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * radius y) :
    ∃ h : L2Filtration L, (∀ S ∈ P, d S ≤ conePairing (ofLatticeElement S) h) ∧
      (∀ a, h.step a ∈ P ∧ d (h.step a) = conePairing (ofLatticeElement (h.step a)) h) ∧ radius h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.evalEqTotalDegree
  have hB' : ∀ S ∈ P, d S ≤ B * √(val S) := fun S hS =>
    mulBoundInProof_101 hd.bot hd.bot_mem hd.top_mem hB hS
  let pointSubmodule : ℕ → L2Filtration L := fun n => L2Filtration.ofIsL2Filtration _ (readGt_2 anti left (R := (n : ℝ) + 1) (by positivity))
  have padicIntDistinct : ∀ n : ℕ, LowStepFtopData (pointSubmodule n) ((n : ℝ) + 1) := fun n =>
    ⟨fun a ha => ite_eq_left ha,
      fun a ha => (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))⟩
  have cm : ∀ (n : ℕ) a, -((n : ℝ) + 1) < a → a ≤ (n : ℝ) + 1 → (pointSubmodule n).step a = s a :=
    fun n a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have cn : ∀ n, radius (pointSubmodule n) ≤ |B| := fun n =>
    memStepLe hd anti max (padicIntDistinct n) (cm n) (by positivity) hB
  have sq := integrableOnGtIoi_10 anti cn cm
  let h : L2Filtration L := ⟨s, anti, left, top, bot, sq.1, sq.2⟩
  refine ⟨h, fun S hS => matrixBound_172 hd max hB' hS, fun a => ⟨(max a).1,
    le_antisymm (matrixBound_172 hd max hB' (max a).1) (matrixLeStep_4 hd max a)⟩, ?_⟩
  have hABound_8 : ∀ (n : ℕ) a, -((n : ℝ≥0) : ℝ) < a → a ≤ ((n : ℝ≥0) : ℝ) →
      (h.truncate n).step a = s a := fun n a h1 h2 => by
    rw [stepIdentity]
    simp only [not_le.2 h1, h2, ↓reduceIte]
    try rfl
  have T := (tendstoGtDist_2 h).const_add |B|
  rw [add_zero] at T
  refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have cbImpl : dist (h.truncate n) 0 ≤ |B| := memStepLe hd anti max (lowIteEqLeft h n) (hABound_8 n)
    (by exact_mod_cast (show 0 < n by omega)) hB
  have t := dist_triangle h (h.truncate n) 0
  show dist h 0 ≤ _
  linarith

end ValBotLintegralLiminfLeTheory
end ArithmeticProofFramework
