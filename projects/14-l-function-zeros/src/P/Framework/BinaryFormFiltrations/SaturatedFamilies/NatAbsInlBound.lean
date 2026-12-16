module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonotoneLeTopLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev natAbsInlBound (z : M.F) (θ : ℝ) : M.F := (z.shift θ).discretize 1 0 one_pos

theorem stepIdentity_20 (z : M.F) (θ a : ℝ) : (natAbsInlBound z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [natAbsInlBound]

theorem lowLeRfl_2 (z : M.F) (θ : ℝ) (n : ℕ) : IsIntegerStepWithin ((natAbsInlBound z θ).truncate n) n := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [L2Filtration.stepIdentity, stepIdentity_20, Int.ceil_intCast, NNReal.coe_natCast]
  · have e : ∀ k : ℤ, (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := fun k => by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem stepBoundInProof_35 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.truncate A).step a ≤ (z'.truncate A).step a := by
  simp only [L2Filtration.stepIdentity]
  split_ifs <;> simp [h a]

theorem addBound_378 (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    radius ((natAbsInlBound z θ).truncate n) ≤ √M.mass + (radius z + √M.mass) := by
  have h₁ : dist ((natAbsInlBound z θ).truncate n) 0 ≤ dist (natAbsInlBound z θ) 0 := by
    have := (L2Filtration.lipschitzWithGtLam (L := M.Sub Unit) n).dist_le_mul (natAbsInlBound z θ) 0
    rwa [(L2Filtration.antiInProof.mono (n : ℝ≥0).coe_nonneg).lamIdentity_2, NNReal.coe_one, one_mul] at this
  have h₂ : dist (natAbsInlBound z θ) (z.shift θ) ≤ 1 * √M.mass := (dist_comm _ _).trans_le (L2Filtration.distLeMul one_pos _)
  have h₃ : dist (z.shift θ) z ≤ θ * √M.mass :=
    L2Filtration.distLeMul_4 hθ.1.le le_rfl fun a => z.anti (by linarith [hθ.1])
  show dist _ 0 ≤ √M.mass + (dist z 0 + √M.mass)
  linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.mass) hθ.2, dist_triangle (natAbsInlBound z θ) (z.shift θ) 0,
    dist_triangle (z.shift θ) z 0]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem stepIdentityIntervalIntegralEq {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : 𝔟.isIntegralToSubring g z = 𝔟.matrixLimUnder g z R := by
  rw [𝔟.stepIdentity_47 hg (lowTopLeIff hz), matrixLimUnder, intervalIntegral.integral_congr_ae
    (g := fun _ => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal g (2 * R) ⊓ mulEqPrime z R) - R * 𝔟.rank) (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key : ∀ i : Fin (2 * R), z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := fun i => by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [stepInProof_5, truncInProof, mulEqPrime, key]

theorem leOfTendstoOfTendstoDivLeDivOfLe {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.isIntegralToSubring g z ≤ 𝔟.isIntegralToSubring g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendstoGtMatrix_3 hg z) (𝔟.tendstoGtMatrix_3 hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.matrixBound_98 h q) q.cast_nonneg

theorem valueEqZero_313 : 𝔟.isIntegralToSubring g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendstoGtMatrix_3 hg 0) (by simp [SaturatedFamily.matrixEqZero_32])

theorem tendstoGtAtTop_13 (z : M.F) : Tendsto (fun n : ℕ => 𝔟.isIntegralToSubring g (z.truncate n)) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using (L2Filtration.tendstoGtDist_2 z).const_mul √𝔟.rank))
  rw [Real.dist_eq, dist_comm z]
  exact 𝔟.subLeDist_18 hg _ _

theorem integralIdentity_18 (z : M.F) (n : ℕ) :
    𝔟.isIntegralToSubring g (z.truncate n) = ∫ θ in (0 : ℝ)..1, 𝔟.isIntegralToSubring g ((natAbsInlBound z θ).truncate n) := by
  have hw : (z.truncate n).LowStepFtopData ((n : ℕ) : ℝ) := NNReal.coe_natCast n ▸ L2Filtration.lowIteEqLeft z n
  have comapIffValuation : (∫ θ in (0 : ℝ)..1, (𝔟.stepInProof_5 g (2 * n) (z.truncate n) (n - θ) - n * 𝔟.rank)) =
      ∫ a in (n - 1 : ℝ)..n, (𝔟.stepInProof_5 g (2 * n) (z.truncate n) a - n * 𝔟.rank) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun a => 𝔟.stepInProof_5 g (2 * n) (z.truncate n) a - n * 𝔟.rank) (n : ℝ)
  rw [𝔟.stepIdentity_47 hg hw, ← comapIffValuation]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have hIcoMembership : θ < 1 := lt_of_le_of_ne hθ₁ h₁
  have key : ∀ i : Fin (2 * n),
      (z.truncate n).step (n - θ - (i : ℕ)) = ((natAbsInlBound z θ).truncate n).step (n - (i : ℕ)) := fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
      have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      simp only [L2Filtration.stepIdentity, stepIdentity_20, NNReal.coe_natCast, c]
      split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
  rw [𝔟.stepIdentityIntervalIntegralEq hg (lowLeRfl_2 z θ n), matrixLimUnder]
  simp only [stepInProof_5, truncInProof, mulEqPrime, key]

theorem integralIdentity_12 (z : M.F) : 𝔟.isIntegralToSubring g z = ∫ θ in (0 : ℝ)..1, 𝔟.isIntegralToSubring g (natAbsInlBound z θ) := by
  refine tendsto_nhds_unique (𝔟.tendstoGtAtTop_13 hg z)
    ((tendsto_congr fun n => (𝔟.integralIdentity_18 hg z n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.rank * (√M.mass + (radius z + √M.mass))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendstoGtAtTop_13 hg _)
  · refine (Monotone.measurable fun θ θ' h =>
      𝔟.leOfTendstoOfTendstoDivLeDivOfLe hg (stepBoundInProof_35 (fun a => ?_) n)).aestronglyMeasurable
    rw [stepIdentity_20, stepIdentity_20]
    exact z.anti (by linarith)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.subLeDist_18 hg ((natAbsInlBound z θ).truncate n) 0
    rw [𝔟.valueEqZero_313 hg, sub_zero, ← Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (addBound_378 z hθ n) (Real.sqrt_nonneg _))

theorem matrixIdentity_317 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.isIntegralToSubring g z = conePairing (L2Filtration.ofLatticeElement (𝔟.fiber (onePointMatrix g))) z := by
  have hz : z.LowStepFtopData ((1 : ℕ) : ℝ) :=
    ⟨fun a ha => h₀ a (by push_cast at ha; linarith), fun a ha => h₁ a (by exact_mod_cast ha)⟩
  have supp : Function.support (fun a => val (𝔟.fiber (onePointMatrix g) ⊓ z.step a) -
      if a ≤ 0 then val (𝔟.fiber (onePointMatrix g)) else 0) ⊆ Set.Ioc 0 1 := Function.support_subset_iff'.2 fun a hn => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a h, inf_bot_eq, CompleteRankLattice.val_bot, ite_eq_right (by linarith), sub_zero]
  rw [𝔟.stepIdentity_47 hg hz, L2Filtration.stepIdentity_3, ← intervalIntegral.integral_eq_integral_of_support_subset supp]
  simp only [Nat.cast_one, sub_self, one_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ha
  show 𝔟.truncInProof g (1 + 1) _ - _ = _
  rw [𝔟.addIdentity_212 hg (q := 1) (by simp only [Nat.cast_one]; exact h₀ _ (by linarith [ha.2])),
    𝔟.arithmeticActionCoordEq hg, ite_eq_right (by linarith [ha.1]), FiniteMassSubmoduleSystem.subCardEq]
  simp

end SaturatedFamily

theorem SaturatedFiltration.integrableEqStep_2 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) ∧
    conePairing (subInProof_25 z q) (c.supportMemIdeal g hg q) - conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q) =
      ∫ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) := by
  have hm : (subInProof_25 z q).firstMoment - (subInProof_25 (0 : M.F) q).firstMoment = z.firstMoment * q := by
    have := SaturatedFamily.constEqMatrix_3 hg ⊤ z q
    rwa [SaturatedFamily.matrixInProof_209, SaturatedFamily.constIdentity _ hg, subEqTop, matrixIdentity _ (L2Filtration.ofLatticeElement ⊤), matrixIdentity _ (L2Filtration.ofLatticeElement ⊤), L2Filtration.topIdentity_3,
      L2Filtration.topIdentity_3, L2Filtration.topIdentity_3] at this
  have e : ∀ a, (c.step a).matrixInProof_209 g z q - (if a ≤ 0 then z.firstMoment * q else 0) =
      (conePairing (L2Filtration.ofLatticeElement ((c.supportMemIdeal g hg q).step a)) (subInProof_25 z q) - if a ≤ 0 then (subInProof_25 z q).firstMoment else 0) -
      (conePairing (L2Filtration.ofLatticeElement ((c.supportMemIdeal g hg q).step a)) (subInProof_25 (0 : M.F) q) - if a ≤ 0 then (subInProof_25 (0 : M.F) q).firstMoment else 0) :=
    fun a => by
      rw [SaturatedFamily.matrixInProof_209, SaturatedFiltration.supportMemIdeal, IsL2Filtration.stepEqApp, matrixIdentity (subInProof_25 z q), matrixIdentity (subInProof_25 (0 : M.F) q)]
      split_ifs <;> linarith
  have i₁ := L2Filtration.integrableGtStep_2 (c.supportMemIdeal g hg q) (subInProof_25 z q)
  have i₂ := L2Filtration.integrableGtStep_2 (c.supportMemIdeal g hg q) (subInProof_25 (0 : M.F) q)
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, ← L2Filtration.integrableEqStep, ← L2Filtration.integrableEqStep, matrixIdentity (subInProof_25 z q),
    matrixIdentity (subInProof_25 (0 : M.F) q)]

theorem SaturatedFiltration.tendstoGtStep_8 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).matrixInProof_209 g z q - if a ≤ 0 then z.firstMoment * q else 0) / q) atTop
      (𝓝 (c.isIntegralToSubring g z)) := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  obtain ⟨R, hR, top, bot⟩ : ∃ R : ℝ, 0 < R ∧ (∀ a ≤ -R, c.step a = SaturatedFamily.const ⊤) ∧
      ∀ a ≥ R, c.step a = SaturatedFamily.const ⊥ := ⟨|lo| + |hi| + 1, by positivity,
    fun a ha => le_antisymm (SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqTop]; exact le_top)
      (by rw [← hlo]; exact c.anti (by linarith [neg_abs_le lo, abs_nonneg hi])),
    fun a ha => le_antisymm (by rw [← hhi]; exact c.anti (by linarith [le_abs_self hi, abs_nonneg lo]))
      (SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqBot_2]; exact bot_le)⟩
  have out : ∀ (q : ℕ) a, a ∉ Set.Icc (-R) R →
      (c.step a).matrixInProof_209 g z q - (if a ≤ 0 then z.firstMoment * q else 0) = 0 := fun q a ha => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with ha | ha
    · rw [top a ha.le, SaturatedFamily.constEqMatrix_3 hg, L2Filtration.topIdentity_3, ite_eq_left (by linarith), sub_self]
    · rw [bot a ha.le, SaturatedFamily.constEqMatrix_3 hg, L2Filtration.botEqZero, matrixEqZero_2, zero_mul, ite_eq_right (by linarith),
        sub_self]
  have logHeightBound : ∀ (q : ℕ) a, |(c.step a).matrixInProof_209 g z q / q| ≤ √M.mass * radius z := fun q a => by
    have := (c.step a).matrixDist hg z 0 q
    rw [SaturatedFamily.matrixEqZero_32, zero_div, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).monotoneLeTopLe) dist_nonneg)
  have lim : c.isIntegralToSubring g z = ∫ a, ((c.step a).isIntegralToSubring g z - if a ≤ 0 then z.firstMoment else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_ge]
  rw [lim]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-R) R).indicator fun _ => √M.mass * radius z + |z.firstMoment|)
    (fun q => ((c.integrableEqStep_2 hg z q).1.div_const _).aestronglyMeasurable)
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun q => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sub_div]
      refine (abs_sub _ _).trans (add_le_add (logHeightBound q a) ?_)
      split_ifs <;> rcases eq_or_ne (q : ℝ) 0 with h | h <;> simp [h]
    · rw [Set.indicator_of_notMem ha, out q a ha, zero_div, norm_zero]
  · refine (((c.step a).tendstoGtMatrix_3 hg z).sub_const (if a ≤ 0 then z.firstMoment else 0)).congr'
      ((eventually_ne_atTop 0).mono fun q hq => ?_)
    dsimp only
    split_ifs <;> simp [sub_div, hq]

end BinaryForms
end ArithmeticProofFramework
