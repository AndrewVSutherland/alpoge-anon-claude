import P.PointedCurveHeights.DiscFormComparison.PolynomialMvPolynomial
import P.PointedCurveHeights.DiscFormComparison.TendstoGtCoeff
import P.PointedCurveHeights.DiscFormComparison.ValueNeZero
import P.PointedCurveHeights.DiscFormComparison.DerivationIdentity
import P.PointedCurveHeights.DiscFormComparison.DifferentiableOnUpdate

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace Arithmetic.MilnorWood.DiscFormComparison.MetricBallTheory.SubalgebraIsIntegralCondition.DistZeroLeftSingleZeroOneTheory

open Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition SummableIntIffSummableNatAndNegSumTheory
open Arithmetic.MilnorWood.DiscFormComparison.MetricBallTheory.SubalgebraIsIntegralCondition.WittVectorMonotoneTheory
open Arithmetic.MilnorWood.DiscFormComparison.MetricBallTheory.SubalgebraIsIntegralCondition.CoeffOrderTopNeDistZeroLeftTheory

private lemma normLeMax {d : ℕ} {a : ℕ → ℂ} {x : ℂ}
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at h
  have hxd : x ^ d = -∑ i ∈ Finset.range d, a i * x ^ i := eq_neg_of_add_eq_zero_left h
  have hle : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, hxd, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hi') (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have := le_of_mul_le_mul_right hle hpos
  linarith

private lemma hahnSeriesMemSubalgebra_2 (n : ℤ) (a : ℂ) : HahnSeries.single n a ∈ subalgebraInProof_44 := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [HahnSeries.coeff_single_of_ne hm]

private lemma derivationIdentity_110 {y : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44) (n : ℤ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : derivationInProof_2 (HahnSeries.single n 1 * y) s = s ^ n * derivationInProof_2 y s := by
  have h := map_mul (polynomialMvPolynomial_19 s hs hs1) ⟨_, hahnSeriesMemSubalgebra_2 n 1⟩ ⟨y, hy⟩
  simp only [derivationIdentity_14] at h
  rw [show HahnSeries.single n (1 : ℂ) * y = ((⟨_, hahnSeriesMemSubalgebra_2 n 1⟩ * ⟨y, hy⟩ : subalgebraInProof_44) : ℂ⸨X⸩)
    from rfl, h]
  congr 1
  unfold derivationInProof_2
  rw [tsum_eq_single n fun m hm => by simp [HahnSeries.coeff_single_of_ne hm]]
  simp

private lemma derivationLeC {y c : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44) (hc : c ∈ subalgebraInProof_44) (hc0 : c ≠ 0)
    (hyc : ∀ n < c.order, y.coeff n = 0) :
    ∃ ε > 0, ∃ C, ∀ t ∈ ball (0 : ℂ) ε, t ≠ 0 → ‖derivationInProof_2 y t / derivationInProof_2 c t‖ ≤ C := by
  set k := c.order
  have hY := DerivZpowDifferentiableAtZpowTheory.tendstoGtCoeff_2 hy k hyc
  have hC := DerivZpowDifferentiableAtZpowTheory.tendstoGtCoeff_2 hc k fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hTotalDegreeLePow : c.coeff k ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc0
  have hlim := (hY.div hC hTotalDegreeLePow).norm
  have logHeightLeFinrank : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y.coeff k / c.coeff k‖ + 1 > ‖derivationInProof_2 y t / derivationInProof_2 c t‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin] with t ht ht0Impl
    have hSubtypeDistinct_3 : t ≠ 0 := ht0Impl
    have hu : t ^ (-k) ≠ 0 := zpow_ne_zero _ hSubtypeDistinct_3
    simp only [Pi.div_apply] at ht
    rw [mul_div_mul_right _ _ hu] at ht
    exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp logHeightLeFinrank)
  exact ⟨ε, hε, _, fun t ht ht0Impl => (hball (by simpa using ht) ht0Impl).le⟩

theorem fMemSubalgebra_2 {f : ℂ⸨X⸩} (hf : IsIntegral subalgebraInProof_44 f) {c : ℂ⸨X⸩}
    (hc : c ∈ subalgebraInProof_44) (hc0 : c ≠ 0) (hcf : c * f ∈ subalgebraInProof_44) : f ∈ subalgebraInProof_44 := by
  classical
  by_cases rEqZero : f = 0
  · rw [rEqZero]
    exact Subalgebra.zero_mem _
  obtain ⟨p, hpmImpl, hp⟩ := hf
  set d := p.natDegree
  set N : ℕ := (-f.order).toNat
  set y : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) 1 * (c * f)
  have hy : y ∈ subalgebraInProof_44 := Subalgebra.mul_mem _ (hahnSeriesMemSubalgebra_2 _ _) hcf
  have hyc : ∀ n < c.order, y.coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : y.order = N + (c.order + f.order) := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero hc0 rEqZero),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_mul hc0 rEqZero]
    have h2 : (0 : ℤ) ≤ N + f.order := by
      have := Int.self_le_toNat (-f.order)
      omega
    rw [h1]
    omega
  set G : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range d, ‖derivationInProof_2 (p.coeff i : ℂ⸨X⸩) t‖
  have hG0Impl : ∀ t, 0 ≤ G t := fun t => by positivity
  have hbound : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖derivationInProof_2 y t / derivationInProof_2 c t‖ ≤ G t := by
    intro t ht0Impl ht1Impl
    have hValueEqZero_43 : derivationInProof_2 y t = t ^ (N : ℤ) * derivationInProof_2 (c * f) t := derivationIdentity_110 hcf N ht0Impl ht1Impl
    by_cases hct : derivationInProof_2 c t = 0
    · rw [hct, div_zero, norm_zero]
      exact hG0Impl t
    set φ := derivationInProof_2 (c * f) t / derivationInProof_2 c t with hDerivativeIdentity_4
    have hrel : (∑ i ∈ Finset.range (d + 1),
        p.coeff i * (⟨c, hc⟩ : subalgebraInProof_44) ^ (d - i) * (⟨c * f, hcf⟩ : subalgebraInProof_44) ^ i) = 0 := by
      apply Subtype.ext
      push_cast
      have hp' : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp
        exact hp
      calc ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * c ^ (d - i) * (c * f) ^ i
          = c ^ d * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hidImpl : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← pow_sub_mul_pow c hidImpl]
            ring
        _ = 0 := by rw [hp', mul_zero]
    have hE := congrArg (polynomialMvPolynomial_19 t ht0Impl ht1Impl) hrel
    simp only [map_sum, map_zero, map_mul, map_pow, derivationIdentity_14] at hE
    have honeImpl : derivationInProof_2 (1 : ℂ⸨X⸩) t = 1 := by
      have := map_one (polynomialMvPolynomial_19 t ht0Impl ht1Impl)
      simpa [derivationIdentity_14] using this
    have hlead : p.coeff d = 1 := hpmImpl.coeff_natDegree
    have oneLeExpExp : φ ^ d + ∑ i ∈ Finset.range d, derivationInProof_2 (p.coeff i : ℂ⸨X⸩) t * φ ^ i = 0 := by
      have hmul : derivationInProof_2 c t ^ d *
          (∑ i ∈ Finset.range (d + 1), derivationInProof_2 (p.coeff i : ℂ⸨X⸩) t * φ ^ i) = 0 := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hidImpl : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hDerivativeIdentity_4, div_pow, ← pow_sub_mul_pow (derivationInProof_2 c t) hidImpl]
        field_simp
      have hsum := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hct)
      rw [Finset.sum_range_succ, hlead, Subalgebra.coe_one, honeImpl, one_mul] at hsum
      linear_combination hsum
    have hφ := normLeMax oneLeExpExp
    rw [hValueEqZero_43, mul_div_assoc, norm_mul, zpow_natCast, norm_pow]
    calc ‖t‖ ^ N * ‖φ‖ ≤ 1 * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ht1Impl.le) (norm_nonneg _)
      _ ≤ G t := by rw [one_mul]; exact hφ
  obtain ⟨ε₀, hε₀, hNeInProof⟩ := derivationNeZero_2 hc hc0
  have hiso := EventuallyIffExistsMemDisjointTheory.valueNeZero_73 one_pos (differentiableOnDerivation hc)
    ⟨ε₀, hε₀, hNeInProof⟩
  set S : Set ℂ := {t | t = 0 ∨ derivationInProof_2 c t = 0}
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S := by
    intro s hs
    obtain ⟨ε, hε, h⟩ := hiso s hs
    by_cases hs0 : s = 0
    · refine ⟨ε, hε, fun t ht htsImpl => ?_⟩
      rintro (h0 | h0)
      · exact htsImpl (h0.trans hs0.symm)
      · exact h t ht htsImpl h0
    · refine ⟨min ε ‖s‖, lt_min hε (norm_pos_iff.mpr hs0), fun t ht htsImpl => ?_⟩
      have ht1Impl : t ∈ ball s ε := ball_subset_ball (min_le_left _ _) ht
      have ht2Impl : dist t s < ‖s‖ := lt_of_lt_of_le ht (min_le_right _ _)
      rintro (h0 | h0)
      · rw [h0, dist_zero_left] at ht2Impl
        exact lt_irrefl _ ht2Impl
      · exact h t ht1Impl htsImpl h0
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub : ball (0 : ℂ) 1 \ S ⊆ ball 0 1 \ {0} := fun t ht => ⟨ht.1, fun h0 => ht.2 (Or.inl h0)⟩
  have hψ : DifferentiableOn ℂ (fun t => derivationInProof_2 y t / derivationInProof_2 c t) (ball 0 1 \ S) :=
    ((differentiableOnDerivation hy).mono hsub).div ((differentiableOnDerivation hc).mono hsub)
      fun t ht h0 => ht.2 (Or.inr h0)
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s →
      ‖derivationInProof_2 y t / derivationInProof_2 c t‖ ≤ C := by
    rintro s ⟨hs, -⟩
    by_cases hs0 : s = 0
    · subst hs0
      exact derivationLeC hy hc hc0 hyc
    have boundedDegree_140 : s ∈ ball (0 : ℂ) 1 \ {0} := ⟨hs, hs0⟩
    have hCoeffMemSubring : ContinuousAt G s := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
      exact (((differentiableOnDerivation (p.coeff i).2).differentiableAt
        (hopen.mem_nhds boundedDegree_140)).continuousAt).norm
    obtain ⟨δ, hδ, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (hCoeffMemSubring.eventually (gt_mem_nhds (lt_add_one (G s))))
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
    refine ⟨min δ (min ‖s‖ (1 - ‖s‖)), lt_min hδ (lt_min (norm_pos_iff.mpr hs0) (by linarith)),
      G s + 1, fun t ht _ => ?_⟩
    have hNormLtSum : dist t s < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have htsImpl : dist t s < min ‖s‖ (1 - ‖s‖) := lt_of_lt_of_le ht (min_le_right _ _)
    have hDistEqLtOfLtOfLe_2 : dist t s < ‖s‖ := lt_of_lt_of_le htsImpl (min_le_left _ _)
    have cmpCon : dist t s < 1 - ‖s‖ := lt_of_lt_of_le htsImpl (min_le_right _ _)
    have ht0Impl : t ≠ 0 := by
      rintro rfl
      rw [dist_zero_left] at hDistEqLtOfLtOfLe_2
      exact lt_irrefl _ hDistEqLtOfLtOfLe_2
    have ht1Impl : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t s
      rw [dist_eq_norm] at cmpCon
      linarith [norm_sub_rev t s]
    exact (hbound t ht0Impl ht1Impl).trans (hGδ hNormLtSum).le
  obtain ⟨g, hg, hZModIdentity_11⟩ := EventuallyIffExistsMemDisjointTheory.differentiableOnIdentity_4 hS hψ hb
  obtain ⟨P, hP, -, boundedDegree_141⟩ := derivationIdentity_50 hg
  have hD : c * P - y = 0 := by
    refine yEqZero_22 (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hc hP) hy)
      (lt_min hε₀ one_pos) fun t ht0Impl ht => ?_
    have hLtOfLeOfLtIdentity : ‖t‖ < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht1Impl : ‖t‖ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hct := hNeInProof t ht0Impl hLtOfLeOfLtIdentity
    have htS : t ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.mpr ht1Impl, by
      rintro (h | h)
      exacts [ht0Impl h, hct h]⟩
    have hE := map_sub (polynomialMvPolynomial_19 t ht0Impl ht1Impl) ((⟨c, hc⟩ : subalgebraInProof_44) * ⟨P, hP⟩) ⟨y, hy⟩
    rw [map_mul] at hE
    simp only [derivationIdentity_14] at hE
    rw [show c * P - y = (((⟨c, hc⟩ : subalgebraInProof_44) * ⟨P, hP⟩ - ⟨y, hy⟩ : subalgebraInProof_44) : ℂ⸨X⸩) from rfl,
      hE, boundedDegree_141 t ht0Impl ht1Impl, hZModIdentity_11 t htS, mul_div_cancel₀ _ hct, sub_self]
  have hPf : P = HahnSeries.single (N : ℤ) 1 * f := by
    apply mul_left_cancel₀ hc0
    rw [sub_eq_zero.mp hD]
    ring
  have hfP : f = HahnSeries.single (-(N : ℤ)) 1 * P := by
    rw [hPf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [hfP]
  exact Subalgebra.mul_mem _ (hahnSeriesMemSubalgebra_2 _ _) hP

end Arithmetic.MilnorWood.DiscFormComparison.MetricBallTheory.SubalgebraIsIntegralCondition.DistZeroLeftSingleZeroOneTheory
