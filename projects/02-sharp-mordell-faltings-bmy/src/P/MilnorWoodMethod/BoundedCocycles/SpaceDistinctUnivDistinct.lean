import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space detIdentity)

private lemma spaceDistinct {m : ℕ} {Y : ℂ → Space (m + 2)} (hMeromorphicAtGt : ∀ i, MeromorphicAt (fun s => Y s i) 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) :
    ∃ (n : ℤ) (V : ℂ → Space (m + 2)) (w : Space (m + 2)), (∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 w) ∧ ∃ i j, w i ≠ w j := by
  have hfin : ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 ≠ ⊤ := by
    intro i hi htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨s, hs, hs0⟩ := (htop.and hinj).exists
    exact hi (hs0.1 (hs.trans hs0.2.symm))
  obtain ⟨ord, hordeq⟩ : ∃ ord : Fin (m + 2) → ℤ,
      ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = ord i := by
    have hex : ∀ i, ∃ k : ℤ, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = k := by
      intro i
      by_cases hi : i = 0
      · exact ⟨0, fun h => (h hi).elim⟩
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfin i hi)
        exact ⟨k, fun _ => hk.symm⟩
    choose ord hordImpl using hex
    exact ⟨ord, hordImpl⟩
  have hNeInProof : (Finset.univ.erase (0 : Fin (m + 2))).Nonempty := ⟨1, by simp⟩
  obtain ⟨j₀, hMulLeAdd, hExistsMemEqInfOrd⟩ := Finset.exists_mem_eq_inf' hNeInProof ord
  have hminImpl : ∀ i, i ≠ 0 → ord j₀ ≤ ord i := fun i hi =>
    hExistsMemEqInfOrd ▸ Finset.inf'_le _ (by simp [hi])
  have hMemEraseDistinct_2 : j₀ ≠ 0 := (Finset.mem_erase.mp hMulLeAdd).1
  have hlim : ∀ i, ∃ wi : ℂ, Tendsto (fun s => s ^ (-ord j₀) * Y s i) (𝓝[≠] 0) (𝓝 wi) ∧
      (i = 0 → wi = 0) ∧ (i = j₀ → wi ≠ 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨0, ?_, fun _ => rfl, fun h => (hMemEraseDistinct_2 h.symm).elim⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hinj] with s hs
      simp [hs.2]
    · obtain ⟨g, hg, hg0, hgeqImpl⟩ := (meromorphicOrderAt_eq_int_iff (hMeromorphicAtGt i)).mp (hordeq i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (hminImpl i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => (hi h).elim, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hgeqImpl, self_mem_nhdsWithin] with s hs hs0
        have hs0Impl : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hs0Impl, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
  choose w hw using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * Y s i, w, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (hw i).1, j₀, 0, ?_⟩
  · show Y s i = s ^ ord j₀ * (s ^ (-ord j₀) * Y s i)
    rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]
  · rw [(hw 0).2.1 rfl]
    exact (hw j₀).2.2 rfl

private lemma aEqN_2 {m : ℕ} {Y V : ℂ → Space m} {w : Space m} {n : ℤ} {a : ℝ}
    (hPowIdentity_50 : ∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 w)) (hw : w ≠ 0)
    (h : LogCondition_2 Y (fun y => Real.log (detIdentity y)) a) : a = n := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous (fun v : Space m => detIdentity v) := by
    unfold detIdentity
    fun_prop
  have hpos : 0 < detIdentity w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi' : w i ≠ 0 := hi
    unfold detIdentity
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => detIdentity (V s)) (𝓝[≠] 0) (𝓝 (detIdentity w)) := (hcont.tendsto w).comp hV
  have differentiableOnEqExp : Tendsto (fun s => Real.log (detIdentity (V s))) (𝓝[≠] 0) (𝓝 (Real.log (detIdentity w))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  have hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < detIdentity (V s) ∧
      |Real.log (detIdentity (V s))| ≤ |Real.log (detIdentity w)| + 1 := by
    refine (hN.eventually (lt_mem_nhds hpos)).and ?_
    filter_upwards [differentiableOnEqExp.eventually (Metric.closedBall_mem_nhds _ one_pos)] with s hs
    rw [Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (Real.log (detIdentity (V s))) (Real.log (detIdentity w))]
  have hidImpl : ∀ s ≠ (0 : ℂ), 0 < detIdentity (V s) → Real.log (detIdentity (Y s)) - a * Real.log (‖s‖ ^ 2) =
      2 * (n - a) * Real.log ‖s‖ + Real.log (detIdentity (V s)) := by
    intro s hs hVs
    have hContDiffEqContDiffId : detIdentity (Y s) = (‖s‖ ^ n) ^ 2 * detIdentity (V s) := by
      unfold detIdentity
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hPowIdentity_50 s hs i, norm_mul, norm_zpow, mul_pow]
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [hContDiffEqContDiffId, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hbot : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  by_contra hNeInProof
  have hna : 0 < |(n : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hNeInProof))
  have hlt : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      Real.log ‖s‖ < -((c + |Real.log (detIdentity w)| + 1) / (2 * |(n : ℝ) - a|)) - 1 :=
    hbot.eventually (eventually_lt_atBot _)
  obtain ⟨s, hs0, ⟨hENNRealIdentity_2, hVK⟩, hcs, hls⟩ := (eventually_mem_nhdsWithin.and (hK.and (hc.and hlt))).exists
  have hs0Impl : s ≠ 0 := hs0
  have hcs' : |Real.log (detIdentity (Y s)) - a * Real.log (‖s‖ ^ 2)| ≤ c := hcs
  rw [hidImpl s hs0Impl hENNRealIdentity_2] at hcs'
  have h1 : |2 * ((n : ℝ) - a) * Real.log ‖s‖| ≤ c + |Real.log (detIdentity w)| + 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hcs'
    obtain ⟨h3, h4⟩ := abs_le.mp hVK
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_two] at h1
  have h2 : |Real.log ‖s‖| ≤ (c + |Real.log (detIdentity w)| + 1) / (2 * |(n : ℝ) - a|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [neg_abs_le (Real.log ‖s‖)]

private lemma univDistinct_4 {m : ℕ} {w : Space m} (hw : ∃ i j, w i ≠ w j) :
    ∃ (S : Finset (Fin m)) (φ : ℝ), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ᶠ v in 𝓝 w, SubmoduleLiftCondition S v φ := by
  obtain ⟨i, j, hij⟩ := hw
  set φ := Complex.arg (w j - w i)
  set h : Fin m → ℝ := fun k => (Complex.exp (-φ * Complex.I) * w k).re
  have hNeInProof : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set μ := Finset.univ.inf' hNeInProof h
  have hμ : ∀ k, μ ≤ h k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hji : h i < h j := by
    have hz : Complex.exp (-φ * Complex.I) * (w j - w i) = (‖w j - w i‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w j - w i)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp [φ]
    have hreImpl := congrArg Complex.re hz
    simp only [mul_sub, Complex.sub_re, Complex.ofReal_re] at hreImpl
    have : 0 < ‖w j - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hij))
    simp only [h]
    linarith
  refine ⟨Finset.univ.filter fun k => h k = μ, φ, ?_, ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' hNeInProof h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  · intro hS
    have hj : j ∈ Finset.univ.filter fun k => h k = μ := by
      rw [hS]
      exact Finset.mem_univ j
    have hLtSuccIffIdentity_4 : h j = μ := (Finset.mem_filter.mp hj).2
    linarith [hμ i]
  · have hallImpl : ∀ k l, ∀ᶠ v in 𝓝 w, k ∈ Finset.univ.filter (fun k => h k = μ) →
        l ∉ Finset.univ.filter (fun k => h k = μ) → 0 < (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
      intro k l
      by_cases hk : k ∈ Finset.univ.filter (fun k => h k = μ)
      · by_cases hl : l ∈ Finset.univ.filter (fun k => h k = μ)
        · exact Eventually.of_forall fun _ _ hl' => absurd hl hl'
        · have hMemFilterIdentity_5 : h k = μ := (Finset.mem_filter.mp hk).2
          have hMemFilterDistinct : h l ≠ μ := fun e => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
          have hpos : 0 < (Complex.exp (-φ * Complex.I) * (w l - w k)).re := by
            have := lt_of_le_of_ne (hμ l) (Ne.symm hMemFilterDistinct)
            simp only [h] at hMemFilterIdentity_5 this
            rw [mul_sub, Complex.sub_re]
            linarith
          have hcont : Continuous fun v : Space m => (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
            fun_prop
          exact (hcont.tendsto w |>.eventually_const_lt hpos).mono fun v hvImpl _ _ => hvImpl
      · exact Eventually.of_forall fun _ hk' => absurd hk' hk
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (hallImpl k)] with v hvImpl
    exact fun k hk l hl => hvImpl k l hk hl

private lemma circleMapGt {m : ℕ} {S : Finset (Fin m)} {v : Space m} {φ r θ : ℝ} (n : ℤ) (hr : 0 < r)
    (h : SubmoduleLiftCondition S v φ) : SubmoduleLiftCondition S (fun i => circleMap 0 r θ ^ n * v i) (φ + n * θ) := by
  intro i hi j hj
  have he : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ n =
      Complex.exp (-φ * Complex.I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) *
      (circleMap 0 r θ ^ n * v j - circleMap 0 r θ ^ n * v i) =
      ((r ^ n : ℝ) : ℂ) * (Complex.exp (-φ * Complex.I) * (v j - v i)) := by
    rw [← he, circleMap, zero_add, mul_zpow, Complex.ofReal_zpow]
    ring
  rw [key, Complex.re_ofReal_mul]
  exact mul_pos (zpow_pos hr n) (h i hi j hj)

private lemma addIdentity_1134 {E T : Type} (c : T → T → ℝ) (b : E × ℝ → T)
    (h : ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1) (e : E) (φ : ℝ) (t : T) (n : ℤ) :
    c t (b (e, φ + 2 * Real.pi * n)) = c t (b (e, φ)) + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h e (φ + 2 * Real.pi * k) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * ((k : ℝ) + 1) = φ + 2 * Real.pi * k + 2 * Real.pi by ring, h1, ih]
    ring
  | pred k ih =>
    have h1 := h e (φ + 2 * Real.pi * (-(k : ℝ) - 1)) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi = φ + 2 * Real.pi * -(k : ℝ) by ring, ih] at h1
    linarith

private lemma topologicalSpaceDiscreteTopologyEq {X T : Type} [TopologicalSpace X] (b : X → T) (p : ℝ → X) {l : ℝ} (hl : 0 ≤ l)
    (hp : ContinuousOn p (Icc 0 l)) (h : ∀ θ ∈ Icc 0 l, ∀ᶠ x in 𝓝 (p θ), b x = b (p θ)) : b (p l) = b (p 0) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hc : ContinuousOn (b ∘ p) (Icc 0 l) := fun θ hθ => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hp θ hθ).tendsto.eventually (h θ hθ)
  exact isPreconnected_Icc.constant hc ⟨hl, le_rfl⟩ ⟨le_rfl, hl⟩

theorem spaceDistinctUnivDistinct : SpaceMeromorphicAtCondition := by
  intro d A Y a hMeromorphicAtGt hinj hordImpl
  obtain ⟨n, V, w, hPowIdentity_50, hV, i₀, j₀, hij⟩ := spaceDistinct hMeromorphicAtGt hinj
  have hw0 : w ≠ 0 := fun h => hij (by simp [h])
  have ha : a = n := aEqN_2 hPowIdentity_50 hV hw0 hordImpl
  obtain ⟨S, φ, hS, factInProof_2, iSupConstZero⟩ := univDistinct_4 ⟨i₀, j₀, hij⟩
  obtain ⟨b, hFix_4, hFix_5, hFix_3⟩ := A.fix S hS factInProof_2
  have logHeightLeFinrank : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ SubmoduleLiftCondition S (V s) φ :=
    (hinj.mono fun s h => h.1).and (hV.eventually iSupConstZero)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp logHeightLeFinrank)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr γ hγ hDist_13 g hg
  have hptImpl : ∀ θ ∈ Icc 0 (2 * Real.pi), Function.Injective (A.q (γ θ)) ∧
      SubmoduleLiftCondition S (A.q (γ θ)) (φ + n * θ) := by
    intro θ hθ
    have hs0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.1.ne'
    have hPolynomialIdentity_3 : dist (circleMap 0 r θ) 0 < ε := by
      rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    obtain ⟨h1, h2⟩ := hball hPolynomialIdentity_3 hs0
    have hY : Y (circleMap 0 r θ) = fun i => circleMap 0 r θ ^ n * V (circleMap 0 r θ) i :=
      funext (hPowIdentity_50 _ hs0)
    rw [hDist_13 θ hθ]
    refine ⟨h1, ?_⟩
    rw [hY]
    exact circleMapGt n hr.1 h2
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hend := topologicalSpaceDiscreteTopologyEq b (fun θ => (γ θ, φ + n * θ)) h2π
    (hγ.prodMk (by fun_prop : Continuous fun θ : ℝ => φ + n * θ).continuousOn)
    (fun θ hθ => hFix_4 _ (hptImpl θ hθ).1 (hptImpl θ hθ).2)
  simp only [mul_zero, add_zero, hg, hFix_5] at hend
  refine ⟨b (γ 0, φ + 2 * Real.pi * n), fun t => ?_⟩
  have dirInProof_13 := addIdentity_1134 A.c b hFix_3 (γ 0) φ t n
  rw [show φ + n * (2 * Real.pi) = φ + 2 * Real.pi * n by ring] at hend
  rw [hend, dirInProof_13, ha]
  ring

end Arithmetic.MilnorWood.Order
