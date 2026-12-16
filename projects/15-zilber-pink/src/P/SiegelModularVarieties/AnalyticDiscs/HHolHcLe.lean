import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition

set_option autoImplicit false

open Complex Filter Topology Metric Function Function.Periodic Matrix
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym submoduleInProof_11 HsInProof)

namespace SiegelModularVarieties.GaloisOrbitLemmas

local notation "I∞" => comap Complex.im atTop

theorem tendstoPos (h : ℝ) (hh : 0 < h) (w : ℂ → ℂ) (periodicInProof_7 : Periodic w h)
    (differentiableAtInProof_35 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ w u) (hValuePos_52 : ∀ u : ℂ, 0 < u.im → 0 < (w u).im)
    (hValueEqZero_61 : ∀ u : ℂ, u.im ≤ 0 → w u = 0) : ∃ L : ℂ, 0 < L.im ∧ Tendsto w I∞ (𝓝 L) := by
  have hNeInProof : ∀ u : ℂ, w u + I ≠ 0 := fun u => by
    by_cases hu : 0 < u.im
    · intro h0
      have := hValuePos_52 u hu
      have h1 : (w u + I).im = 0 := by rw [h0]; simp
      simp at h1; linarith
    · rw [hValueEqZero_61 u (not_lt.1 hu)]; simp
  set c : ℂ → ℂ := fun u => (w u - I) / (w u + I) with hc
  have hPeriodicIdentity_7 : Periodic c h := fun u => by simp only [hc, periodicInProof_7 u]
  have hNormIdentity_60 : ∀ u : ℂ, 0 < u.im → ‖c u‖ < 1 := fun u hu => by
    have himImpl := hValuePos_52 u hu
    rw [hc, norm_div, div_lt_one (norm_pos_iff.2 (hNeInProof u))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, I_re, I_im]
    nlinarith
  have hc_le : ∀ u : ℂ, ‖c u‖ ≤ 1 := fun u => by
    by_cases hu : 0 < u.im
    · exact (hNormIdentity_60 u hu).le
    · simp [hc, hValueEqZero_61 u (not_lt.1 hu)]
  have hDifferentiableAtIdentity_16 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ c u := fun u hu =>
    ((differentiableAtInProof_35 u hu).sub_const I).div ((differentiableAtInProof_35 u hu).add_const I) (hNeInProof u)
  have h_hol : ∀ᶠ z in I∞, DifferentiableAt ℂ c z := by
    have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
    exact this.mono fun z hz => hDifferentiableAtIdentity_16 z hz
  have h_bd : BoundedAtFilter I∞ c := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)
    simpa using hc_le u
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  set G := cuspFunction h c with hG
  have hG0Impl : DifferentiableAt ℂ G 0 := differentiableAt_cuspFunction_zero hh hPeriodicIdentity_7 h_hol h_bd
  have hlim : Tendsto c I∞ (𝓝 (G 0)) := tendsto_at_I_inf hh hPeriodicIdentity_7 h_hol h_bd
  have hGLeMul_2 : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam h q).im ∧ G q = c (invQParam h q) := by
    intro q hq hq0Impl
    have hq1Impl : ‖q‖ < 1 := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [im_invQParam]
      have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq0Impl) hq1Impl
      have h2 : 0 < 2 * Real.pi := by positivity
      have : -h / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
      nlinarith
    · rw [hG, cuspFunction_eq_of_nonzero _ _ hq0Impl]
  have hDifferentiableOnIdentity_4 : DifferentiableOn ℂ G (ball 0 1) := fun q hq => by
    by_cases hq0Impl : q = 0
    · subst hq0Impl; exact hG0Impl.differentiableWithinAt
    · obtain ⟨himImpl, -⟩ := hGLeMul_2 q hq hq0Impl
      have := differentiableAt_cuspFunction hh.ne' hPeriodicIdentity_7 (hDifferentiableAtIdentity_16 _ himImpl)
      rw [qParam_right_inv hh.ne' hq0Impl] at this
      exact this.differentiableWithinAt
  have hNormEqBy_28 : ‖G 0‖ < 1 := by
    have hle : ‖G 0‖ ≤ 1 := by
      have := hlim.norm
      exact le_of_tendsto this (Eventually.of_forall fun u => hc_le u)
    by_contra hnot
    have h1 : ‖G 0‖ = 1 := le_antisymm hle (not_lt.1 hnot)
    have hmax : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun q hq => by
      show ‖G q‖ ≤ ‖G 0‖
      rw [h1]
      by_cases hq0Impl : q = 0
      · rw [hq0Impl, h1]
      · obtain ⟨himImpl, he⟩ := hGLeMul_2 q hq hq0Impl; rw [he]; exact (hNormIdentity_60 _ himImpl).le
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball hDifferentiableOnIdentity_4 (mem_ball_self one_pos) hmax
    have hq : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp [mem_ball]; norm_num
    obtain ⟨himImpl, he⟩ := hGLeMul_2 _ hq (by norm_num)
    have := heq hq
    simp only [Function.const_apply] at this
    have h2 := hNormIdentity_60 _ himImpl
    rw [← he, this, h1] at h2
    exact lt_irrefl _ h2
  have hLeTransIdentity_5 : (1 : ℂ) - G 0 ≠ 0 := fun h0 => by
    have : G 0 = 1 := by linear_combination -h0
    rw [this, norm_one] at hNormEqBy_28; exact lt_irrefl _ hNormEqBy_28
  refine ⟨I * ((1 + G 0) / (1 - G 0)), ?_, ?_⟩
  ·
    have hns : 0 < Complex.normSq (1 - G 0) := Complex.normSq_pos.2 hLeTransIdentity_5
    have hsq : Complex.normSq (G 0) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (G 0)]
    have key : (I * ((1 + G 0) / (1 - G 0))).im = (1 - Complex.normSq (G 0)) / Complex.normSq (1 - G 0) := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re, ← add_div]
      congr 1
      simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, Complex.normSq_apply]
      ring
    rw [key]
    exact div_pos (sub_pos.2 hsq) hns
  · have logHeightLeFinrank : ∀ᶠ u in I∞, w u = I * ((1 + c u) / (1 - c u)) := by
      have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
      refine this.mono fun u hu => ?_
      have h2 : (1 : ℂ) - c u ≠ 0 := fun h0 => by
        have : c u = 1 := by linear_combination -h0
        have := hNormIdentity_60 u hu; rw [‹c u = 1›, norm_one] at this; exact lt_irrefl _ this
      rw [← mul_div_assoc, eq_div_iff h2, hc]
      field_simp [hNeInProof u]
      ring
    refine Tendsto.congr' (EventuallyEq.symm logHeightLeFinrank) ?_
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.add hlim).div (tendsto_const_nhds.sub hlim) hLeTransIdentity_5)


def matrixInProof_741 {g : ℕ} (k l : Fin g) : matrixInProof_34 g :=
  if h : k ≤ l then ⟨(k, l), h⟩ else ⟨(l, k), le_of_not_ge h⟩

theorem symEqMatrix {g : ℕ} (x : submoduleInProof_9 g) (k l : Fin g) : sym x k l = x (matrixInProof_741 k l) := by
  unfold sym matrixInProof_741; simp only [Matrix.of_apply]; split_ifs <;> rfl

theorem symIdentity_58 {g : ℕ} (x : submoduleInProof_9 g) (k l : Fin g) : sym x k l = sym x l k := by
  rw [symEqMatrix, symEqMatrix]
  unfold matrixInProof_741
  by_cases h1 : k ≤ l <;> by_cases h2 : l ≤ k
  · have : k = l := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

def symInProof_4 {g : ℕ} (a b : Fin g → ℝ) (x : submoduleInProof_9 g) : ℂ := ∑ k, ∑ l, ((a k * b l : ℝ) : ℂ) * sym x k l

theorem symIdentity_59 {g : ℕ} (a b : Fin g → ℝ) (x : submoduleInProof_9 g) :
    symInProof_4 (a + b) (a + b) x = symInProof_4 a a x + symInProof_4 b b x + 2 * symInProof_4 a b x := by
  have hs : symInProof_4 b a x = symInProof_4 a b x := by
    unfold symInProof_4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [symIdentity_58 x l k]; push_cast; ring
  have e : symInProof_4 (a + b) (a + b) x = symInProof_4 a a x + symInProof_4 a b x + symInProof_4 b a x + symInProof_4 b b x := by
    unfold symInProof_4
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [e, hs]; ring

theorem symIdentity_52 {g : ℕ} (x : submoduleInProof_9 g) (i j : Fin g) :
    symInProof_4 (Pi.single i 1) (Pi.single j 1) x = sym x i j := by
  unfold symInProof_4
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem symIdentity_73 {g : ℕ} (x : submoduleInProof_9 g) (p : matrixInProof_34 g) :
    x p = (symInProof_4 (Pi.single p.1.1 1 + Pi.single p.1.2 1) (Pi.single p.1.1 1 + Pi.single p.1.2 1) x -
      symInProof_4 (Pi.single p.1.1 1) (Pi.single p.1.1 1) x - symInProof_4 (Pi.single p.1.2 1) (Pi.single p.1.2 1) x) / 2 := by
  rw [symIdentity_59, symIdentity_52 x p.1.1 p.1.2]
  have : x p = sym x p.1.1 p.1.2 := by
    rw [symEqMatrix]; unfold matrixInProof_741; rw [dif_pos p.2]
  rw [this]; ring

theorem symEqStar {g : ℕ} (x : submoduleInProof_9 g) (v : Fin g → ℝ) :
    (symInProof_4 v v x).im = star v ⬝ᵥ ((sym x).map im *ᵥ v) := by
  unfold symInProof_4
  simp only [Complex.im_sum, star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.im_ofReal_mul]; ring

theorem symPos {g : ℕ} (x : submoduleInProof_9 g) (hx : x ∈ submoduleInProof_11 g) (v : Fin g → ℝ) (hvImpl : v ≠ 0) : 0 < (symInProof_4 v v x).im := by
  rw [symEqStar]; exact (Matrix.posDef_iff_dotProduct_mulVec.1 hx.2).2 hvImpl

theorem continuousGtSym_2 {g : ℕ} (v : Fin g → ℝ) : Continuous (fun x : submoduleInProof_9 g => symInProof_4 v v x) := by
  simp only [symInProof_4, symEqMatrix]
  fun_prop

theorem valueNeZero_507 {g : ℕ} (i j : Fin g) : (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin g → ℝ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 i
  by_cases hij : j = i
  · subst hij; norm_num at h1
  · norm_num [Pi.single_apply, hij, Ne.symm hij] at h1

theorem addPos_14 {m : ℕ} (hm : 0 < m) (e : ℝ) (he : e = Real.exp (-2 * Real.pi * 1 / m)) :
    0 < 1 - e ∧ 1 ≤ (1 + e) / (1 - e) ∧ (1 + e) / (1 - e) ≤ 4 * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set a : ℝ := 2 * Real.pi / m with ha
  have ha0 : 0 < a := by positivity
  have hSingleIdentityDivisibility : e = Real.exp (-a) := by rw [he, ha]; congr 1; ring
  have he0 : 0 < e := by rw [hSingleIdentityDivisibility]; exact Real.exp_pos _
  have he1 : e < 1 := by
    have h := Real.exp_lt_exp.2 (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    rw [hSingleIdentityDivisibility]; exact h
  have hAddEqBy_11 : e * (1 + a) ≤ 1 := by
    have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    rw [hSingleIdentityDivisibility]; nlinarith [Real.exp_pos (-a)]
  have charZeroSubEqZero : a * m = 2 * Real.pi := by rw [ha]; field_simp
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    by_cases finsuppSingle_53 : e ≤ 1 / 2
    · nlinarith
    · have h3 : e * m + 2 * Real.pi * e ≤ m := by nlinarith [hAddEqBy_11, charZeroSubEqZero, hm0]
      push_neg at finsuppSingle_53
      nlinarith


theorem mapsToIdentity : AnalyticOnNhdMapsToCondition_5 := by
  intro hmapsInProof hmapsInProof_2 g m β hβ hmaps hm hper
  have hh : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let β' : ℂ → submoduleInProof_9 g := fun u => if 0 < u.im then β u else 0
  have hIfPosIdentity_3 : ∀ u : ℂ, 0 < u.im → β' u = β u := fun u hu => if_pos hu
  have hIfNegIdentity_2 : ∀ u : ℂ, u.im ≤ 0 → β' u = 0 := fun u hu => if_neg (not_lt.2 hu)
  have hLogEmbeddingIdentity : Periodic β' (m : ℝ) := fun u => by
    have e : ((m : ℝ) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
    by_cases hu : 0 < u.im
    · have hu' : 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      rw [hIfPosIdentity_3 _ hu', hIfPosIdentity_3 _ hu, e]; exact hper u hu
    · have hu' : ¬ 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      simp only [β', if_neg hu, if_neg hu']
  have hSqrtBound_3 : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ β' u := fun u hu => by
    have logHeightLeFinrank : β' =ᶠ[𝓝 u] β := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hu] with z hz
      exact hIfPosIdentity_3 z hz
    exact ((hβ u hu).differentiableAt).congr_of_eventuallyEq logHeightLeFinrank
  have hw : ∀ v : Fin g → ℝ, v ≠ 0 → ∃ L : ℂ, 0 < L.im ∧ Tendsto (fun u => symInProof_4 v v (β' u)) I∞ (𝓝 L) :=
    fun v hvImpl => tendstoPos (m : ℝ) hh _ (fun u => by simp only [hLogEmbeddingIdentity u])
      (fun u hu => by
        have hd := hSqrtBound_3 u hu
        have e : (fun u => symInProof_4 v v (β' u)) =
            fun u => ∑ k : Fin g, ∑ l : Fin g, ((v k * v l : ℝ) : ℂ) * β' u (matrixInProof_741 k l) := by
          funext u; simp only [symInProof_4, symEqMatrix]
        rw [e]
        first
        | (apply DifferentiableAt.sum; intro k _; apply DifferentiableAt.sum; intro l _
           exact (differentiableAt_pi.1 hd _).const_mul _)
        | fun_prop)
      (fun u hu => by rw [hIfPosIdentity_3 u hu]; exact symPos _ (hmaps hu) v hvImpl)
      (fun u hu => by rw [hIfNegIdentity_2 u hu]; simp [symInProof_4, symEqMatrix])
  have hcoord : ∀ p : matrixInProof_34 g, ∃ ℓ : ℂ, Tendsto (fun u => β' u p) I∞ (𝓝 ℓ) := fun p => by
    obtain ⟨L1, -, h1⟩ := hw _ (valueNeZero_507 p.1.1 p.1.2)
    obtain ⟨L2, -, h2⟩ := hw (Pi.single p.1.1 1) (by simp)
    obtain ⟨SubmoduleFinrankCondition, -, h3⟩ := hw (Pi.single p.1.2 1) (by simp)
    refine ⟨(L1 - L2 - SubmoduleFinrankCondition) / 2, ?_⟩
    have e : (fun u => β' u p) = fun u => (symInProof_4 (Pi.single p.1.1 1 + Pi.single p.1.2 1)
        (Pi.single p.1.1 1 + Pi.single p.1.2 1) (β' u) - symInProof_4 (Pi.single p.1.1 1) (Pi.single p.1.1 1) (β' u) -
        symInProof_4 (Pi.single p.1.2 1) (Pi.single p.1.2 1) (β' u)) / 2 := funext fun u => symIdentity_73 (β' u) p
    rw [e]; exact ((h1.sub h2).sub h3).div_const 2
  choose ℓ hℓ using hcoord
  have hbT : Tendsto β' I∞ (𝓝 ℓ) := tendsto_pi_nhds.2 hℓ
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  have hSubmoduleEqBy_50 : ℓ ∈ submoduleInProof_11 g := by
    refine ⟨Matrix.IsSymm.ext fun i j => symIdentity_58 ℓ j i, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ⦃x⦄ hx => ?_⟩⟩
    · exact Matrix.IsHermitian.ext fun i j => by simp [symIdentity_58 ℓ i j]
    · obtain ⟨L, hL, hT⟩ := hw x hx
      have hT' : Tendsto (fun u => symInProof_4 x x (β' u)) I∞ (𝓝 (symInProof_4 x x ℓ)) :=
        ((continuousGtSym_2 x).tendsto ℓ).comp hbT
      have := tendsto_nhds_unique hT' hT
      rw [← symEqStar, this]; exact hL
  have subfieldInProof_129 : subfieldInProof_3 β ℓ := by
    refine ⟨hSubmoduleEqBy_50, ?_⟩
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop I∞ := by
      rw [tendsto_comap_iff]
      have : (Complex.im ∘ fun y : ℝ => (y : ℂ) * I) = id := funext fun y => by simp
      rw [this]; exact tendsto_id
    refine (hbT.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply]
    rw [hIfPosIdentity_3 _ (by simpa using hy)]
  have hSpanIdentity_2 : ∀ p : matrixInProof_34 g, Periodic (fun u => β' u p) (m : ℝ) := fun p u => congrFun (hLogEmbeddingIdentity u) p
  have logHeightLeFinrank : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
  have t2SpaceInProof_4 : ∀ p : matrixInProof_34 g, ∀ᶠ z in I∞, DifferentiableAt ℂ (fun u => β' u p) z := fun p =>
    logHeightLeFinrank.mono fun z hz => differentiableAt_pi.1 (hSqrtBound_3 z hz) p
  have hbdImpl : ∀ p : matrixInProof_34 g, BoundedAtFilter I∞ (fun u => β' u p) := fun p => (hℓ p).isBigO_one ℝ
  set F : ℂ → submoduleInProof_9 g := fun q p => cuspFunction (m : ℝ) (fun u => β' u p) q with hArgIdentity
  have hF0 : F 0 = ℓ := funext fun p =>
    tendsto_nhds_unique (tendsto_at_I_inf hh (hSpanIdentity_2 p) (t2SpaceInProof_4 p) (hbdImpl p)) (hℓ p)
  have hinv : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam (m : ℝ) q).im := fun q hq hq0Impl => by
    have hq1Impl : ‖q‖ < 1 := by simpa using hq
    rw [im_invQParam]
    have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq0Impl) hq1Impl
    have h2 : 0 < 2 * Real.pi := by positivity
    have : -(m : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
    nlinarith
  have hDifferentiableAtEqDifferentiable_3 : DifferentiableOn ℂ F (ball 0 1) := by
    refine differentiableOn_pi.2 fun p q hq => ?_
    by_cases hq0Impl : q = 0
    · subst hq0Impl
      exact (differentiableAt_cuspFunction_zero hh (hSpanIdentity_2 p) (t2SpaceInProof_4 p) (hbdImpl p)).differentiableWithinAt
    · have := differentiableAt_cuspFunction hh.ne' (hSpanIdentity_2 p) (differentiableAt_pi.1 (hSqrtBound_3 _ (hinv q hq hq0Impl)) p)
      rw [qParam_right_inv hh.ne' hq0Impl] at this
      exact this.differentiableWithinAt
  have hMapsToIdentity : Set.MapsTo F (ball 0 1) (submoduleInProof_11 g) := fun q hq => by
    by_cases hq0Impl : q = 0
    · rw [hq0Impl, hF0]; exact hSubmoduleEqBy_50
    · have e : F q = β (invQParam (m : ℝ) q) := by
        funext p
        show cuspFunction (m : ℝ) (fun u => β' u p) q = _
        rw [cuspFunction_eq_of_nonzero _ _ hq0Impl, hIfPosIdentity_3 _ (hinv q hq hq0Impl)]
      rw [e]; exact hmaps (hinv q hq hq0Impl)
  set t : ℂ := qParam (m : ℝ) I with ht
  have subIff_4 : ‖t‖ = Real.exp (-2 * Real.pi * 1 / m) := by rw [ht, norm_qParam]; simp
  have htbImpl : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact norm_qParam_lt_one hh (by simp)
  have hFtImpl : F t = β I := by
    funext p
    show cuspFunction (m : ℝ) (fun u => β' u p) (qParam (m : ℝ) I) = _
    rw [eq_cuspFunction hh.ne' (hSpanIdentity_2 p) I, hIfPosIdentity_3 I (by simp)]
  have hok : (⟨0, 1, F⟩ : AnalyticOnNhdBallMapsToKroneckerData g).subalgebraSubring := ⟨one_pos, hDifferentiableAtEqDifferentiable_3.analyticOnNhd isOpen_ball, hMapsToIdentity⟩
  have hE := hmapsInProof g ⟨0, 1, F⟩ hok t htbImpl
  dsimp only at hE
  simp only [sub_zero] at hE
  rw [hF0, hFtImpl, subIff_4] at hE
  obtain ⟨hK0, hK1, extInProof_14⟩ := addPos_14 hm _ rfl
  obtain ⟨C, -, hEqImpl⟩ := hmapsInProof_2 g
  have hsbImpl : sym ℓ ∈ pNeEval g := hSubmoduleEqBy_50
  have hsIImpl : sym (β I) ∈ pNeEval g := hmaps (show (0 : ℝ) < I.im by simp)
  obtain ⟨-, -, -, h4⟩ := hEqImpl (sym ℓ) hsbImpl
  obtain ⟨-, h5⟩ := h4 (sym (β I)) hsIImpl
  have hsymm := (h5 _ hK1 hE).1
  obtain ⟨-, -, -, h4Impl⟩ := hEqImpl (sym (β I)) hsIImpl
  obtain ⟨-, h5'⟩ := h4Impl (sym ℓ) hsbImpl
  have hfin := (h5' _ hK1 hsymm).2.1 _ extInProof_14
  refine ⟨ℓ, subfieldInProof_129, ?_⟩
  first | exact hfin | (convert hfin using 1; push_cast; ring)

end SiegelModularVarieties.GaloisOrbitLemmas
