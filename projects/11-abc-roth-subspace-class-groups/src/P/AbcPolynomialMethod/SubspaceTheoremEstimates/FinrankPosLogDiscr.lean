import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa3
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open _root_.NumberField Arithmetic

theorem xMemIdeal_4 {F : Type} [Field F] [NumberField F] {ι : Type}
    (W : ι → 𝓞 F) (hW : ∀ g, W g ≠ 0) (x : 𝓞 F)
    (h : ∀ v : FinitePlace F, ∃ g, v (x : F) ≤ v (W g : F)) :
    x ∈ Ideal.span (Set.range W) := by
  by_contra hx
  have hJImpl : (Ideal.span (Set.range W)).colon {x} ≠ ⊤ := by
    intro hJImpl
    apply hx
    have h1 : (1 : 𝓞 F) ∈ (Ideal.span (Set.range W)).colon {x} := hJImpl ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal _ hJImpl
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPmax (RingOfIntegers.not_isField F)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, hPmax.isPrime, hP0⟩
  obtain ⟨g, hg⟩ := h (FinitePlace.mk v)
  have hle : v.intValuation x ≤ v.intValuation (W g) := by
    rw [FinitePlace.mk_apply, FinitePlace.mk_apply, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, FinitePlace.norm_embedding_int,
          FinitePlace.norm_embedding_int,
      NNReal.coe_le_coe] at hg
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le.mp hg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.intValuation (W g) = WithZero.exp (-(n : ℤ)) :=
    ⟨_, v.intValuation_if_neg (hW g)⟩
  have hdx : v.asIdeal ^ n ∣ Ideal.span {x} :=
    (v.intValuation_le_pow_iff_dvd x n).mp (hle.trans hn.le)
  have distInProof_16 : v.asIdeal ^ n ∣ Ideal.span {W g} :=
    (v.intValuation_le_pow_iff_dvd (W g) n).mp hn.le
  have hAsIdealEqBy_2 : ¬ v.asIdeal ^ (n + 1) ∣ Ideal.span {W g} := by
    intro h'
    have h2 := (v.intValuation_le_pow_iff_dvd (W g) (n + 1)).mpr h'
    rw [hn, WithZero.exp_le_exp] at h2
    push_cast at h2
    omega
  obtain ⟨Q, hQ⟩ := distInProof_16
  have hQP : ¬ Q ≤ P := by
    intro hQP
    apply hAsIdealEqBy_2
    rw [hQ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hQP)
  obtain ⟨r, hLeTransIdentity_23, asIdealInProof_4⟩ := SetLike.not_le_iff_exists.mp hQP
  apply asIdealInProof_4
  apply hJP
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  have hdvd : Ideal.span {W g} ∣ Ideal.span {r * x} := by
    rw [hQ, ← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {r})]
    exact mul_dvd_mul hdx (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        hLeTransIdentity_23)))
  obtain ⟨c, hc⟩ := Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hdvd
  rw [hc]
  exact Ideal.mul_mem_right c _ (Ideal.subset_span ⟨g, rfl⟩)

private theorem valueNonneg_135 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (y : F) :
    0 ≤ w y := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_nonneg _

private theorem expBound_26 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) (w : InfinitePlace
    F) :
    w (a : F) ≤ Real.exp (modularFormCard.varLocalHeight a) := by
  unfold modularFormCard.varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  refine le_trans ?_ (le_max_right _ _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

private theorem tBound_14 {F : Type} [Field F] [NumberField F] (a : 𝓞 F) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp t) : modularFormCard.varLocalHeight a ≤ t := by
  have hh : house (a : F) ≤ Real.exp t := by
    unfold house
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  have h1 : (1 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  unfold modularFormCard.varLocalHeight
  rw [← Real.log_exp t]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h1 hh)

theorem finrankPosLogDiscr (hR : NumberFieldFinrankCondition_73) (hN :
    NumberFieldFinrankCondition_88) : NumberFieldFinrankCondition_58 := by
  intro d F _ _ hd ι _ _ V x hV hx hloc
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdm : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
    linarith
  have hS1 : 1 ≤ logDiscr_4 F d := by
    unfold logDiscr_4 kappa3
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have differentiableOnEqExp : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
    have expInProof_148 : (1 : ℝ) ≤ ((16 * (d + 1) ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 16 * (d + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    have := mul_le_mul expInProof_148 (show (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith) zero_le_one
      (by positivity)
    linarith
  have hUnfoldIdentity_3 : ∀ a : 𝓞 F, 0 ≤ modularFormCard.varLocalHeight a := fun a => Real.log_nonneg (le_max_left _ _)
  have hLogEqLogNonneg_18 : 0 ≤ Arithmetic.intLogHeight x := Real.log_nonneg (le_max_left _ _)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ∑ g, modularFormCard.varLocalHeight (V g) := ⟨_, rfl⟩
  have hL0Impl : 0 ≤ L := hLdef ▸ Finset.sum_nonneg fun g _ => hUnfoldIdentity_3 _
  obtain ⟨W, hWdef⟩ : ∃ W : ι → 𝓞 F, ∀ g, W g = ∏ g' ∈ Finset.univ.erase g, V g' := ⟨_, fun _ =>
      rfl⟩
  have hW : ∀ g, W g ≠ 0 := fun g => by
    rw [hWdef]
    exact Finset.prod_ne_zero_iff.mpr fun g' _ => hV g'
  have hVW : ∀ g, V g * W g = ∏ g', V g' := fun g => by
    rw [hWdef]
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ g)
  have hsizeInProof_2 : ∀ g (w : InfinitePlace F),
      w (W g : F) ≤ Real.exp (∑ g' ∈ Finset.univ.erase g, modularFormCard.varLocalHeight (V g')) := by
    intro g w
    rw [hWdef, RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun g' _ => valueNonneg_135 _ _) fun g' _ => expBound_26 (V g') w
  obtain ⟨B, hB⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (xMemIdeal_4 W hW (x : 𝓞 F) fun v => by
      obtain ⟨g, hg⟩ := hloc v
      exact ⟨g, by rw [hWdef]; exact hg⟩)
  obtain ⟨g₀⟩ : Nonempty ι := by
    by_contra hNeInProof
    rw [not_nonempty_iff] at hNeInProof
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hB
    exact hx (by exact_mod_cast hB.symm)
  have hred : ∀ g, ∃ θ : 𝓞 F, ∀ w : InfinitePlace F,
      w ((B g : F) - (θ : F) * (V g : F)) ≤ Real.exp (logDiscr_4 F d + modularFormCard.varLocalHeight (V g)) := by
    intro g
    obtain ⟨β, hβ⟩ := hR d F hd ((B g : F) / (V g : F))
    refine ⟨β, fun w => ?_⟩
    have coreInProof_97 : (V g : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hV g)
    have heq : (B g : F) - (β : F) * (V g : F) = (V g : F) * ((B g : F) / (V g : F) - (β : F)) := by
      field_simp <;> ring
    rw [heq, map_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul (expBound_26 (V g) w) (hβ w) (valueNonneg_135 _ _) (Real.exp_pos _).le
  choose θ hθ using hred
  obtain ⟨A, hA0Impl, hADistinct_2⟩ : ∃ A : ι → 𝓞 F,
      A g₀ = B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ ∧
      ∀ g, g ≠ g₀ → A g = B g - θ g * V g :=
    ⟨fun g => if g = g₀ then B g₀ + (∑ g' ∈ Finset.univ.erase g₀, θ g') * V g₀ else B g - θ g * V g,
      if_pos rfl, fun g hg => if_neg hg⟩
  have hsum : ∑ g, A g * W g = (x : 𝓞 F) := by
    rw [← hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀),
      ← Finset.add_sum_erase _ (fun g => B g * W g) (Finset.mem_univ g₀)]
    have h1 : ∑ g ∈ Finset.univ.erase g₀, A g * W g =
        ∑ g ∈ Finset.univ.erase g₀, (B g * W g - θ g * ∏ g', V g') :=
      Finset.sum_congr rfl fun g hg => by
        rw [hADistinct_2 g (Finset.ne_of_mem_erase hg), sub_mul, mul_assoc, hVW]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hA0Impl, add_mul, mul_assoc, hVW]
    ring
  have hFactorialBound : ∀ g, g ≠ g₀ → ∀ w : InfinitePlace F,
      w (A g : F) ≤ Real.exp (logDiscr_4 F d + modularFormCard.varLocalHeight (V g)) := by
    intro g hg w
    rw [hADistinct_2 g hg]
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul] using hθ g w
  have hExpBound_17 : ∀ w : InfinitePlace F, w (A g₀ : F) ≤ Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L +
      (Fintype.card ι : ℝ) + ((d : ℝ) - 1) * L) := by
    intro w
    let ψ : 𝓞 F →+* ℂ := w.embedding.comp (algebraMap (𝓞 F) F)
    have hψ : ∀ a : 𝓞 F, w (a : F) = ‖ψ a‖ := fun a => (InfinitePlace.norm_embedding_eq w _).symm
    have hsplit : A g₀ * W g₀ = (x : 𝓞 F) - ∑ g ∈ Finset.univ.erase g₀, A g * W g := by
      rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₀)]
      ring
    have hnorm : ‖ψ (A g₀)‖ * ‖ψ (W g₀)‖ ≤
        Real.exp (Arithmetic.intLogHeight x) + (Fintype.card ι : ℝ) * Real.exp (logDiscr_4 F d + L) := by
      rw [← norm_mul, ← map_mul, hsplit, map_sub, map_sum]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [map_intCast, Complex.norm_intCast]
        unfold Arithmetic.intLogHeight
        rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        exact le_max_right _ _
      · refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Real.exp (logDiscr_4 F d + L)) fun g hg => ?_).trans ?_
        · rw [map_mul, norm_mul, ← hψ, ← hψ]
          calc w (A g : F) * w (W g : F) ≤ Real.exp (logDiscr_4 F d + modularFormCard.varLocalHeight (V g)) *
                Real.exp (∑ g' ∈ Finset.univ.erase g, modularFormCard.varLocalHeight (V g')) :=
                mul_le_mul (hFactorialBound g (Finset.ne_of_mem_erase hg) w) (hsizeInProof_2 g w) (valueNonneg_135 _ _)
                  (Real.exp_pos _).le
            _ = Real.exp (logDiscr_4 F d + L) := by
                rw [← Real.exp_add, add_assoc,
                  Finset.add_sum_erase _ (fun g' => modularFormCard.varLocalHeight (V g')) (Finset.mem_univ g), hLdef]
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _)
              (Real.exp_pos _).le
    have finiteIndexInProof_27 : Real.exp (-(((d : ℝ) - 1) * L)) ≤ ‖ψ (W g₀)‖ := by
      have hByIdentity_338 : modularFormCard.varLocalHeight (W g₀) ≤ L := by
        refine (tBound_14 (W g₀) (Finset.sum_nonneg fun g _ => hUnfoldIdentity_3 _) (hsizeInProof_2
            g₀)).trans ?_
        rw [hLdef]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun g _ _ => hUnfoldIdentity_3 _
      have hpos : 0 < w (W g₀ : F) := InfinitePlace.pos_iff.mpr
          (RingOfIntegers.coe_ne_zero_iff.mpr (hW g₀))
      have h1 := (hN d F hd (W g₀)).2 (hW g₀) w
      rw [← hψ, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hByIdentity_338 hdm)) h1)
    have hExpBound_13 : Real.exp (Arithmetic.intLogHeight x) + (Fintype.card ι : ℝ) * Real.exp (logDiscr_4 F d + L) ≤
        Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) := by
      have e1 : Real.exp (Arithmetic.intLogHeight x) ≤ Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d +
          L) := Real.exp_le_exp.mpr (by linarith)
      have e2 : Real.exp (logDiscr_4 F d + L) ≤ Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L) :=
        Real.exp_le_exp.mpr (by linarith)
      have e3Impl : 1 + (Fintype.card ι : ℝ) ≤ Real.exp (Fintype.card ι : ℝ) := by
        linarith [Real.add_one_le_exp (Fintype.card ι : ℝ)]
      calc Real.exp (Arithmetic.intLogHeight x) + (Fintype.card ι : ℝ) * Real.exp (logDiscr_4 F d + L)
          ≤ Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L) + (Fintype.card ι : ℝ) * Real.exp (Arithmetic.intLogHeight x +
              logDiscr_4 F d + L) :=
            add_le_add e1 (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
        _ = Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L) * (1 + (Fintype.card ι : ℝ)) := by ring
        _ ≤ Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L) * Real.exp (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_left e3Impl (Real.exp_pos _).le
        _ = Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) := by rw [← Real.exp_add]
    have key : ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) ≤
        Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) :=
      (mul_le_mul_of_nonneg_left finiteIndexInProof_27 (norm_nonneg _)).trans (hnorm.trans hExpBound_13)
    rw [hψ]
    calc ‖ψ (A g₀)‖ = ‖ψ (A g₀)‖ * Real.exp (-(((d : ℝ) - 1) * L)) * Real.exp (((d : ℝ) - 1) *
           L) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp (Arithmetic.intLogHeight x + logDiscr_4 F d + L + (Fintype.card ι : ℝ)) * Real.exp (((d : ℝ) - 1) *
          L) :=
          mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]
  have hn : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * logDiscr_4 F d :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hS1
  have hcnImpl : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  refine ⟨A, ?_, fun g => ?_⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl fun g _ => by rw [hWdef]
  · by_cases hg : g = g₀
    · rw [hg]
      refine (tBound_14 (A g₀) (by nlinarith) hExpBound_17).trans ?_
      rw [← hLdef]
      nlinarith
    · refine (tBound_14 (A g) (by linarith [hUnfoldIdentity_3 (V g)]) (hFactorialBound g hg)).trans ?_
      have hVMemL : modularFormCard.varLocalHeight (V g) ≤ L := hLdef ▸ Finset.single_le_sum (fun g' _ => hUnfoldIdentity_3 (V
          g')) (Finset.mem_univ g)
      rw [← hLdef]
      nlinarith

end ExplicitBounds.SubspaceTheorem
