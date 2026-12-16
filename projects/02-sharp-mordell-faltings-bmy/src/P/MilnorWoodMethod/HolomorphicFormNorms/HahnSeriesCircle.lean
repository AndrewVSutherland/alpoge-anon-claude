import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace hahnSeries_3

def natDegreeEqPolynomial (R : ℝ) : Set ℂ := ball (0 : ℂ) (R + 1) \ closedBall 0 R

lemma measurableSetInProof_29 (R : ℝ) : MeasurableSet (natDegreeEqPolynomial R) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma volumeLtTop_2 (R : ℝ) : volume (natDegreeEqPolynomial R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma volumePos_3 (R : ℝ) (hR : 0 ≤ R) : 0 < volume (natDegreeEqPolynomial R) := by
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos (μ := volume) ?_
  refine ⟨((R + 1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma integralEqZero_8 (R : ℝ) (i : ℕ) (hi : 0 < i) : ∫ T in natDegreeEqPolynomial R, T ^ i = 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / i)) with hLdef
  have hCircleIdentity : ((Circle.exp (Real.pi / i) : Circle) : ℂ) ^ i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (↑(Real.pi / i) * Complex.I) = Real.pi * Complex.I := by
      have : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' natDegreeEqPolynomial R = natDegreeEqPolynomial R := by
    ext T
    simp only [natDegreeEqPolynomial, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      L.norm_map]
  have := hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding (fun T => T ^ i) (natDegreeEqPolynomial R)
  rw [hpre] at this
  simp only [hLdef, rotation_apply, mul_pow, hCircleIdentity] at this
  rw [integral_const_mul] at this
  linear_combination (-1 / 2 : ℂ) * this

lemma evalEqVolume (R : ℝ) (Q : ℂ[X]) :
    ∫ T in natDegreeEqPolynomial R, Q.eval T = (volume (natDegreeEqPolynomial R)).toReal * Q.coeff 0 := by
  have hint : ∀ i, IntegrableOn (fun T : ℂ => Q.coeff i * T ^ i) (natDegreeEqPolynomial R) := fun i =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 1))
      (by fun_prop)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_eq_single 0]
  · simp [measureReal_def]
  · intro i _ hi; rw [integral_const_mul, integralEqZero_8 R i (Nat.pos_of_ne_zero hi), mul_zero]
  · intro h; simp at h

lemma submatrixEqOne {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (K : ℝ) (hK : 0 < K)
    (h : ∀ c : Fin g → ℂ, ∑ b, ‖c b‖ ^ 2 ≤ K * (star c ⬝ᵥ H.mulVec c).re) :
    K⁻¹ ^ g ≤ H.det.re := by
  have hh := hH.1
  have hreImpl : H.det.re = ∏ i, hh.eigenvalues i := by
    rw [hh.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod]; rfl
  rw [hreImpl]
  calc K⁻¹ ^ g = ∏ _i : Fin g, K⁻¹ := by simp
    _ ≤ ∏ i, hh.eigenvalues i := ?_
  gcongr with i
  have hvImpl := h (hh.eigenvectorBasis i)
  have he := hh.eigenvalues_eq i
  have hn : ∑ b, ‖(hh.eigenvectorBasis i) b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hh.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hn] at hvImpl
  simp only [RCLike.re_to_complex] at he
  rw [← he] at hvImpl
  rw [inv_le_iff_one_le_mul₀' hK]; linarith

end hahnSeries_3

namespace hahnSeries_3

lemma orderEqLeadingCoeff_4 {k : ℕ} {y : ℂ⸨X⸩} (h : CoeffCondition_2 k y) : y.order = -(k : ℤ) := by
  have hy : y ≠ 0 := by
    intro h0; have := h.1; rw [h0] at this; simp at this
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    have h1 := h.2 _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy h1

lemma hahnSeriesNonneg {z : ℂ⸨X⸩} (hz : z ≠ 0) (h : ∀ n < 0, z.coeff n = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have h1 := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h1
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz h1

lemma coeffEqZero_125 {k : ℕ} {φ z : ℂ⸨X⸩} (hφ : CoeffCondition_2 k φ)
    (h : ∀ n < -(k : ℤ), (z * φ).coeff n = 0) : ∀ n < 0, z.coeff n = 0 := by
  intro n hn
  by_contra hz
  have hz0Impl : z ≠ 0 := by rintro rfl; simp at hz
  have ho : z.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hm := HahnSeries.coeff_mul_order_add_order z φ
  rw [orderEqLeadingCoeff_4 hφ] at hm
  rw [h _ (by omega)] at hm
  have hφ1 : φ.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, orderEqLeadingCoeff_4 hφ, hφ.1]
  rw [hφ1, mul_one] at hm
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz0Impl hm.symm

lemma coeffEqZero_4 {u ω : ℂ⸨X⸩} (hu : ∀ n < 0, u.coeff n = 0) (hω : ∀ n < 0, ω.coeff n = 0) :
    (u * ω).coeff (-1) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hValueNeZero_18 : ω = 0
  · simp [hValueNeZero_18]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 hValueNeZero_18]
  have := hahnSeriesNonneg hu0 hu
  have := hahnSeriesNonneg hValueNeZero_18 hω
  omega

lemma coeffIdentity_315 {k : ℕ} (n : ℤ) {φ y ω : ℂ⸨X⸩} (hφ : CoeffCondition_2 k φ) (hω : ∀ m < 0, ω.coeff m = 0)
    (hy : ∀ m < -(k : ℤ), (y - φ * HahnSeries.single (-n) 1).coeff m = 0) :
    (y * ω / φ).coeff (-1) = ω.coeff (n - 1) := by
  have hConstantCoeffEqZero : φ ≠ 0 := by
    intro h0; have := hφ.1; rw [h0] at this; simp at this
  set δ := y - φ * HahnSeries.single (-n) 1 with hδ
  have hsplit : y * ω / φ = HahnSeries.single (-n) 1 * ω + (δ / φ) * ω := by
    rw [hδ]; field_simp; ring
  have hq : ∀ m < 0, (δ / φ).coeff m = 0 := by
    apply coeffEqZero_125 hφ
    rw [div_mul_cancel₀ _ hConstantCoeffEqZero]; exact hy
  rw [hsplit, HahnSeries.coeff_add, coeffEqZero_4 hq hω, add_zero]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ω) (a := n - 1) (b := -n)
  rw [show n - 1 + -n = -1 by ring, one_mul] at this
  exact this

def tagInProof {R : Type} [CommRing R] (ρ : R →+* ℂ) : R⸨X⸩ →+* ℂ⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

lemma tagIdentity_4 {R : Type} [CommRing R] (ρ : R →+* ℂ) (y : R⸨X⸩) : tagInProof ρ y = y.map ρ := rfl

lemma tagEqAeval {R : Type} [CommRing R] (ρ : R →+* ℂ) (P : R[X]) (φ : R⸨X⸩) :
    tagInProof ρ (aeval φ P) = aeval (tagInProof ρ φ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a n
  simp only [RingHom.comp_apply, algebraMapEqHahnSeries, tagIdentity_4]
  show ρ ((HahnSeries.single (0 : ℤ) a).coeff n) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

def isBoundedAtImInftyGtModularForm (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {h | ∃ M, ∀ p, ‖h p‖ ≤ M}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' c := ⟨‖c‖, fun p => le_of_eq (by simp)⟩

abbrev ev {P : Type} (p : P) : isBoundedAtImInftyGtModularForm P →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (isBoundedAtImInftyGtModularForm P).val.toRingHom

lemma depIdentity_2 {P : Type} (p : P) (h : isBoundedAtImInftyGtModularForm P) : ev p h = (h : P → ℂ) p := rfl

lemma evalLeM {P : Type} (Q : (isBoundedAtImInftyGtModularForm P)[X]) (R : ℝ) :
    ∃ M, ∀ p (T : ℂ), ‖T‖ ≤ R → ‖Q.eval₂ (ev p) T‖ ≤ M := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((Q.coeff i : isBoundedAtImInftyGtModularForm P) : P → ℂ) p‖ ≤ M := fun i => (Q.coeff i).2
  choose M hM using hc
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |M i| * |R| ^ i, fun p T hT => ?_⟩
  rw [eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, depIdentity_2]
  exact mul_le_mul ((hM i p).trans (le_abs_self _))
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_abs_self _)) i) (by positivity) (abs_nonneg _)

lemma oneLeEval {P : Type} (χ : (isBoundedAtImInftyGtModularForm P)[X]) (hχ : χ.Monic) :
    ∃ R ≥ (1 : ℝ), ∀ p (T : ℂ), R ≤ ‖T‖ → 1 ≤ ‖χ.eval₂ (ev p) T‖ := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((χ.coeff i : isBoundedAtImInftyGtModularForm P) : P → ℂ) p‖ ≤ M := fun i => (χ.coeff i).2
  choose M hM using hc
  set n := χ.natDegree
  set M' := ∑ i ∈ Finset.range n, |M i|
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M' + 1, by linarith, fun p T hT => ?_⟩
  have coefficientNormInProof : 1 ≤ ‖T‖ := by linarith
  have hsum : ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤ M' * ‖T‖ ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, depIdentity_2]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul ((hM i p).trans (le_abs_self _)) (pow_le_pow_right₀ coefficientNormInProof hi')
      (by positivity) (abs_nonneg _)
  have heval : χ.eval₂ (ev p) T = T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i := by
    conv_lhs => rw [hχ.as_sum]
    simp [eval₂_finsetSum, n]
  rw [heval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have hpowImpl : ‖T‖ ^ n = ‖T‖ * ‖T‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ ‖T‖ ^ (n - 1) := one_le_pow₀ coefficientNormInProof
  have h2 : ‖T ^ n‖ - ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤
      ‖T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ := by
    have := norm_sub_norm_le (T ^ n) (-(∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_pow, hpowImpl] at h2
  nlinarith

end hahnSeries_3

namespace hahnSeries_3

lemma mulLePow_89 (u h ε : ℝ) (hε : 0 < ε) : u * h ≤ u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) := by
  have h0 : 0 ≤ (u * ε - h) ^ 2 / (2 * ε) := by positivity
  have e : (u * ε - h) ^ 2 / (2 * ε) = u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) - u * h := by
    field_simp; ring
  linarith

lemma powLeMul_52 {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : ∀ ε > 0, q ≤ α * ε + β / ε) : q ^ 2 ≤ 4 * α * β := by
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  have h1 := h (q / (2 * α)) (by positivity)
  have e1 : β / (q / (2 * α)) = 2 * α * β / q := by field_simp
  have e2 : α * (q / (2 * α)) = q / 2 := by field_simp
  rw [e1, e2] at h1
  have h3 : q / 2 ≤ 2 * α * β / q := by linarith
  rw [le_div_iff₀ hpos] at h3
  nlinarith

lemma coeffLeToReal {A : Subalgebra ℂ ℂ⸨X⸩} (φ a y : A) (D Q : ℂ[X]) (k : ℕ) (B R : ℝ)
    (hR : 0 ≤ R) (hD : D ≠ 0) (hB0 : 0 < B) (hk : 0 < k)
    (hQ : ∀ᶠ T in cofinite, ∑ᶠ x ∈ pts φ T, x y * x a = D.eval T * Q.eval T)
    (hfin : ∀ᶠ T in cofinite, (pts φ T).Finite ∧ (pts φ T).ncard ≤ k)
    (hB : ∀ T ∈ natDegreeEqPolynomial R, ∀ x ∈ pts φ T, ‖x y‖ ≤ B) (hE : ballDetIdentity φ a D ≠ ⊤) :
    ‖Q.coeff 0‖ ^ 2 * (volume (natDegreeEqPolynomial R)).toReal ≤ k * B ^ 2 * (ballDetIdentity φ a D).toReal := by
  set V := (volume (natDegreeEqPolynomial R)).toReal with hV
  have hENNRealIdentity_2 : 0 < V := ENNReal.toReal_pos (volumePos_3 R hR).ne' (volumeLtTop_2 R).ne
  set E := (ballDetIdentity φ a D).toReal with hBallIdentity_2
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  set G : ℂ → ℝ≥0∞ := fun T => ∑' x : pts φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 with hG
  have hIntegralIdentity : ballDetIdentity φ a D = ∫⁻ T, G T := rfl
  have hD' : ∀ᶠ T in cofinite, D.eval T ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Polynomial.finite_setOfPred_isRoot hD).subset (fun T hT => by simpa using hT)
  have hgood := hD'.and (hQ.and hfin)
  rw [Filter.eventually_cofinite] at hgood
  have hae : ∀ᵐ T ∂volume, D.eval T ≠ 0 ∧
      (∑ᶠ x ∈ pts φ T, x y * x a = D.eval T * Q.eval T) ∧
      ((pts φ T).Finite ∧ (pts φ T).ncard ≤ k) := by
    rw [ae_iff]; exact hgood.measure_zero _
  have hkeyImpl : ∀ ε > 0, ‖Q.coeff 0‖ ≤ (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
    intro ε hε
    set c1 := k * B ^ 2 * ε / 2 with hc1
    have hptImpl : ∀ᵐ T ∂(volume.restrict (natDegreeEqPolynomial R)), ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurableSetInProof_29 R)] with
        T ⟨hbalanced, hLogLePow_11, hf, hk'⟩ hbalancedHk
      set Fs := hf.toFinset with hFs
      have hGT : G T = ∑ x ∈ Fs, ‖x a / D.eval T‖ₑ ^ 2 := by
        simp only [hG]
        rw [tsum_subtype (pts φ T) (fun x => ‖x a / D.eval T‖ₑ ^ 2)]
        rw [tsum_eq_sum (s := Fs) (fun x hx => Set.indicator_of_notMem (by simpa [hFs] using hx) _)]
        exact Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (by simpa [hFs] using hx) _)
      have hQe : Q.eval T = ∑ x ∈ Fs, x y * (x a / D.eval T) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hLogLePow_11
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, hLogLePow_11]
        field_simp
      have hcard : (Fs.card : ℝ) ≤ k := by
        rw [hFs, ← Set.ncard_eq_toFinset_card _ hf]; exact_mod_cast hk'
      have hRealEqTrue : ‖Q.eval T‖ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
        rw [hQe]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ x ∈ Fs, ‖x y * (x a / D.eval T)‖
            ≤ ∑ x ∈ Fs, (B ^ 2 * ε / 2 + ‖x a / D.eval T‖ ^ 2 / (2 * ε)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_mul]
              have hxp : x ∈ pts φ T := by simpa [hFs] using hx
              calc ‖x y‖ * ‖x a / D.eval T‖ ≤ B * ‖x a / D.eval T‖ :=
                    mul_le_mul_of_nonneg_right (hB T hbalancedHk x hxp) (norm_nonneg _)
                _ ≤ _ := mulLePow_89 _ _ _ hε
          _ = Fs.card * (B ^ 2 * ε / 2) + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
          _ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [hc1]
              have : (Fs.card : ℝ) * (B ^ 2 * ε / 2) ≤ k * (B ^ 2 * ε / 2) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              linarith
      rw [hGT]
      refine (ENNReal.ofReal_le_ofReal hRealEqTrue).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint : ∫⁻ T in natDegreeEqPolynomial R, ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 * volume (natDegreeEqPolynomial R) + ENNReal.ofReal (1 / (2 * ε)) * ballDetIdentity φ a D := by
      calc _ ≤ ∫⁻ T in natDegreeEqPolynomial R, (ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T) :=
            lintegral_mono_ae hptImpl
        _ = ENNReal.ofReal c1 * volume (natDegreeEqPolynomial R) +
              ENNReal.ofReal (1 / (2 * ε)) * ∫⁻ T in natDegreeEqPolynomial R, G T := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [hIntegralIdentity]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
    have hfinite : ENNReal.ofReal c1 * volume (natDegreeEqPolynomial R) + ENNReal.ofReal (1 / (2 * ε)) * ballDetIdentity φ a D
        ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volumeLtTop_2 R).ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩
    have h3 := ENNReal.toReal_mono hfinite hint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volumeLtTop_2 R).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
    have h1 : ‖Q.coeff 0‖ * V = ‖∫ T in natDegreeEqPolynomial R, Q.eval T‖ := by
      rw [evalEqVolume, norm_mul, Complex.norm_real, Real.norm_of_nonneg hENNRealIdentity_2.le]; ring
    have h2 := norm_integral_le_lintegral_norm (μ := volume.restrict (natDegreeEqPolynomial R)) (fun T => Q.eval T)
    rw [← h1] at h2
    have h4 : ‖Q.coeff 0‖ * V ≤ c1 * V + 1 / (2 * ε) * E := by
      rw [← hV, ← hBallIdentity_2] at h3; linarith
    have h5 : ‖Q.coeff 0‖ ≤ c1 + (1 / (2 * ε) * E) / V := by
      rw [← sub_nonneg]
      have : c1 + (1 / (2 * ε) * E) / V - ‖Q.coeff 0‖ =
          (c1 * V + 1 / (2 * ε) * E - ‖Q.coeff 0‖ * V) / V := by field_simp
      rw [this]; apply div_nonneg (by linarith) hENNRealIdentity_2.le
    have e : c1 + (1 / (2 * ε) * E) / V = (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
      rw [hc1]; field_simp
    linarith
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have := powLeMul_52 (norm_nonneg _) (by positivity) (by positivity) hkeyImpl
  have e : 4 * (k * B ^ 2 / 2) * (E / (2 * V)) = k * B ^ 2 * E / V := by field_simp; ring
  rw [e, le_div_iff₀ hENNRealIdentity_2] at this
  linarith

end hahnSeries_3

namespace hahnSeries_3

lemma coeffCondition_52 (extInProof_5 : PointedCurveAlgebra.CardInjectiveSupportMonomialPrimes) {R : Type} [CommRing R] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g)
    (hC : C.IsAdmissibleImpl) (j : ℕ) (hj : 2 * g ≤ j) : CoeffCondition_2 j (C.f j) := by
  have hMatrixBound : j ∉ C.cardLeDistBound := fun h => by have := (hC.range j h).2; omega
  refine ⟨?_, fun n hn => (extInProof_5 g R C hC).2.2.1 j n hn (by push_cast; omega)⟩
  simpa using hC.mvPolynomialEqCoeff j hMatrixBound j hMatrixBound

lemma subsetAdjoinMem_7 {R : Type} [CommRing R] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

def lift {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (n : ℕ) : C.ring :=
  ∑ i ∈ Finset.range (n + 1),
    algebraMap ℂ C.ring (C.c (2 * g) ((n - i : ℕ) : ℤ)) * ⟨C.f (2 * g + i), subsetAdjoinMem_7 C _⟩

lemma mapRingHomEqG_2 {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (n : ℕ) : (lift C n).1 =
    ∑ i ∈ Finset.range (n + 1), C.c (2 * g) ((n - i : ℕ) : ℤ) • C.f (2 * g + i) := by
  unfold lift
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMapIdentity_7]

lemma liftEqZero_6 (extInProof_5 : PointedCurveAlgebra.CardInjectiveSupportMonomialPrimes) {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (hC : C.IsAdmissibleImpl) (n : ℕ) :
    ∀ m < -((2 * g : ℕ) : ℤ),
      ((lift C n).1 - C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m = 0 := by
  intro m hm
  have h3 := (extInProof_5 g ℂ C hC).2.2.1
  have hmonImpl := coeffCondition_52 extInProof_5 C hC (2 * g) le_rfl
  have hng : ∀ j, 2 * g ≤ j → j ∉ C.cardLeDistBound := fun j hj h => by have := (hC.range j h).2; omega
  rw [mapRingHomEqG_2, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hmul : (C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m =
      (C.f (2 * g)).coeff (m + n) := by
    have := HahnSeries.coeff_mul_single_add (x := C.f (2 * g)) (r := (1 : ℂ)) (a := m + n)
      (b := -(n : ℤ))
    rw [show m + n + -(n : ℤ) = m by ring, mul_one] at this
    exact this
  rw [hmul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hlowImpl : m < -((2 * g + n : ℕ) : ℤ)
  · rw [Finset.sum_eq_zero, hmonImpl.2 _ (by push_cast at hlowImpl ⊢; omega)]
    · simp
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h3 (2 * g + i) m (by push_cast at hlowImpl ⊢; omega) (by push_cast at hm ⊢; omega), mul_zero]
  · push Not at hlowImpl
    set i0 := (-m - 2 * g).toNat with hi0Impl
    have hMEqAdd_2 : m = -((2 * g + i0 : ℕ) : ℤ) := by push_cast at hm hlowImpl ⊢; omega
    have hHahnSeries_20 : i0 ≤ n := by push_cast at hm hlowImpl ⊢; omega
    rw [Finset.sum_eq_single i0]
    · rw [hMEqAdd_2, hC.mvPolynomialEqCoeff _ (hng _ (by omega)) _ (hng _ (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one,
        MvPolynomialPolynomialConstBallData.c]
      rw [sub_eq_zero]
      congr 1
      push_cast [Nat.cast_sub hHahnSeries_20]
      ring
    · intro i _ hNeInProof
      rw [hMEqAdd_2, hC.mvPolynomialEqCoeff _ (hng _ (by omega)) _ (hng _ (by omega)), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end hahnSeries_3

namespace hahnSeries_3

lemma starNonneg {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (c : Fin g → ℂ) :
    0 ≤ (star c ⬝ᵥ H.mulVec c).re := by
  have := hH.posSemidef.dotProduct_mulVec_nonneg c
  exact (by simpa using (Complex.le_def.mp this).1)

set_option maxHeartbeats 800000 in
theorem rangeEqIdeal : DetConditionCondition_2 := by
  intro _hL hE hF hValuationEqOne g C hg hfam
  obtain ⟨r, hr, hdiff, hvalImpl⟩ := hfam
  have hk0Impl : 0 < 2 * g := by omega
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, hk0Impl⟩⟩
  have extInProof_5 := hE.leadingInProof
  set P : Set ℂ := closedBall (0 : ℂ) (r / 2) with hPdef
  have hBallIdentity_5 : ∀ p : P, (p : ℂ) ∈ ball (0 : ℂ) r :=
    fun p => closedBall_subset_ball (by linarith) p.2
  have : Nonempty P := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
  have hcb : ∀ j (w : ℤ), (fun p : P => (C p).c j w) ∈ hahnSeries_3.isBoundedAtImInftyGtModularForm P := by
    intro j w
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
      ((hdiff j w).continuousOn.mono (closedBall_subset_ball (by linarith)))
    exact ⟨M, fun p => hM p p.2⟩
  have mvPolynomialInProof_37 : ∀ p : P, (C p).IsAdmissibleImpl ∧ (C p).cardLeDistBound = (C 0).cardLeDistBound :=
    fun p => ⟨(hvalImpl p (hBallIdentity_5 p)).2, (hvalImpl p (hBallIdentity_5 p)).1⟩
  obtain ⟨C₀, hIsAdmissibleIdentity, hC₀⟩ := hE.family g P (hahnSeries_3.isBoundedAtImInftyGtModularForm P) (C 0).cardLeDistBound (fun p => C p) mvPolynomialInProof_37 hcb
  have hf : ∀ (p : P) j, (C p).f j = hahnSeries_3.tagInProof (hahnSeries_3.ev p) (C₀.f j) :=
    fun p j => by rw [← hC₀ p]; rfl
  obtain ⟨χ, hχ, hq, -⟩ := hE.lattice g (2 * g) _ C₀ (C₀.f (2 * g)) hIsAdmissibleIdentity hk0Impl
    (hahnSeries_3.subsetAdjoinMem_7 C₀ _) (hahnSeries_3.coeffCondition_52 extInProof_5 C₀ hIsAdmissibleIdentity _ le_rfl)
  have hq2Impl : ∀ a0 a1 : Fin (2 * g), ∃ q : Fin (2 * g) → (hahnSeries_3.isBoundedAtImInftyGtModularForm P)[X],
      aeval (C₀.f (2 * g)) χ * (C₀.f (2 * g + a0) * C₀.f (2 * g + a1)) =
        ∑ a, aeval (C₀.f (2 * g)) (q a) * C₀.f (2 * g + a) :=
    fun a0 a1 => hq _ (Subalgebra.mul_mem _ (hahnSeries_3.subsetAdjoinMem_7 C₀ _)
      (hahnSeries_3.subsetAdjoinMem_7 C₀ _))
  choose q hq2Impl using hq2Impl
  obtain ⟨R, hR1, hHahnSeries_32⟩ := hahnSeries_3.oneLeEval χ hχ
  have hqb : ∀ a0 a1 a, ∃ M, ∀ (p : P) (T : ℂ), ‖T‖ ≤ R + 1 →
      ‖(q a0 a1 a).eval₂ (hahnSeries_3.ev p) T‖ ≤ M :=
    fun a0 a1 a => hahnSeries_3.evalLeM _ _
  choose Mq hMq using hqb
  set MatrixTopCondition := ∑ a0, ∑ a1, ∑ a, |Mq a0 a1 a| with logInProof_165
  have hHahnSeries_26 : 0 ≤ MatrixTopCondition := by positivity
  have hsub : ∀ a0 a1, ∑ a, |Mq a0 a1 a| ≤ MatrixTopCondition := by
    intro a0 a1
    calc ∑ a, |Mq a0 a1 a| ≤ ∑ hSumLeSumIdentity, ∑ a, |Mq a0 hSumLeSumIdentity a| :=
          Finset.single_le_sum (f := fun hSumLeSumIdentity => ∑ a, |Mq a0 hSumLeSumIdentity a|)
            (fun _ _ => by positivity) (Finset.mem_univ a1)
      _ ≤ MatrixTopCondition := Finset.single_le_sum (f := fun hRootIdentity => ∑ hSumLeSumIdentity, ∑ a, |Mq hRootIdentity hSumLeSumIdentity a|)
            (fun _ _ => by positivity) (Finset.mem_univ a0)
  have key1Impl : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ hahnSeries_3.natDegreeEqPolynomial R →
      x ⟨(C p).f (2 * g), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ = T → ∀ a : Fin (2 * g),
        ‖x ⟨(C p).f (2 * g + a), hahnSeries_3.subsetAdjoinMem_7 _ _⟩‖ ≤ MatrixTopCondition := by
    intro p x T hT hxTImpl
    set v : Fin (2 * g) → ℂ := fun a => x ⟨(C p).f (2 * g + a), hahnSeries_3.subsetAdjoinMem_7 _ _⟩
      with hvImpl
    have hrel : ∀ a0 a1, χ.eval₂ (hahnSeries_3.ev p) T * (v a0 * v a1) =
        ∑ a, (q a0 a1 a).eval₂ (hahnSeries_3.ev p) T * v a := by
      intro a0 a1
      have h := congrArg (hahnSeries_3.tagInProof (hahnSeries_3.ev p)) (hq2Impl a0 a1)
      simp only [map_mul, map_sum, hahnSeries_3.tagEqAeval, ← hf] at h
      have hA : aeval (⟨(C p).f (2 * g), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ : (C p).ring)
            (χ.map (hahnSeries_3.ev p)) *
          ((⟨(C p).f (2 * g + a0), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ : (C p).ring) *
            ⟨(C p).f (2 * g + a1), hahnSeries_3.subsetAdjoinMem_7 _ _⟩) =
          ∑ a, aeval (⟨(C p).f (2 * g), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ : (C p).ring)
            ((q a0 a1 a).map (hahnSeries_3.ev p)) *
            ⟨(C p).f (2 * g + a), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ := by
        apply Subtype.ext
        push_cast [aeval_subalgebra_coe]
        exact h
      have hx := congrArg x hA
      simp only [map_mul, map_sum, ← aeval_algHom_apply, hxTImpl] at hx
      simpa [coe_aeval_eq_eval, eval_map, hvImpl] using hx
    obtain ⟨am, ham⟩ := Finite.exists_max (fun a => ‖v a‖)
    have hv0Impl : v ⟨0, hk0Impl⟩ = T := by simp [hvImpl, hxTImpl]
    have hEqInProof_35 : R < ‖T‖ ∧ ‖T‖ < R + 1 := by
      simp only [hahnSeries_3.natDegreeEqPolynomial, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le] at hT
      exact ⟨hT.2, hT.1⟩
    have hvm : 0 < ‖v am‖ := lt_of_lt_of_le (by rw [hv0Impl]; linarith) (ham ⟨0, hk0Impl⟩)
    intro a0
    have h1 : 1 ≤ ‖χ.eval₂ (hahnSeries_3.ev p) T‖ := hHahnSeries_32 p T hEqInProof_35.1.le
    have h2 : ‖χ.eval₂ (hahnSeries_3.ev p) T‖ * ‖v a0‖ * ‖v am‖ ≤ MatrixTopCondition * ‖v am‖ := by
      have := congrArg norm (hrel a0 am)
      rw [norm_mul, norm_mul, ← mul_assoc] at this
      rw [this]
      calc ‖∑ a, (q a0 am a).eval₂ (hahnSeries_3.ev p) T * v a‖
          ≤ ∑ a, ‖(q a0 am a).eval₂ (hahnSeries_3.ev p) T‖ * ‖v a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a, |Mq a0 am a| * ‖v am‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul ((hMq a0 am a p T hEqInProof_35.2.le).trans (le_abs_self _)) (ham a) (norm_nonneg _)
              (abs_nonneg _)
        _ = (∑ a, |Mq a0 am a|) * ‖v am‖ := by rw [Finset.sum_mul]
        _ ≤ MatrixTopCondition * ‖v am‖ := mul_le_mul_of_nonneg_right (hsub a0 am) (norm_nonneg _)
    have h3 : ‖χ.eval₂ (hahnSeries_3.ev p) T‖ * ‖v a0‖ ≤ MatrixTopCondition := le_of_mul_le_mul_right h2 hvm
    calc ‖v a0‖ ≤ ‖χ.eval₂ (hahnSeries_3.ev p) T‖ * ‖v a0‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ MatrixTopCondition := h3
  have algebraMapInProof_149 : ∀ w : ℕ, ∃ M, ∀ p : P, ‖(C p).c (2 * g) (w : ℤ)‖ ≤ M := fun w => hcb (2 * g) w
  choose coreInProof_2 hMc using algebraMapInProof_149
  set rangeCore_2 := ∑ w ∈ Finset.range (2 * g + 1), |coreInProof_2 w| with rangeCore
  have hHahnSeries_25 : 0 ≤ rangeCore_2 := by positivity
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = 2 * g * rangeCore_2 * MatrixTopCondition + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBdefImpl]; positivity
  have key2Impl : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ hahnSeries_3.natDegreeEqPolynomial R →
      x ⟨(C p).f (2 * g), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ = T → ∀ n < 2 * g,
        ‖x (hahnSeries_3.lift (C p) n)‖ ≤ B := by
    intro p x T hT hxTImpl n hn
    simp only [hahnSeries_3.lift, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖(C p).c (2 * g) ((n - i : ℕ) : ℤ) *
          x ⟨(C p).f (2 * g + i), hahnSeries_3.subsetAdjoinMem_7 _ _⟩‖
        ≤ ∑ i ∈ Finset.range (n + 1), rangeCore_2 * MatrixTopCondition := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < 2 * g := by have := Finset.mem_range.mp hi; omega
          rw [norm_mul]
          refine mul_le_mul ?_ (key1Impl p x T hT hxTImpl ⟨i, hi'⟩) (norm_nonneg _) hHahnSeries_25
          calc _ ≤ |coreInProof_2 (n - i)| := (hMc (n - i) p).trans (le_abs_self _)
            _ ≤ rangeCore_2 := Finset.single_le_sum (f := fun w => |coreInProof_2 w|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.mpr (by omega))
      _ = (n + 1) * (rangeCore_2 * MatrixTopCondition) := by simp
      _ ≤ B := by
          have : ((n : ℝ) + 1) ≤ 2 * g := by exact_mod_cast hn
          have : 0 ≤ rangeCore_2 * MatrixTopCondition := by positivity
          rw [hBdefImpl]; nlinarith
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (volume (hahnSeries_3.natDegreeEqPolynomial R)).toReal := ⟨_, rfl⟩
  have hV : 0 < V := hVdef ▸ ENNReal.toReal_pos (hahnSeries_3.volumePos_3 R (by linarith)).ne'
    (hahnSeries_3.volumeLtTop_2 R).ne
  have hEqOnSubscheme : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ H, PosDefOrderCondition (C s) H → ∀ (c : Fin g → ℂ) (b : Fin g),
      ‖c b‖ ^ 2 * V ≤ ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re := by
    intro s hs H hH c b
    set p : P := ⟨s, ball_subset_closedBall hs⟩ with hp
    have hvs : (C s).IsAdmissibleImpl := (mvPolynomialInProof_37 p).1
    set Φ : (C s).ring := ⟨(C s).f (2 * g), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ with hΦ
    set f1 : (C s).ring := ⟨(C s).f (2 * g + 1), hahnSeries_3.subsetAdjoinMem_7 _ _⟩ with hf1
    have hOrderDistinct : OrderEncardCondition (C s).ring g := hE.arithmeticCondition_3.1 g (C s) hvs
    have hPolynomialIdentity_12 : CoeffCondition_2 (2 * g) Φ.1 := hahnSeries_3.coeffCondition_52 extInProof_5 _ hvs _ le_rfl
    have hMeasurableEqBy_2 : CoeffCondition_2 (2 * g + 1) f1.1 := hahnSeries_3.coeffCondition_52 extInProof_5 _ hvs _ (by omega)
    have submoduleFrame := hF g (C s) hvs
    set ω := ∑ i, c i • subringMembership (C s) i with hω
    have hωc : ∀ a, ω.coeff (aIdentity (C s) a - 1 : ℤ) = c a := by
      intro a
      rw [hω, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, submoduleFrame.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hform : ω ∈ formsImpl (C s).ring := by
      rw [submoduleFrame.2.1]
      simp_rw [hωc]
      exact hω
    obtain ⟨D, hDd⟩ : ∃ D, IsAlgClosedCondition (2 * g) Φ D := by
      obtain ⟨D, ⟨-, hD⟩, -⟩ := (hE.arithmeticCondition_6 _ g (2 * g) Φ f1 hOrderDistinct hk0Impl hPolynomialIdentity_12 hMeasurableEqBy_2).1
      exact ⟨D, hD⟩
    have hdu := hValuationEqOne _ g (2 * g) Φ f1 ω hOrderDistinct hk0Impl hPolynomialIdentity_12 hMeasurableEqBy_2
    obtain ⟨a', hrep⟩ := (hdu.1 hform.2).1 D hDd
    have hpos : 1 ≤ aIdentity (C s) b ∧ aIdentity (C s) b < 2 * g := by
      have hmemImpl : aIdentity (C s) b ∈ ((C s).cardLeDistBound : Set ℕ) := by rw [← submoduleFrame.2.2.1.2.2]; exact ⟨b, rfl⟩
      have hmem : aIdentity (C s) b ∈ (C s).cardLeDistBound := Finset.mem_coe.mp hmemImpl
      exact hvs.range _ hmem
    obtain ⟨Q, hAevalGtElim, hQ⟩ := (hdu.1 hform.2).2 a' D (hahnSeries_3.lift (C s) (aIdentity (C s) b)) hrep
    have hres : ((hahnSeries_3.lift (C s) (aIdentity (C s) b)).1 * ω / Φ.1).coeff (-1) = c b := by
      rw [hahnSeries_3.coeffIdentity_315 (k := 2 * g) (aIdentity (C s) b : ℤ) hPolynomialIdentity_12 hform.1
        (hahnSeries_3.liftEqZero_6 extInProof_5 (C s) hvs _), ← hωc b]
    have hQc : ‖Q.coeff 0‖ = ‖c b‖ := by rw [hAevalGtElim, hres, norm_neg]
    have transvectionInProof_6 := hH.2 c Φ a' D (by rw [hahnSeries_3.orderEqLeadingCoeff_4 hPolynomialIdentity_12]; omega) hrep
    have hfin : ∀ᶠ T in cofinite, (pts Φ T).Finite ∧ (pts Φ T).ncard ≤ 2 * g := by
      have hSubmoduleLeM := hE.leadingInProof_2 _ g (2 * g) Φ f1 hOrderDistinct hk0Impl hPolynomialIdentity_12 hMeasurableEqBy_2
      obtain ⟨c0, hc0, -⟩ := hSubmoduleLeM.2.1
      have hu := hSubmoduleLeM.2.2.2 0 (c0, Fin.elim0) hc0
      filter_upwards [hu.1] with T hT
      refine ⟨hSubmoduleLeM.2.2.1 T, ?_⟩
      obtain ⟨-, hdegImpl, hbij⟩ := hu.2 T
      rw [(hbij hT).ncard_eq]
      exact (Polynomial.ncard_rootSet_le _ _).trans hdegImpl.le
    have hB' : ∀ T ∈ hahnSeries_3.natDegreeEqPolynomial R, ∀ x ∈ pts Φ T,
        ‖x (hahnSeries_3.lift (C s) (aIdentity (C s) b))‖ ≤ B :=
      fun T hT x hx => key2Impl p x T hT hx _ hpos.2
    have hEt : ballDetIdentity Φ a' D ≠ ⊤ := by rw [transvectionInProof_6]; exact ENNReal.ofReal_ne_top
    have evalMemMul := hahnSeries_3.coeffLeToReal Φ a' _ D Q (2 * g) B R (by linarith) hrep.1 hB0 hk0Impl
      hQ hfin hB' hEt
    rw [transvectionInProof_6, hQc, ENNReal.toReal_ofReal (hahnSeries_3.starNonneg H hH.1 c), ← hVdef] at evalMemMul
    exact evalMemMul
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = g * (((2 * g : ℕ) : ℝ) * B ^ 2) / V := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K⁻¹ ^ g, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 2)] with s hs H hH
  apply hahnSeries_3.submatrixEqOne H hH.1 K hK0
  intro c
  calc ∑ b, ‖c b‖ ^ 2
      ≤ ∑ _b : Fin g, ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re / V := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [le_div_iff₀ hV]; exact hEqOnSubscheme s hs H hH c b
    _ = K * (star c ⬝ᵥ H.mulVec c).re := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
        ring

end hahnSeries_3

theorem hahnSeries_3 : DetConditionCondition_2 := by
  exact hahnSeries_3.rangeEqIdeal

end Arithmetic.MilnorWood.FormsL2Norm
