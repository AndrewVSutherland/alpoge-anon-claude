module

public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial Filter Topology

namespace PrimeWittVectorCondition_3

theorem aevalAevalEqAeval_3 {A : Type} [CommRing A] [Algebra ℚ A] (x y : A) (p : BinaryPolynomialImpl) :
    aevalAeval x y p = (p.map (aeval x).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a => simp [eval_map, aeval_def]

theorem aevalAevalEqRed {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (p : BinaryPolynomialImpl) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a => simp [aeval_algHom_apply]

theorem aevalAevalEqRange (R : BinaryPolynomialImpl) (s y : ℂ) :
    aevalAeval s y R = ∑ k ∈ Finset.range (R.natDegree + 1), aeval s (R.coeff k) * y ^ k := by
  rw [aevalAevalEqAeval_3, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp [coeff_map]

theorem continuousGtAevalAeval (R : BinaryPolynomialImpl) : Continuous fun t : ℂ × ℂ => aevalAeval t.1 t.2 R :=
  (continuous_finsetSum _ fun k _ =>
    ((Polynomial.continuous_aeval _).comp continuous_fst).mul (continuous_snd.pow k)).congr
    fun t => (aevalAevalEqRange R t.1 t.2).symm

def valuationIdentity_5 (R : BinaryPolynomialImpl) (s y y' : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (R.natDegree + 1),
    aeval s (R.coeff k) * ∑ j ∈ Finset.range k, y' ^ j * y ^ (k - 1 - j)

theorem aevalAevalEqValuationIdentity (R : BinaryPolynomialImpl) (s y y' : ℂ) :
    aevalAeval s y' R - aevalAeval s y R = valuationIdentity_5 R s y y' * (y' - y) := by
  rw [aevalAevalEqRange, aevalAevalEqRange, valuationIdentity_5, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

theorem continuousGtValuationIdentity (R : BinaryPolynomialImpl) : Continuous fun t : ℂ × ℂ × ℂ => valuationIdentity_5 R t.1 t.2.1 t.2.2 :=
  continuous_finsetSum _ fun _ _ => ((Polynomial.continuous_aeval _).comp continuous_fst).mul
    (continuous_finsetSum _ fun j _ => (continuous_snd.snd.pow j).mul (continuous_snd.fst.pow _))

def detLogIff (R : BinaryPolynomialImpl) : ℂ[X] := R.map (aeval (0 : ℂ)).toRingHom

theorem evalEqAevalAeval_3 (R : BinaryPolynomialImpl) (y : ℂ) : (detLogIff R).eval y = aevalAeval 0 y R :=
  (aevalAevalEqAeval_3 0 y R).symm

theorem evalRingHomIdentity (R : BinaryPolynomialImpl) : detLogIff R = (R.map (evalRingHom 0)).map (algebraMap ℚ ℂ) := by
  rw [detLogIff, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem monicEqNatDegree_3 {R : BinaryPolynomialImpl} (hR : R.Monic) : (detLogIff R).Monic := hR.map _

theorem natDegreeIdentity_31 {R : BinaryPolynomialImpl} (hR : R.Monic) : (detLogIff R).natDegree = R.natDegree :=
  hR.natDegree_map _

theorem valuationIdentityEqDerivative (R : BinaryPolynomialImpl) (a : ℂ) : valuationIdentity_5 R 0 a a = (detLogIff R).derivative.eval a := by
  rw [derivative_eval, sum_over_range' (detLogIff R) (fun n => by simp) (R.natDegree + 1)
    (Nat.lt_succ_of_le (natDegree_map_le : (detLogIff R).natDegree ≤ R.natDegree)), valuationIdentity_5]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∑ j ∈ Finset.range k, a ^ j * a ^ (k - 1 - j) = k * a ^ (k - 1) := by
    rw [Finset.sum_congr rfl fun j hj => (by
      rw [← pow_add, show j + (k - 1 - j) = k - 1 by have := Finset.mem_range.mp hj; omega] :
        a ^ j * a ^ (k - 1 - j) = a ^ (k - 1))]
    simp
  rw [h, detLogIff, coeff_map]
  simp [mul_assoc]

theorem derivativeNeZero_2 {R : BinaryPolynomialImpl} (hsep : (detLogIff R).Separable) {a : ℂ}
    (ha : (detLogIff R).IsRoot a) : (detLogIff R).derivative.eval a ≠ 0 := by
  simpa using hsep.aeval_derivative_ne_zero (x := a) (by simpa using ha)

theorem exists_liftImpl {R : BinaryPolynomialImpl} (hR : R.Monic) {a : ℂ} (h0 : (detLogIff R).eval a = 0)
    (h1 : (detLogIff R).derivative.eval a ≠ 0) :
    ∃ η : PowerSeries ℂ, aevalAeval PowerSeries.X η R = 0 ∧ PowerSeries.constantCoeff η = a := by
  set f := R.map (aeval (PowerSeries.X : PowerSeries ℂ)).toRingHom
  have hc : (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ).comp
      (aeval (R := ℚ) (PowerSeries.X : PowerSeries ℂ)).toRingHom =
        (aeval (R := ℚ) (0 : ℂ)).toRingHom := by
    ext <;> simp
  have hf : f.map PowerSeries.constantCoeff = detLogIff R := by
    rw [Polynomial.map_map, hc]
    rfl
  have key : ∀ p : (PowerSeries ℂ)[X], PowerSeries.constantCoeff (p.eval (PowerSeries.C a)) =
      (p.map PowerSeries.constantCoeff).eval a := fun p => by
    simpa using (eval_map_apply (p := p) PowerSeries.constantCoeff (PowerSeries.C a)).symm
  obtain ⟨η, oneLeExpExp, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f
    (hR.map _) (PowerSeries.C a)
    (by rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, key, hf, h0])
    ((PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [key, ← derivative_map, hf]
      exact h1.isUnit)).map _)
  refine ⟨η, by rw [aevalAevalEqAeval_3]; exact oneLeExpExp, ?_⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hmem

theorem aevalAevalEqEval_2 {R : BinaryPolynomialImpl} {η : PowerSeries ℂ} (hη : aevalAeval PowerSeries.X η R = 0)
    (M : ℕ) : ∃ H : ℂ[X], ∀ s : ℂ,
      aevalAeval s ((PowerSeries.trunc M η).eval s) R = s ^ M * H.eval s := by
  have hG : X ^ M ∣ (aevalAeval (X : ℂ[X]) (PowerSeries.trunc M η) R : ℂ[X]) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [← Polynomial.coeff_coe]
    have e := aevalAevalEqRed ((Polynomial.coeToPowerSeries.algHom ℂ).restrictScalars ℚ)
        X (PowerSeries.trunc M η) R
    simp only [AlgHom.coe_restrictScalars', Polynomial.coeToPowerSeries.algHom_apply,
      Algebra.algebraMap_self, PowerSeries.map_id, Polynomial.coe_X, id] at e
    have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ M ∣
        ((aevalAeval (X : ℂ[X]) (PowerSeries.trunc M η) R : ℂ[X]) : PowerSeries ℂ) := by
      rw [e, ← sub_zero (aevalAeval _ _ R), ← hη, aevalAevalEqAeval_3, aevalAevalEqAeval_3]
      refine dvd_trans ?_ (sub_dvd_eval_sub _ _ _)
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      simp [PowerSeries.coeff_trunc, hm]
    exact PowerSeries.X_pow_dvd_iff.mp hdvd k hk
  obtain ⟨H, hH⟩ := hG
  refine ⟨H, fun s => ?_⟩
  have h := aevalAevalEqRed ((Polynomial.aeval s).restrictScalars ℚ) X (PowerSeries.trunc M η) R
  simp only [AlgHom.coe_restrictScalars', aeval_X, coe_aeval_eq_eval] at h
  rw [← h, hH, eval_mul, eval_pow, eval_X]

theorem normBoundInProof_85 {R : BinaryPolynomialImpl} (hR : R.Monic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s θ : ℂ, ‖s‖ ≤ 1 → aevalAeval s θ R = 0 → ‖θ‖ ≤ K := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖)
    (continuous_finsetSum _ fun _ _ => (Polynomial.continuous_aeval _).norm).continuousOn
  refine ⟨max 1 L, zero_le_one.trans (le_max_left _ _), fun s θ hs hθ => ?_⟩
  rw [aevalAevalEqRange, Finset.sum_range_succ, hR.coeff_natDegree, map_one, one_mul] at hθ
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖θ‖ := (le_max_left _ _).trans_lt hlt
  have hL' : ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ ≤ L := by
    have := hL s (mem_closedBall_zero_iff.mpr hs)
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at this
  rcases Nat.eq_zero_or_pos R.natDegree with hd | hd
  · simp [hd] at hθ
  have hpowImpl : ‖θ‖ ^ R.natDegree ≤ L * ‖θ‖ ^ (R.natDegree - 1) := calc
    ‖θ‖ ^ R.natDegree = ‖∑ k ∈ Finset.range R.natDegree, aeval s (R.coeff k) * θ ^ k‖ := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_right hθ, norm_neg]
    _ ≤ ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ * ‖θ‖ ^ k :=
      (norm_sum_le _ _).trans (le_of_eq (by simp [norm_pow]))
    _ ≤ ∑ k ∈ Finset.range R.natDegree, ‖aeval s (R.coeff k)‖ * ‖θ‖ ^ (R.natDegree - 1) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1.le (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
    _ ≤ L * ‖θ‖ ^ (R.natDegree - 1) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hL' (by positivity)
  rw [← Nat.sub_add_cancel hd, pow_succ', Nat.add_sub_cancel] at hpowImpl
  exact (not_lt.mpr (le_of_mul_le_mul_right hpowImpl (by positivity))) ((le_max_right _ _).trans_lt hlt)

theorem normStrictBound_10 {R : BinaryPolynomialImpl} (hR : R.Monic) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ s θ : ℂ, ‖s‖ < σ → aevalAeval s θ R = 0 → ∃ a ∈ (detLogIff R).roots, ‖θ - a‖ < ε := by
  obtain ⟨K, -, hK⟩ := normBoundInProof_85 hR
  have hU := ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) K)
    ).uniformContinuousOn_of_continuous (continuousGtAevalAeval R).continuousOn
  obtain ⟨σ₀, hValuationGt, hσ⟩ := Metric.uniformContinuousOn_iff.mp hU (ε ^ R.natDegree) (by positivity)
  refine ⟨min 1 σ₀, lt_min one_pos hValuationGt, fun s θ hs hθ => ?_⟩
  have hs1 : ‖s‖ ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have hMulIdentity_20 := hK s θ hs1 hθ
  have finsuppSingle_53 : ‖(detLogIff R).eval θ‖ < ε ^ R.natDegree := by
    have := hσ (s, θ) ⟨by simpa using hs1, by simpa using hMulIdentity_20⟩ (0, θ) ⟨by simp, by simpa using hMulIdentity_20⟩
      (by simpa [Prod.dist_eq] using hs.trans_le (min_le_right _ _))
    rw [evalEqAevalAeval_3]
    simpa [hθ, dist_eq_norm] using this
  by_contra hno
  push Not at hno
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monicEqNatDegree_3 hR)
    IsAlgClosed.card_roots_eq_natDegree
  have logHeightLeFinrank : ‖(detLogIff R).eval θ‖ = ((detLogIff R).roots.map fun a => ‖θ - a‖).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_multiset_prod, ← normHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp
  have hle := Multiset.prod_map_le_prod_map₀ (s := (detLogIff R).roots) (fun _ => ε)
    (fun a => ‖θ - a‖) (fun _ _ => hε.le) hno
  rw [← logHeightLeFinrank, Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree,
    natDegreeIdentity_31 hR] at hle
  exact (not_lt.mpr hle) finsuppSingle_53

theorem normLtDerivative {R : BinaryPolynomialImpl} (hR : R.Monic) (hsep : (detLogIff R).Separable) :
    ∃ ρ > 0, ∀ a ∈ (detLogIff R).roots, ∀ s y y' : ℂ, ‖s‖ < ρ → ‖y - a‖ < ρ → ‖y' - a‖ < ρ →
      ‖(detLogIff R).derivative.eval a‖ / 2 < ‖valuationIdentity_5 R s y y'‖ := by
  have hS : ∀ᶠ t in 𝓝 (0 : ℂ × ℂ × ℂ), ∀ a ∈ (detLogIff R).roots.toFinset,
      ‖(detLogIff R).derivative.eval a‖ / 2 < ‖valuationIdentity_5 R t.1 (a + t.2.1) (a + t.2.2)‖ := by
    rw [eventually_all_finset]
    intro a ha
    have hc : Continuous fun t : ℂ × ℂ × ℂ => ‖valuationIdentity_5 R t.1 (a + t.2.1) (a + t.2.2)‖ :=
      ((continuousGtValuationIdentity R).comp (continuous_fst.prodMk ((continuous_const.add
        continuous_snd.fst).prodMk (continuous_const.add continuous_snd.snd)))).norm
    refine (hc.tendsto 0).eventually_const_lt ?_
    have hNeInProof := derivativeNeZero_2 hsep ((mem_roots (monicEqNatDegree_3 hR).ne_zero).mp
      (Multiset.mem_toFinset.mp ha))
    simpa [valuationIdentityEqDerivative] using half_lt_self (norm_pos_iff.mpr hNeInProof)
  obtain ⟨ρ, hρ, realInProof_79⟩ := Metric.eventually_nhds_iff.mp hS
  refine ⟨ρ, hρ, fun a ha s y y' hs hy hy' => ?_⟩
  have := realInProof_79 (y := (s, y - a, y' - a)) (by simp [dist_eq_norm, hs, hy, hy'])
    a (Multiset.mem_toFinset.mpr ha)
  simpa using this

theorem powerSeriesStrictBound (η : ℂ → PowerSeries ℂ) (T : Finset ℂ) (M : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ a ∈ T, 0 < M →
      ‖(PowerSeries.trunc M (η a)).eval s - PowerSeries.constantCoeff (η a)‖ < ρ := by
  rw [eventually_all_finset]
  intro a _
  rcases Nat.eq_zero_or_pos M with hM | hM
  · exact Eventually.of_forall fun _ h => absurd h (by omega)
  have h0 : (PowerSeries.trunc M (η a)).eval 0 = PowerSeries.constantCoeff (η a) := by
    simp [← coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, hM]
  have ht := (PowerSeries.trunc M (η a)).continuous.tendsto 0
  rw [h0] at ht
  exact (ht.eventually (Metric.ball_mem_nhds _ hρ)).mono fun s hs _ => by
    simpa [dist_eq_norm] using hs

theorem existsAevalAevalRoots {R : BinaryPolynomialImpl} (hR : R.Monic) (hsep : (detLogIff R).Separable)
    (η : ℂ → PowerSeries ℂ) (hη : ∀ a ∈ (detLogIff R).roots,
      aevalAeval PowerSeries.X (η a) R = 0 ∧ PowerSeries.constantCoeff (η a) = a) (M : ℕ) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ a ∈ (detLogIff R).roots,
      ‖θ - (PowerSeries.trunc M (η a)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ := by
  set T := (detLogIff R).roots.toFinset
  set v : ℂ → ℝ := fun a => ‖(detLogIff R).derivative.eval a‖
  obtain ⟨ρ, hρ, equationInProof⟩ := normLtDerivative hR hsep
  obtain ⟨σ₁, hPowIdentity_12, valuationAlgebraMap_5⟩ := normStrictBound_10 hR (half_pos hρ)
  have hC : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ (a ∈ (detLogIff R).roots → ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖aevalAeval s ((PowerSeries.trunc M (η a)).eval s) R‖ ≤ C * ‖s‖ ^ M) := by
    intro a
    by_cases ha : a ∈ (detLogIff R).roots
    · obtain ⟨H, hH⟩ := aevalAevalEqEval_2 (hη a ha).1 M
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (f := fun s => H.eval s) H.continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun _ s hs => ?_⟩
      rw [hH, norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC s (mem_closedBall_zero_iff.mpr hs)).trans
        (le_max_left _ _)) (by positivity)
    · exact ⟨0, le_rfl, fun h => absurd h ha⟩
  choose C hC0Impl hC using hC
  obtain ⟨K, hK0, hK⟩ := normBoundInProof_85 hR
  have htermImpl : ∀ a, 0 ≤ 2 * C a / v a := fun a => by have := hC0Impl a; positivity
  obtain ⟨σ₂, hPowIdentity_13, hMetricEventuallyNhdsIff_2⟩ := Metric.eventually_nhds_iff.mp (powerSeriesStrictBound η T M hρ)
  have hm : 0 < min (min σ₁ σ₂) (min 1 ρ) := lt_min (lt_min hPowIdentity_12 hPowIdentity_13) (lt_min one_pos hρ)
  refine ⟨K + ∑ a ∈ T, 2 * C a / v a, min (min σ₁ σ₂) (min 1 ρ) / 2, half_pos hm,
    fun s θ hs hθ => ?_⟩
  have hsmImpl : ‖s‖ < min (min σ₁ σ₂) (min 1 ρ) := hs.trans_lt (half_lt_self hm)
  simp only [lt_min_iff] at hsmImpl
  obtain ⟨⟨hs₁, hs₂⟩, hs1, hSStrictBound_2⟩ := hsmImpl
  have hMinIdentity_8 : min (min σ₁ σ₂) (min 1 ρ) / 2 ≤ ρ / 2 :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) two_pos.le
  obtain ⟨a, ha, resInProof_20⟩ := valuationAlgebraMap_5 s θ hs₁ hθ
  have haTImpl : a ∈ T := Multiset.mem_toFinset.mpr ha
  have hvImpl : 0 < v a := norm_pos_iff.mpr (derivativeNeZero_2 hsep
    ((mem_roots (monicEqNatDegree_3 hR).ne_zero).mp ha))
  refine ⟨a, ha, ?_, fun θ' hIcoMembership hd => ?_⟩
  · rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      simpa using (hK s θ hs1.le hθ).trans (le_add_of_nonneg_right (Finset.sum_nonneg
        fun b _ => htermImpl b))
    set y := (PowerSeries.trunc M (η a)).eval s
    have hy : ‖y - a‖ < ρ := by
      simpa [(hη a ha).2] using hMetricEventuallyNhdsIff_2 (y := s) (by simpa using hs₂) a haTImpl hM
    have hslImpl := equationInProof a ha s y θ hSStrictBound_2 hy (by linarith)
    have heq := aevalAevalEqValuationIdentity R s y θ
    rw [hθ, zero_sub] at heq
    have hnorm : ‖valuationIdentity_5 R s y θ‖ * ‖θ - y‖ ≤ C a * ‖s‖ ^ M := by
      rw [← norm_mul, ← heq, norm_neg]
      exact hC a ha s hs1.le
    have h1 : v a / 2 * ‖θ - y‖ ≤ C a * ‖s‖ ^ M :=
      (mul_le_mul_of_nonneg_right hslImpl.le (norm_nonneg _)).trans hnorm
    have h2 : ‖θ - y‖ ≤ 2 * C a / v a * ‖s‖ ^ M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hvImpl]
      nlinarith
    have h3 : 2 * C a / v a ≤ K + ∑ a ∈ T, 2 * C a / v a :=
      (Finset.single_le_sum (f := fun b => 2 * C b / v b) (fun b _ => htermImpl b) haTImpl).trans
        (le_add_of_nonneg_left hK0)
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  · have hNormEqCalc : ‖θ' - a‖ < ρ := calc
      ‖θ' - a‖ = ‖(θ' - θ) + (θ - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖θ' - θ‖ + ‖θ - a‖ := norm_add_le _ _
      _ < ρ := by linarith
    have hslImpl := equationInProof a ha s θ θ' hSStrictBound_2 (by linarith) hNormEqCalc
    have heq := aevalAevalEqValuationIdentity R s θ θ'
    rw [hθ, hIcoMembership, sub_zero] at heq
    have hNeInProof : valuationIdentity_5 R s θ θ' ≠ 0 := norm_pos_iff.mp ((by positivity : 0 ≤ v a / 2).trans_lt hslImpl)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left hNeInProof)

end PrimeWittVectorCondition_3

open PrimeWittVectorCondition_3 in
theorem wittVectorCoeff : PrimeWittVectorCondition_3 := by
  intro R hR hTailInProof
  have hsep : (detLogIff R).Separable := by
    rw [evalRingHomIdentity]
    exact hTailInProof.map
  have hlift : ∀ a : ℂ, ∃ η : PowerSeries ℂ, a ∈ (detLogIff R).roots →
      aevalAeval PowerSeries.X η R = 0 ∧ PowerSeries.constantCoeff η = a := by
    intro a
    by_cases ha : a ∈ (detLogIff R).roots
    · have hr := (mem_roots (monicEqNatDegree_3 hR).ne_zero).mp ha
      obtain ⟨η, h⟩ := exists_liftImpl hR hr (derivativeNeZero_2 hsep hr)
      exact ⟨η, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose η hη using hlift
  have hcard : (detLogIff R).roots.toFinset.card = R.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegreeIdentity_31 hR]
  set e := Finset.equivFinOfCardEq hcard
  refine ⟨fun i => η (e.symm i), fun i => (hη _ (Multiset.mem_toFinset.mp (e.symm i).2)).1,
    fun M => ?_⟩
  obtain ⟨B, δ, hδ, h⟩ := existsAevalAevalRoots hR hsep η hη M
  refine ⟨B, δ, hδ, fun s θ hs hθ => ?_⟩
  obtain ⟨a, ha, h1, h2⟩ := h s θ hs hθ
  exact ⟨e ⟨a, Multiset.mem_toFinset.mpr ha⟩, by simpa using h1, h2⟩

end Arithmetic.Deduction.RationalValues
