import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace NumberFieldHeightOneSpectrum_6
variable {F : Type} [Field F] [NumberField F]

theorem ordNonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ eNNRealLeMetric v := Real.log_natCast_nonneg _

theorem orderIffIdeal (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (n : ℕ) :
    z ∈ v.asIdeal ^ n ↔ n ≤ valuationIdentity v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, valuationIdentity]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem minLeValuationIdentity (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valuationIdentity v x) (valuationIdentity v y) ≤ valuationIdentity v (x + y) := by
  rw [← orderIffIdeal v hxy]
  exact Ideal.add_mem _ ((orderIffIdeal v hx _).2 (min_le_left _ _)) ((orderIffIdeal v hy _).2 (min_le_right _ _))

theorem valuationIdentityIdentity_6 (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : valuationIdentity v (-z) = valuationIdentity v z := by
  unfold valuationIdentity
  rw [Ideal.span_singleton_neg]

theorem multiplicityEqLog {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → v ∈ S) :
    ∑ v ∈ S, (multiplicity v.asIdeal I : ℝ) * eNNRealLeMetric v = Real.log (Ideal.absNorm I) := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆
      (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v hvImpl
    apply hS
    by_contra h
    apply hvImpl
    have h0 : multiplicity v.asIdeal I = 0 := by
      by_contra h0
      exact h (dvd_trans (dvd_pow_self _ h0) (pow_multiplicity_dvd _ _))
    simp only [h0, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfac
  have hN : (Ideal.absNorm I : ℝ) = ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I := by
    calc (Ideal.absNorm I : ℝ) = (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I) : ℝ) := by
          rw [hfac]
      _ = _ := by rw [map_prod, Nat.cast_prod]; simp only [map_pow, Nat.cast_pow]
  have hNeInProof : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v h =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  rw [hN, Real.log_prod (fun v _ => pow_ne_zero _ (hNeInProof v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.log_pow, eNNRealLeMetric]

theorem valuationIdentityEqLog {z : 𝓞 F} (hz : z ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ S) :
    ∑ v ∈ S, (valuationIdentity v z : ℝ) * eNNRealLeMetric v = Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h := multiplicityEqLog hs S (fun v hvImpl => hS v (Ideal.dvd_span_singleton.mp hvImpl))
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

theorem logEqInfinitePlace_3 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem addBound_88 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem subLeMax (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem subLeLog_4 {X Y Z M θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZImpl : 0 < Z) (hZLeAdd : Z ≤ X + Y)
    (hYLeAdd : Y ≤ Z + X) (hXLeAdd : X ≤ Z + Y) (hLogBound_91 : Real.log X ≤ θ) (hLogBound_95 : Real.log Y ≤ θ)
    (hLogBound_81 : Real.log Z ≤ θ) (hM : M = X ∨ M = Y ∨ M = Z) (extInProof_17 : M ≤ X) (hMLeY : M ≤ Y) (hMLeZ : M ≤ Z)
    (hgeImpl : θ - 3 ≤ Real.log (max X Y)) :
    θ - 4 ≤ Real.log (max X Z) ∧
    3 * Real.log (max X Z) - 8 ≤ Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ∧
    Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ≤ 3 * θ := by
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl : ∀ {U V : ℝ}, 0 < U → 0 < V → U ≤ 2 * V → Real.log U ≤ Real.log 2 + Real.log V := by
    intro U V hU hV h
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hU h
  have hMaxEqLtMaxOfLtLeft_2 : 0 < max X Z := lt_max_of_lt_left hX
  have hMaxEqLtMaxOfLtLeft : 0 < max X Y := lt_max_of_lt_left hX
  refine ⟨?_, ?_, ?_⟩
  · have hle : max X Y ≤ 2 * max X Z :=
      max_le (by linarith [le_max_left X Z]) (by linarith [le_max_left X Z, le_max_right X Z])
    have := hl hMaxEqLtMaxOfLtLeft hMaxEqLtMaxOfLtLeft_2 hle
    linarith
  · rcases hM with rfl | rfl | rfl
    · have hZ2 : Z ≤ 2 * Y := by linarith
      have := hl hZImpl hY hZ2
      rw [max_eq_right hMLeZ]
      linarith
    · have hX2 : X ≤ 2 * Z := by linarith
      have hZ2 : Z ≤ 2 * X := by linarith
      have h1 := hl hX hZImpl hX2
      have h3 := hl hZImpl hX hZ2
      rcases le_total X Z with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have hX2 : X ≤ 2 * Y := by linarith
      have := hl hX hY hX2
      rw [max_eq_left extInProof_17]
      linarith
  · rcases hM with rfl | rfl | rfl <;> linarith

theorem mIdentity_49 {A B C o p m : ℕ} (k : Fin 3) (ho : ![A, B, C] k = o) (hp : ![B, A, A] k = p)
    (hA : A ≤ o) (hB : B ≤ o) (hC : C ≤ o) (he : o = p + m) (u1 : min A B ≤ C) (primrecGtUnpair : min C A ≤ B)
    (wittVector : min C B ≤ A) :
    A + B + C ≤ m + 3 * min A C ∧ min A C ≤ p ∧ (A = C → B = C → m = 0) := by
  fin_cases k <;> simp at ho hp <;> omega

theorem valuationIdentityIdentity_91 (v : HeightOneSpectrum (𝓞 F)) (a b c : 𝓞 F) (k : Fin 3) :
    valuationIdentity v (![a, b, c] k) = ![valuationIdentity v a, valuationIdentity v b, valuationIdentity v c] k := by
  fin_cases k <;> rfl

theorem finCasesEq_29 (w : InfinitePlace F) (a b c : 𝓞 F) (k : Fin 3) :
    w ((![a, b, c] k : 𝓞 F) : F) = ![w (a : F), w (b : F), w (c : F)] k := by
  fin_cases k <;> rfl

theorem finCasesEq_21 (X Y Z : ℝ) (k : Fin 3) : ![X, Y, Z] k = X ∨ ![X, Y, Z] k = Y ∨ ![X, Y, Z] k = Z := by
  fin_cases k <;> simp

end NumberFieldHeightOneSpectrum_6

open NumberFieldHeightOneSpectrum_6 in
theorem hjDsimp : NumberFieldHeightOneSpectrum_6 := by
  intro F _ _ x θ a b S j m j' hB hS hj hj'
  dsimp only
  obtain ⟨hxe, hNeInProof⟩ := hB.eq
  have ha : a ≠ 0 := fun h => hNeInProof (by simp [h])
  have hb : b ≠ 0 := fun h => hNeInProof (by simp [h])
  have hc : a + b ≠ 0 := fun h => hNeInProof (by simp [h])
  have hcF : ((a + b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hc
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hx : x = (a : F) / ((a + b : 𝓞 F) : F) := eq_div_of_mul_eq hcF hxe
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hDPos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hIsRatBound : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hSb : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hSc : ∀ v : HeightOneSpectrum (𝓞 F), a + b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_left _ _ h)
  have hNa := valuationIdentityEqLog ha S hIsRatBound
  rw [logEqInfinitePlace_3 ha] at hNa
  have hMulIdentityEqSqrt := valuationIdentityEqLog hb S hSb
  rw [logEqInfinitePlace_3 hb] at hMulIdentityEqSqrt
  have hNBound_5 := valuationIdentityEqLog hc S hSc
  rw [logEqInfinitePlace_3 hc] at hNBound_5
  have hMultiplicity := valuationIdentityEqLog hNeInProof S (fun v h => (hS v).2 h)
  rw [logEqInfinitePlace_3 hNeInProof] at hMultiplicity
  have hpa : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => w.pos_iff.mpr haF
  have hpb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => w.pos_iff.mpr hbF
  have hpc : ∀ w : InfinitePlace F, 0 < w ((a + b : 𝓞 F) : F) := fun w => w.pos_iff.mpr hcF
  have hValuationIdentityIdentity_28 : ∑ v ∈ S, (valuationIdentity v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) := by
    rw [hMultiplicity, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : ((a * b * (a + b) : 𝓞 F) : F) = (a : F) * (b : F) * ((a + b : 𝓞 F) : F) := by push_cast; ring
    rw [e, map_mul, map_mul, Real.log_mul (mul_pos (hpa w) (hpb w)).ne' (hpc w).ne',
      Real.log_mul (hpa w).ne' (hpb w).ne']
    ring
  have hunitInProof_7 := Arithmetic.F.finrankCastPos_2 F a (a + b) hc
  unfold Arithmetic.F.normFinrank at hunitInProof_7
  rw [logEqInfinitePlace_3 hc] at hunitInProof_7
  have hmax : ∀ w : InfinitePlace F, Real.log (w ((a + b : 𝓞 F) : F)) +
      Real.log (max 1 (w ((a : F) / ((a + b : 𝓞 F) : F)))) =
      Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    intro w
    have e : max 1 (w ((a : F) / ((a + b : 𝓞 F) : F))) =
        max (w (a : F)) (w ((a + b : 𝓞 F) : F)) / w ((a + b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpc w).le, div_self (hpc w).ne', max_comm]
    rw [e, Real.log_div (lt_max_of_lt_left (hpa w)).ne' (hpc w).ne']
    ring
  have hlocMon : d * AbcStatement.ht ((a : F) / ((a + b : 𝓞 F) : F)) + Real.log (Ideal.absNorm (Ideal.span {a, a + b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [hunitInProof_7, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_add, hmax w]
  have hspanImpl : Ideal.span {a, a + b} ≠ ⊥ := by
    intro h
    have hm : a + b ∈ Ideal.span {a, a + b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hc hm
  have hG := multiplicityEqLog hspanImpl S
    (fun v hvImpl => hSc v ((Ideal.dvd_iff_le.mp hvImpl) (Ideal.subset_span (by simp))))
  have hmult : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {a, a + b}) = min (valuationIdentity v a) (valuationIdentity v (a + b)) := by
    intro v
    have h1 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h2 : Ideal.span {a + b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h2]
    rfl
  simp only [hmult] at hG
  have hkeyImpl : ∀ v ∈ S, (valuationIdentity v a + valuationIdentity v b + valuationIdentity v (a + b) ≤ m v + 3 * min (valuationIdentity v a) (valuationIdentity v (a + b))) ∧
      min (valuationIdentity v a) (valuationIdentity v (a + b)) ≤ valuationIdentity v (![b, a, a] (j v)) ∧
      (valuationIdentity v a = valuationIdentity v (a + b) → valuationIdentity v b = valuationIdentity v (a + b) → m v = 0) := by
    intro v hvImpl
    obtain ⟨h1, h2⟩ := hj v hvImpl
    have u1 := minLeValuationIdentity v ha hb hc
    have primrecGtUnpair : min (valuationIdentity v (a + b)) (valuationIdentity v a) ≤ valuationIdentity v b := by
      have h := minLeValuationIdentity v hc (neg_ne_zero.mpr ha) (by rw [show a + b + -a = b by ring]; exact hb)
      rwa [valuationIdentityIdentity_6, show a + b + -a = b by ring] at h
    have wittVector : min (valuationIdentity v (a + b)) (valuationIdentity v b) ≤ valuationIdentity v a := by
      have h := minLeValuationIdentity v hc (neg_ne_zero.mpr hb) (by rw [show a + b + -b = a by ring]; exact ha)
      rwa [valuationIdentityIdentity_6, show a + b + -b = a by ring] at h
    exact mIdentity_49 (j v) (valuationIdentityIdentity_91 v a b (a + b) (j v)).symm (valuationIdentityIdentity_91 v b a a (j v)).symm
      (h1 0) (h1 1) (h1 2) h2 u1 primrecGtUnpair wittVector
  have hOverBound : ∀ w : InfinitePlace F,
      θ - 4 ≤ Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) ∧
      3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8 ≤
        Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ∧
      Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ 3 * θ := by
    intro w
    have hZLeAdd : w ((a + b : 𝓞 F) : F) ≤ w (a : F) + w (b : F) := by
      push_cast; exact addBound_88 w _ _
    have hYLeAdd : w (b : F) ≤ w ((a + b : 𝓞 F) : F) + w (a : F) := by
      have h := subLeMax w ((a + b : 𝓞 F) : F) (a : F)
      rwa [show ((a + b : 𝓞 F) : F) - (a : F) = (b : F) by push_cast; ring] at h
    have hXLeAdd : w (a : F) ≤ w ((a + b : 𝓞 F) : F) + w (b : F) := by
      have h := subLeMax w ((a + b : 𝓞 F) : F) (b : F)
      rwa [show ((a + b : 𝓞 F) : F) - (b : F) = (a : F) by push_cast; ring] at h
    have hθ : ∀ z : 𝓞 F, 0 < w (z : F) → varLocalHeight z ≤ θ → Real.log (w (z : F)) ≤ θ := fun z hz hl =>
      (Real.log_le_log hz ((houseBound w _).trans (le_max_right 1 _))).trans hl
    have hM : w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (a : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (b : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w ((a + b : 𝓞 F) : F) := by
      rw [finCasesEq_29]; exact finCasesEq_21 _ _ _ _
    have hgeImpl : θ - 3 ≤ Real.log (max (w (a : F)) (w (b : F))) := by
      have h := Real.log_le_log (Real.exp_pos _) (hB.ge w)
      rwa [Real.log_exp] at h
    exact subLeLog_4 (hpa w) (hpb w) (hpc w) hZLeAdd hYLeAdd hXLeAdd (hθ a (hpa w) hB.le.1)
      (hθ b (hpb w) hB.le.2.1) (hθ (a + b) (hpc w) hB.le.2.2.1) hM (hj' w 0) (hj' w 1) (hj' w 2) hgeImpl
  have SubDegCondition : d * (θ - 4) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hOverBound w).1 (hmn w)
  have countInProof : 3 * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) -
      d * 8 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (hOverBound w).2.1 (hmn w)
    calc _ = (w.mult : ℝ) * (3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have matrixFromBlocks : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤
      d * (3 * θ) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (hOverBound w).2.2 (hmn w)
    calc _ = (w.mult : ℝ) * (Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
          (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F)))) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have K1 : ∑ v ∈ S, ((min (valuationIdentity v a) (valuationIdentity v (a + b)) : ℕ) : ℝ) * eNNRealLeMetric v ≤
      ∑ v ∈ S, (valuationIdentity v (![b, a, a] (j v)) : ℝ) * eNNRealLeMetric v := by
    refine Finset.sum_le_sum fun v hvImpl => mul_le_mul_of_nonneg_right ?_ (ordNonneg v)
    exact_mod_cast (hkeyImpl v hvImpl).2.1
  have K2 : ∑ v ∈ S, (valuationIdentity v a : ℝ) * eNNRealLeMetric v + ∑ v ∈ S, (valuationIdentity v b : ℝ) * eNNRealLeMetric v +
      ∑ v ∈ S, (valuationIdentity v (a + b) : ℝ) * eNNRealLeMetric v ≤
      ∑ v ∈ S, (m v : ℝ) * eNNRealLeMetric v + 3 * ∑ v ∈ S, ((min (valuationIdentity v a) (valuationIdentity v (a + b)) : ℕ) : ℝ) * eNNRealLeMetric v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hvImpl => ?_
    have h : ((valuationIdentity v a + valuationIdentity v b + valuationIdentity v (a + b) : ℕ) : ℝ) ≤ ((m v + 3 * min (valuationIdentity v a) (valuationIdentity v (a + b)) : ℕ) : ℝ) := by
      exact_mod_cast (hkeyImpl v hvImpl).1
    have h' := mul_le_mul_of_nonneg_right h (ordNonneg v)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    calc _ = ((valuationIdentity v a : ℝ) + valuationIdentity v b + valuationIdentity v (a + b)) * eNNRealLeMetric v := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hValuationIdentityIdentity_28]
    linarith
  ·
    have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) = v.intValuation a / v.intValuation (a + b) ∧
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) = v.intValuation b / v.intValuation (a + b) := by
      intro v
      have e : (a : F) / ((a + b : 𝓞 F) : F) - 1 = ((-b : 𝓞 F) : F) / ((a + b : 𝓞 F) : F) := by
        rw [div_sub_one hcF]
        congr 1
        push_cast
        ring
      rw [e, map_div₀, map_div₀]
      refine ⟨?_, ?_⟩ <;>
        simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
    have hNS : ∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ S := by
      intro v hvImpl
      by_contra hvSImpl
      have h := mt (hS v).2 hvSImpl
      have h3 : a + b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
      have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
      have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
      rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
      obtain ⟨e1, e2⟩ := hvx v
      rw [e1, e2, h1, h2, h3, div_one] at hvImpl
      simp at hvImpl
    have hpos : ∀ v ∈ S, 1 ≤ m v → (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) := by
      intro v hvImpl hm
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨e1, e2⟩ := hvx v
      have hcvImpl : v.intValuation (a + b) ≠ 0 := v.intValuation_ne_zero _ hc
      rw [e1, div_eq_one_iff_eq hcvImpl, v.intValuation_eq_exp_neg_multiplicity ha,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h1
      rw [e2, div_eq_one_iff_eq hcvImpl, v.intValuation_eq_exp_neg_multiplicity hb,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h2
      have := (hkeyImpl v hvImpl).2.2 (by unfold valuationIdentity; omega) (by unfold valuationIdentity; omega)
      omega
    have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}.Finite :=
      S.finite_toSet.subset fun v hvImpl => hNS v hvImpl
    have hLogarithmicRadicalEqBy : d * AbcStatement.logarithmicRadical ((a : F) / ((a + b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      unfold AbcStatement.logarithmicRadical
      rw [← hd, mul_comm, div_mul_cancel₀ _ hDPos.ne']
      rfl
    rw [hLogarithmicRadicalEqBy, finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ v ∈ S, ((min (m v) 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S.filter (fun v => 1 ≤ m v), eNNRealLeMetric v := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [Nat.min_eq_right h]; simp
          · have h0 : m v = 0 := by omega
            simp [h0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hvImpl => by
            rw [Finset.mem_filter] at hvImpl
            rw [Set.Finite.mem_toFinset]
            exact hpos v hvImpl.1 hvImpl.2) (fun v _ _ => ordNonneg v)
  ·
    classical
    have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := by
      intro h
      have hN := NumberField.absNorm_differentIdeal F (𝓞 F)
      rw [h, Ideal.absNorm_bot] at hN
      exact NumberField.discr_ne_zero F (Int.natAbs_eq_zero.mp hN.symm)
    have hT := Ideal.finite_factors (I := differentIdeal ℤ (𝓞 F)) hD
    have hSLeMul_2 := multiplicityEqLog hD (S ∪ hT.toFinset)
      (fun v hvImpl => Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact hvImpl))
    calc ∑ v ∈ S, (multiplicityAsIdeal v : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S ∪ hT.toFinset, (multiplicityAsIdeal v : ℝ) * eNNRealLeMetric v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (ordNonneg v))
      _ = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := hSLeMul_2
      _ = d * cfInProof F := by
          rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
          unfold cfInProof
          rw [← hd, mul_comm, div_mul_cancel₀ _ hDPos.ne']

end Arithmetic.Flat.SlopeTwoReduction
