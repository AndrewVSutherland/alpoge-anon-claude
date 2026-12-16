import P.NumberFieldAbc.HasseDerivatives.ExistsLift

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open Polynomial Arithmetic.One

namespace ArithmeticVariantsCondition_11

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem monicEqN [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeInProof n g).Monic ∧ (derivativeInProof n g).natDegree = n := by
  have hc : ∀ m, (derivativeInProof n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [derivativeInProof, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (derivativeInProof n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (derivativeInProof n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have hdegImpl : (derivativeInProof n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdegImpl, hn], hdegImpl⟩

theorem monicEqN_2 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeffMemAdd_4 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ rangeCoeff_2 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem sMemAdd_2 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ rangeCoeff_2 n (derivativeInProof n g)) :
    s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem sMemAdd {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ rangeCoeff_2 (n + 1) g := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeffEqZero_6 [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeffMemAdd_4 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem powerSeriesIdentity_9 {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * powerSeriesCoeff s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [powerSeriesCoeff]
    field_simp

theorem powerSeriesIdentity_22 (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]

theorem derivativeEqRange (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem sumLeCard_4 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem factorialEqOne_3 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (hmdImpl : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmdImpl
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end ArithmeticVariantsCondition_11

theorem hunitPowerSeries : ArithmeticVariantsCondition_11 := by
  intro hCB hUInclusion hIdealIdentity hNCImpl scaleInProof_5 L _ _ _ w d n hnd hna hdfImpl hB g hg hdegImpl hS x hx hx0
  have hmdImpl := ArithmeticVariantsCondition_11.monicEqN hg hdegImpl
  have hDerivativeIdentity_12 : PowerSeriesCoeffCondition_2 w n (derivativeInProof n g) :=
    fun s hs => hS s (ArithmeticVariantsCondition_11.sMemAdd_2 hs)
  have hunit : ∀ s ∈ rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := hdegImpl ▸ hg.coeff_natDegree
  have hPowerSeriesDistinct_3 : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (ArithmeticVariantsCondition_11.coeffEqZero_6 hg hdegImpl hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, valuationAlgebraMap_5, hc, hcvImpl⟩ := scaleInProof_5 L w n g x hg hdegImpl hunit hx
  have hjaImpl : w (powerSeriesCoeff a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, powerSeriesCoeff]
    · exact hB _ hmdImpl.1 hmdImpl.2 hDerivativeIdentity_12 a (ha.resolve_left ha0) ha0
  have ha1Impl : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * powerSeriesCoeff a := by
    refine ArithmeticVariantsCondition_11.powerSeriesIdentity_9 fun h0 => ?_
    by_contra ha0
    exact hUInclusion L _ a hmdImpl.1 (ArithmeticVariantsCondition_11.coeffEqZero_6 hmdImpl.1 hmdImpl.2 fun s hs => (hDerivativeIdentity_12 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy valuationAlgebraMap_5
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact hjaImpl
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (powerSeriesCoeff ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hknImpl : k = n + 1
    · subst hknImpl
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [powerSeriesCoeff]
    have hk' : k ≤ n := by omega
    by_cases hTotalDegreeLePow : (hasseDeriv k g).eval a = 0
    · rw [hTotalDegreeLePow]
      simp [powerSeriesCoeff]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (ArithmeticVariantsCondition_11.coeffMemAdd_4 g (by omega))).2
    · have hcmImpl := ArithmeticVariantsCondition_11.monicEqN_2 n k g
      exact hB _ hcmImpl.1 hcmImpl.2 (fun s hs => hS s (ArithmeticVariantsCondition_11.sMemAdd hk' hs)) _
        (hcvImpl ha0 k hk') hTotalDegreeLePow
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have logHeightLeFinrank : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [ArithmeticVariantsCondition_11.powerSeriesIdentity_22, hx, map_zero]
  have hNeInProof : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨hG1Impl, differentiableAtInProof_33, hFinrankEqBy_11, hfarImpl, hCoeffMemSubring⟩ := hNCImpl L w (g.map PowerSeries.constantCoeff) _ _ logHeightLeFinrank hNeInProof
    fun b hb => by rw [hsub]; exact valuationAlgebraMap_5 b hb
  rw [hsub] at hG1Impl differentiableAtInProof_33 hfarImpl hCoeffMemSubring
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [hCoeffMemSubring, hasseDeriv_map, ArithmeticVariantsCondition_11.powerSeriesIdentity_22]
  have hRenameIdentity : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [differentiableAtInProof_33]
    exact mul_ne_zero hy0 hFinrankEqBy_11
  have hfac : w ((n + 1).factorial : L) = 1 := ArithmeticVariantsCondition_11.factorialEqOne_3 w hna hnd hdfImpl
  have hzDImpl : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k hRenameIdentity hG1Impl hfarImpl).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := hIdealIdentity L g a y hx hy0 hc
  rw [hdegImpl] at hT
  simp only [hz] at hT
  rw [← ArithmeticVariantsCondition_11.derivativeEqRange G (n + 1) hRenameIdentity] at hT
  have hjy : w (powerSeriesCoeff y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * powerSeriesCoeff y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine ArithmeticVariantsCondition_11.sumLeCard_4 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (powerSeriesCoeff ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (hzDImpl k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * powerSeriesCoeff y :=
      ArithmeticVariantsCondition_11.powerSeriesIdentity_9 fun h => absurd h hy0
  have hLogLeLx : powerSeriesCoeff (a + y) =
      (PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 y * powerSeriesCoeff y) / PowerSeries.coeff 0
          (a + y) := by
    rw [powerSeriesCoeff, map_add, ha1Impl, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos hPowerSeriesDistinct_3
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [hLogLeLx, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa hjaImpl (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy hjy (w.nonneg _) hxpos.le).trans (mul_one _).le

end Arithmetic.Variants.Toolkit.SymbolBound

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open Polynomial Arithmetic.One

private lemma evalEqRange_3 {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma powerSeriesIdentity_17 {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * powerSeriesCoeff y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * powerSeriesCoeff c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [powerSeriesCoeff, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem powerSeriesCoeff_2 : PowerSeriesEvalCondition := by
  intro L _ g a y hg hy hc
  have hsum := evalEqRange_3 g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [powerSeriesIdentity_17 _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end Arithmetic.Variants.Toolkit.SymbolBound

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound

open Finset

private theorem sumLtM {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem existsRangeExistsMaxImage {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have hMatrixBound_9 : w (t N) ≤ w (t m) := hmax N (by simp)
  have hMPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) hMatrixBound_9
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hMPos
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      sumLtM hna _ t hMPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hrestImpl : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hrestImpl, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, injRingHom⟩ := key
  have hKNeIdeal : k ≠ m := ne_of_mem_erase hk
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have hk0Impl : t k ≠ 0 := fun h => by simp [h] at injRingHom; linarith
  rcases lt_or_gt_of_ne hKNeIdeal with h | h
  · exact ⟨k, m, h, hmN, hk0Impl, hm0, injRingHom⟩
  · exact ⟨m, k, h, hkN, hm0, hk0Impl, injRingHom.symm⟩

private theorem denDivisibility_6 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (hvImpl : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact hvImpl h
  · exact hn h

theorem posMulNeZero : AbsoluteValuePrimeCondition_2 := by
  intro L _ w q N c e y hq hLogBound_45 hna hy cardInProof_126 hsum hvalImpl
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, isIntegralAdjoin_72, ha0, hb0Impl, heq⟩ :=
    existsRangeExistsMaxImage hna N (fun k => c k * y ^ k) (mul_ne_zero cardInProof_126 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hb0Impl
  obtain ⟨hda, hwa⟩ := hvalImpl a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hvalImpl (a + n + 1) isIntegralAdjoin_72 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), denDivisibility_6 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hpowImpl : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), hpowImpl,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end Arithmetic.Variants.Toolkit.SymbolBound

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
open Polynomial

namespace PowerSeriesMonicCondition

variable {L : Type} [Field L]

theorem orderEqMul {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end PowerSeriesMonicCondition

open PowerSeriesMonicCondition in
theorem hunitOrder : PowerSeriesMonicCondition := by
  intro L _ P y hP hunit oneLeExpExp hy
  by_contra h0
  set m := y.order.toNat
  have hymImpl : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [hymImpl, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have hPowerSeriesDistinct : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := orderEqMul (hPowerSeriesDistinct k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) hymImpl k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk hNeInProof
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm hNeInProof)
      apply PowerSeries.coeff_of_lt_order
      rw [orderEqMul (hPowerSeriesDistinct k hk) hymImpl k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [oneLeExpExp, map_zero] at key
  exact key rfl

end Arithmetic.Variants.Toolkit.SymbolBound

end

end
