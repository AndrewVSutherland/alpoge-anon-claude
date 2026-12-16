import P.AbcPolynomialMethod.FinalStage.ArithmeticVariantsCondition2

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open Polynomial NumberFieldAbc.FinalStage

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

theorem coeffMemAdd_4 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ FinalStage.rangeCoeff_2 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [FinalStage.rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem sMemAdd_2 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ FinalStage.rangeCoeff_2 n (derivativeInProof n g)) :
    s ∈ FinalStage.rangeCoeff_2 (n + 1) g := by
  simp only [FinalStage.rangeCoeff_2, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem sMemAdd {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ FinalStage.rangeCoeff_2 n (aevalDerivative n k g)) : s ∈ FinalStage.rangeCoeff_2 (n + 1) g := by
  simp only [FinalStage.rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeffEqZero_6 [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ FinalStage.rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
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
    eval_map, eval₂_at_apply]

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
  have hunit : ∀ s ∈ FinalStage.rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (hS s hs).1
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

end ExplicitBounds.NumberFieldAbc.SymbolBound
