module
public import P.EffectiveHeightBounds.FormHeights.RangeSupAlgebraMap
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition4

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

private theorem mulLeK {b a : ℕ} {X k : ℝ} (hb : b ≤ a) (hX : 0 ≤ X)
    (hk : (a : ℝ) * X ≤ k) : (b : ℝ) * X ≤ k :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hX) hk

theorem algebraMapInProof_33 {A R : ℕ → ℕ → ℕ → ℕ} {algebraMapInProof : ℕ → ℕ} (hS : ComputableCondition_6 A)
    (hR : ComputableCondition_10 R) (hL : NumberFieldFinrankCondition_65 algebraMapInProof) (hP : NumberFieldFinitePlaceCondition_32) (hSub : NumberFieldFinrankCondition_200)
    (hH : AlgebraMapNumberFieldCondition) (hC : LogCondition_26) : ComputableCondition_9 (rangeSupAlgebraMap A R algebraMapInProof) := by
  intro n e d t hn K _ _ hd α P hnd hdegImpl k hk w i hi
  obtain ⟨hA0Impl, hAD⟩ := unfoldLogNonneg.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hByIdentity_159 : 0 ≤ formHeightCoeff e α P := by
    simp only [formHeightCoeff]; exact add_nonneg hA0Impl (Finset.sum_nonneg fun l _ => (unfoldLogNonneg.1 K _ _).1)
  set X : ℝ := 1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hd1Impl : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have aevalCoeff_5 : ((rangeSup_5 R n e d : ℝ) + 1) * X ≤ k := by
    have h := mulLeK (b := rangeSup_5 R n e d + 1) (by simp only [rangeSupAlgebraMap]; omega) (by linarith) hk
    push_cast at h; exact h
  obtain ⟨m, ι, hinj, hMulIdentity_214, hsupp, hsum, hy0, hu0, hValuationLeOne⟩ := hSub R hR K n e d hd α P hnd hdegImpl k aevalCoeff_5 ⟨i, hi⟩
  obtain ⟨analyticAtInProof, rfl⟩ := hsupp i hi
  obtain ⟨isPrimeMemOrMem, hhy, uInProof_2, ⟨T, hT, cardInProof_125⟩, primeFactorsInProof_7, -, hE0, hEX⟩ :=
    hH algebraMapInProof hL K n e d hd hn α P hnd hdegImpl k m ι hinj hMulIdentity_214
  set y := evalInProof_11 α P ι k with hy
  set E := logInProof_86 e α P k with hE
  have hm1 : 1 ≤ m := analyticAtInProof.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ affineHeight α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ algebraMapInProof d from Nat.cast_nonneg _]
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have polynomialPadicAlgCl_2 : arithmeticRoth_71 (rangeSup_6 A n d t) (algebraMapInProof d) n e d t ≤ rangeSupAlgebraMap A R algebraMapInProof n e d t := by
    simp only [rangeSupAlgebraMap]; omega
  have hSubmoduleIdentity_3 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    have h := (hC _ _ (algebraMapInProof d) n e d t 1 k X E 0 (affineHeight α) 0 0 polynomialPadicAlgCl_2 hk hd1Impl le_rfl (by omega) hX1 hE0 le_rfl
      (by linarith) isPrimeMemOrMem (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < w (∑ l, y l) := InfinitePlace.pos_iff.mpr hu0
  have uniformPoints_2 : 0 < w (y analyticAtInProof) := InfinitePlace.pos_iff.mpr (hy0 analyticAtInProof)
  have hNl : w (y analyticAtInProof) ≤ infiniteNorm w y := le_ciSup (f := fun j => w (y j)) (Set.finite_range _).bddAbove analyticAtInProof
  have hNpos : 0 < infiniteNorm w y := lt_of_lt_of_le uniformPoints_2 hNl
  set Λ := Real.log (infiniteNorm w y / w (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    rcases le_or_gt Λ 0 with hValueNonneg_23 | hValueNonneg_23
    · linarith
    have hm2Impl : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : infiniteNorm w y = w (∑ l, y l) := by
        simp only [infiniteNorm, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at hValueNonneg_23
      exact lt_irrefl _ hValueNonneg_23
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    have hCombIdentity := hC _ _ (algebraMapInProof d) n e d t m k X E 0 (affineHeight α) (affineHeight y) (Real.log (idealAbsNorm T)) polynomialPadicAlgCl_2 hk hd1Impl hm1 hmn
      hX1 hE0 le_rfl (by linarith) isPrimeMemOrMem hhy uInProof_2 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * listHeightLog (succInProof (K := K) m) <
        affineHeight (fun j : Fin m => x j.succ) := by
      rw [hxs, listHeightUnfold K m]
      have hle : A m d (4 * d * (t + 1)) ≤ rangeSup_6 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ rangeSup_6 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (rangeSup_6 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < affineHeight y := hCombIdentity.1 hm2Impl
    obtain ⟨infinitePlaceInProof_42, submoduleZMod_2, hLinearIndependentGt, hAddBound_28⟩ := hP K m hm2Impl y hy0 hu0 T hT w
    have hs1 := hS m d (4 * d * (t + 1)) hm2Impl K hd x hx0 hValuationLeOne hAs T infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt
    rw [hxs] at hs1
    have hFinrankLeFactorial : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [hFinrankLeFactorial] at hAddBound_28 hs1
    have hd0Impl : (0 : ℝ) < d := by exact_mod_cast hd1Impl
    have hAlgebraMapNeIsFractionRing : (d : ℝ) ≠ 0 := hd0Impl.ne'
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have hq0Impl : q ≠ 0 := by rw [hq]; positivity
    have h1 : (w.mult : ℝ) / d * Λ ≤ affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * affineHeight y = m * affineHeight y + affineHeight y / q := by ring
      linarith
    have h2 : (w.mult : ℝ) * Λ ≤ d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (idealAbsNorm T) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hd0Impl.le
      have e2 : (d : ℝ) * ((w.mult : ℝ) / d * Λ) = w.mult * Λ := by field_simp
      have e3Impl : (d : ℝ) * (affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / d)) =
          d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (idealAbsNorm T) := by field_simp
      linarith
    have h4 : Λ ≤ (w.mult : ℝ) * Λ := le_mul_of_one_le_left hValueNonneg_23.le InfinitePlace.one_le_mult
    linarith [hCombIdentity.2]
  have key : w (α (ι analyticAtInProof)) ^ k * Real.exp (-(d * E)) ≤ infiniteNorm w y := by
    have h1 : w (y analyticAtInProof) = w ((P (ι analyticAtInProof)).eval (k : K)) * w (α (ι analyticAtInProof)) ^ k := by
      simp only [hy, evalInProof_11, map_mul, map_pow]
    calc w (α (ι analyticAtInProof)) ^ k * Real.exp (-(d * E)) ≤ w (α (ι analyticAtInProof)) ^ k * w ((P (ι analyticAtInProof)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (primeFactorsInProof_7 w analyticAtInProof) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (y analyticAtInProof) := by rw [h1]; ring
      _ ≤ infiniteNorm w y := hNl
  have hwu : w (∑ l, y l) = infiniteNorm w y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos hNpos hu)]; field_simp
  rw [hwu]
  calc w (α (ι analyticAtInProof)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α)
      ≤ w (α (ι analyticAtInProof)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (w (α (ι analyticAtInProof)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ infiniteNorm w y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


open Classical in
theorem algebraMapInProof_44 {A R : ℕ → ℕ → ℕ → ℕ} {algebraMapInProof : ℕ → ℕ} (hS : ComputableCondition_6 A)
    (hR : ComputableCondition_10 R) (hL : NumberFieldFinrankCondition_65 algebraMapInProof) (hP : NumberFieldFinitePlaceCondition_34) (hSub : NumberFieldFinrankCondition_200)
    (hH : AlgebraMapNumberFieldCondition) (hC : LogCondition_26) : ComputableCondition_53 (rangeSupAlgebraMap A R algebraMapInProof) := by
  intro n e d t hn K _ _ hd α P hnd hdegImpl v k hk i hi
  obtain ⟨hA0Impl, hAD⟩ := unfoldLogNonneg.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightLog] at hAD; linarith
  have hByIdentity_159 : 0 ≤ formHeightCoeff e α P := by
    simp only [formHeightCoeff]; exact add_nonneg hA0Impl (Finset.sum_nonneg fun l _ => (unfoldLogNonneg.1 K _ _).1)
  set Y : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with differentiableOnBall_3
  have hY0Impl : 0 ≤ Y := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  set X : ℝ := 1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)| + Y with hX
  have hX1 : 1 ≤ X := by linarith
  have hd1Impl : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have aevalCoeff_5 : ((rangeSup_5 R n e d : ℝ) + 1) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) ≤ k := by
    have h := mulLeK (b := rangeSup_5 R n e d + 1) (by simp only [rangeSupAlgebraMap]; omega) (by linarith) hk
    push_cast at h
    have h' : ((rangeSup_5 R n e d : ℝ) + 1) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) ≤
        ((rangeSup_5 R n e d : ℝ) + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨m, ι, hinj, hMulIdentity_214, hsupp, hsum, hy0, hu0, hValuationLeOne⟩ := hSub R hR K n e d hd α P hnd hdegImpl k aevalCoeff_5 ⟨i, hi⟩
  obtain ⟨analyticAtInProof, rfl⟩ := hsupp i hi
  obtain ⟨isPrimeMemOrMem, hhy, uInProof_2, ⟨T, hT, cardInProof_125⟩, -, basisInProof_18, hE0, hEX⟩ :=
    hH algebraMapInProof hL K n e d hd hn α P hnd hdegImpl k m ι hinj hMulIdentity_214
  set y := evalInProof_11 α P ι k with hy
  set E := logInProof_86 e α P k with hE
  have hm1 : 1 ≤ m := analyticAtInProof.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ affineHeight α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ algebraMapInProof d from Nat.cast_nonneg _]
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hLogEqBy_44 : E ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) + (1 + e) * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 hY0Impl]
  have hSubmoduleDistinct : E + Y ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) + Y + e * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 hY0Impl]
  have polynomialPadicAlgCl_2 : arithmeticRoth_71 (rangeSup_6 A n d t) (algebraMapInProof d) n e d t ≤ rangeSupAlgebraMap A R algebraMapInProof n e d t := by
    simp only [rangeSupAlgebraMap]; omega
  have hSubmoduleIdentity_3 : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    have h := (hC _ _ (algebraMapInProof d) n e d t 1 k X E 0 (affineHeight α) 0 0 polynomialPadicAlgCl_2 hk hd1Impl le_rfl (by omega) hX1 hE0 le_rfl
      (by linarith) isPrimeMemOrMem (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < v (∑ l, y l) := FinitePlace.pos_iff.mpr hu0
  have uniformPoints_2 : 0 < v (y analyticAtInProof) := FinitePlace.pos_iff.mpr (hy0 analyticAtInProof)
  have hNl : v (y analyticAtInProof) ≤ finiteNorm v y := le_ciSup (f := fun j => v (y j)) (Set.finite_range _).bddAbove analyticAtInProof
  have hNpos : 0 < finiteNorm v y := lt_of_lt_of_le uniformPoints_2 hNl
  set Λ := Real.log (finiteNorm v y / v (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * affineHeight α := by
    rcases le_or_gt Λ 0 with hValueNonneg_23 | hValueNonneg_23
    · linarith
    have hm2Impl : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : finiteNorm v y = v (∑ l, y l) := by
        simp only [finiteNorm, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at hValueNonneg_23
      exact lt_irrefl _ hValueNonneg_23
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    obtain ⟨infinitePlaceInProof_42, submoduleZMod_2, hLinearIndependentGt, hAddBound_28, hnorm⟩ := hP K m hm2Impl y hy0 hu0 T hT v
    have hd0Impl : (0 : ℝ) < d := by exact_mod_cast hd1Impl
    have hAlgebraMapNeIsFractionRing : (d : ℝ) ≠ 0 := hd0Impl.ne'
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hCardEqBy_4 : Y ≤ 4 * d * m * Y := by
      have hFinrankEqFinrankPos : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
      have idealInProof_67 : (1 : ℝ) ≤ 4 * d * m := by
        calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * d * m := by gcongr
      exact le_mul_of_one_le_left hY0Impl idealInProof_67
    have hCombIdentity := hC _ _ (algebraMapInProof d) n e d t m k X E Y (affineHeight α) (affineHeight y) (Real.log (idealAbsNorm (insert v T))) polynomialPadicAlgCl_2 hk
      hd1Impl hm1 hmn hX1 hE0 hY0Impl hSubmoduleDistinct isPrimeMemOrMem hhy uInProof_2 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * listHeightLog (succInProof (K := K) m) <
        affineHeight (fun j : Fin m => x j.succ) := by
      rw [hxs, listHeightUnfold K m]
      have hle : A m d (4 * d * (t + 1)) ≤ rangeSup_6 A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ rangeSup_6 A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (rangeSup_6 A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < affineHeight y := hCombIdentity.1 hm2Impl
    have hs1 := hS m d (4 * d * (t + 1)) hm2Impl K hd x hx0 hValuationLeOne hAs _ infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt
    rw [hxs] at hs1
    have hFinrankLeFactorial : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [hFinrankLeFactorial] at hAddBound_28 hs1
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have hq0Impl : q ≠ 0 := by rw [hq]; positivity
    have h1 : Λ / d ≤ affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (idealAbsNorm (insert v T)) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * affineHeight y = m * affineHeight y + affineHeight y / q := by ring
      linarith
    have h2 : Λ ≤ d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (idealAbsNorm (insert v T)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hd0Impl.le
      have e2 : (d : ℝ) * (Λ / d) = Λ := by field_simp
      have e3Impl : (d : ℝ) * (affineHeight y / q + (m.choose 2 : ℝ) * (Real.log (idealAbsNorm (insert v T)) / d)) =
          d * affineHeight y / q + (m.choose 2 : ℝ) * Real.log (idealAbsNorm (insert v T)) := by field_simp
      linarith
    linarith [hCombIdentity.2]
  have key : v (α (ι analyticAtInProof)) ^ k * Real.exp (-(d * E)) ≤ finiteNorm v y := by
    have h1 : v (y analyticAtInProof) = v ((P (ι analyticAtInProof)).eval (k : K)) * v (α (ι analyticAtInProof)) ^ k := by
      simp only [hy, evalInProof_11, map_mul, map_pow]
    calc v (α (ι analyticAtInProof)) ^ k * Real.exp (-(d * E)) ≤ v (α (ι analyticAtInProof)) ^ k * v ((P (ι analyticAtInProof)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (basisInProof_18 v analyticAtInProof) (pow_nonneg (apply_nonneg _ _) _)
      _ = v (y analyticAtInProof) := by rw [h1]; ring
      _ ≤ finiteNorm v y := hNl
  have hvu : v (∑ l, y l) = finiteNorm v y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos hNpos hu)]; field_simp
  rw [hvu]
  calc v (α (ι analyticAtInProof)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α)
      ≤ v (α (ι analyticAtInProof)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (v (α (ι analyticAtInProof)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ finiteNorm v y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


theorem algebraMapInProof_37 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) (hP : NumberFieldFinitePlaceCondition_32)
    (hSub : NumberFieldFinrankCondition_200) (hH : AlgebraMapNumberFieldCondition) (hC : LogCondition_26) : ComputableCondition_48 :=
  fun n e d t hn => ⟨_, algebraMapInProof_33 hS (computableConditionAlgebraMap hS)
    finrankCastPos_3 hP hSub hH hC n e d t hn⟩

theorem algebraMapInProof_46 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) (hP : NumberFieldFinitePlaceCondition_34)
    (hSub : NumberFieldFinrankCondition_200) (hH : AlgebraMapNumberFieldCondition) (hC : LogCondition_26) : ComputableCondition_90 :=
  fun n e d t hn => ⟨_, algebraMapInProof_44 hS (computableConditionAlgebraMap hS)
    finrankCastPos_3 hP hSub hH hC n e d t hn⟩

private theorem computableGtRange_9 {σ : Type} [Primcodable σ] {F : σ × ℕ → ℕ} (hF : Computable F)
    {g : σ → ℕ} (hg : Computable g) :
    Computable fun a : σ => (Finset.range (g a + 1)).sup fun m => F (a, m) := by
  have hstepImpl : Computable fun x : σ × ℕ × ℕ => max (F (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (hF.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) (Primrec.succ.to_comp.comp hg) (computableGtC 0) hstepImpl.to₂).of_eq fun a =>
    (rangeEqRec_2 (fun m => F (a, m)) (g a + 1)).symm

theorem computableGtAlgebraMap {A R : ℕ × ℕ × ℕ → ℕ} {algebraMapInProof : ℕ → ℕ} (hA : Computable A) (hR : Computable R)
    (hc : Computable algebraMapInProof) : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      rangeSupAlgebraMap (fun n d t => A (n, d, t)) (fun n e d => R (n, e, d)) algebraMapInProof p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have flatAlgebraMap : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((hd.comp Computable.fst).pair
      (coeffMemW (coeffMemW (computableGtC 4) (hd.comp Computable.fst)) (coeffIdentity (ht.comp Computable.fst) (computableGtC 1)))))
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => rangeSup_6 (fun n d t => A (n, d, t)) p.1 p.2.2.1 p.2.2.2 :=
    (computableGtRange_9 flatAlgebraMap hn).of_eq fun p => rfl
  have hSubMemIdeal : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((he.comp Computable.fst).pair (hd.comp Computable.fst)))
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ => rangeSup_5 (fun n e d => R (n, e, d)) p.1 p.2.1 p.2.2.1 :=
    (computableGtRange_9 hSubMemIdeal hn).of_eq fun p => rfl
  have hc' : Computable fun p : ℕ × ℕ × ℕ × ℕ => algebraMapInProof p.2.2.1 := hc.comp hd
  have h6Impl : Computable fun p : ℕ × ℕ × ℕ × ℕ => 6 * algebraMapInProof p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 6) hc') (coeffIdentity ht (computableGtC 1))) hd) (computableGtPow hn (computableGtC 3))
  have hB1 := coeffMemW h6Impl (coeffIdentity (computableGtC 1) he)
  have hB2 := coeffMemW h6Impl he
  have hp1 := coeffIdentity (coeffIdentity (coeffMemW (computableGtC 2) hB1) (computableGtPow hB2 (computableGtC 2))) (computableGtC 1)
  have hB1' := coeffIdentity (coeffMemW hc' hS) (coeffMemW (coeffMemW (computableGtC 2) hc') (coeffIdentity (computableGtC 1) he))
  have sumFinsuppEquivProdFinsuppInProof_4 := coeffMemW (coeffMemW (computableGtC 2) hc') he
  have hp2 := coeffIdentity (coeffIdentity (coeffMemW (computableGtC 2) hB1') (computableGtPow sumFinsuppEquivProdFinsuppInProof_4 (computableGtC 2))) (computableGtC 1)
  exact (coeffIdentity (coeffIdentity (coeffIdentity hp1 hp2) hM) (computableGtC 1)).of_eq fun p => rfl

theorem algebraMapInProof_56 (hS : ComputableComputableCondition) (hP : NumberFieldFinitePlaceCondition_32) (hSub : NumberFieldFinrankCondition_200)
    (hH : AlgebraMapNumberFieldCondition) (hC : LogCondition_26) : ComputableComputableCondition_5 := by
  obtain ⟨A, hA, hW⟩ := hS
  have houseCoeff := algebraMapComputable _ arithmeticRoth_27 (computableCondition_7 A hA) computableInProof_12
  exact ⟨_, computableGtAlgebraMap hA houseCoeff computableInProof_12,
    algebraMapInProof_33 hW (computableConditionAlgebraMap hW) finrankCastPos_3 hP hSub hH hC⟩

theorem algebraMapInProof_52 (hS : ComputableComputableCondition) (hP : NumberFieldFinitePlaceCondition_34) (hSub : NumberFieldFinrankCondition_200)
    (hH : AlgebraMapNumberFieldCondition) (hC : LogCondition_26) : ComputableComputableCondition_12 := by
  obtain ⟨A, hA, hW⟩ := hS
  have houseCoeff := algebraMapComputable _ arithmeticRoth_27 (computableCondition_7 A hA) computableInProof_12
  exact ⟨_, computableGtAlgebraMap hA houseCoeff computableInProof_12,
    algebraMapInProof_44 hW (computableConditionAlgebraMap hW) finrankCastPos_3 hP hSub
      hH hC⟩

end Arithmetic.Roth.Subspace
