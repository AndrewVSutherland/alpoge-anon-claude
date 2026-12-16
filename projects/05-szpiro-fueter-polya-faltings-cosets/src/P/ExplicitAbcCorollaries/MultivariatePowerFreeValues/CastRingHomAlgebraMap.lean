module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition2

public section

noncomputable section

namespace Corollaries

open Polynomial Finset AbcStatement

private theorem naturalRadicalPos_2 (n : ℕ) : 0 < naturalRadical n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem naturalRadicalDvdN {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p * naturalRadical n ∣ n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p two_ne_zero).trans h, hn⟩
  unfold naturalRadical
  rw [← mul_prod_erase _ _ hmem, ← mul_assoc, ← pow_two]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := mem_erase.1 hq
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq'.2)).2 (Ne.symm hq'.1)
  · exact h
  · exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

private theorem naturalRadicalBound {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  have hpos := Nat.mul_pos (naturalRadicalPos_2 a) (naturalRadicalPos_2 b)
  unfold naturalRadical at hpos ⊢
  rw [Nat.primeFactors_mul ha hb]
  apply Nat.le_of_dvd hpos
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem naturalRadicalLeRange (N : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, N i ≠ 0) :
    naturalRadical (∏ i ∈ range J, N i) ≤ ∏ i ∈ range J, naturalRadical (N i) := by
  induction J with
  | zero => simp [naturalRadical]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    have h1 : ∏ i ∈ range J, N i ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => h i (by rw [mem_range] at hi; omega)
    calc _ ≤ naturalRadical (∏ i ∈ range J, N i) * naturalRadical (N J) := naturalRadicalBound h1 (h J (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ (ih fun i hi => h i (by omega))

open scoped Classical in
private theorem rangeBound_47 (N : ℕ → ℕ) (J : ℕ) (hN : ∀ i < J, N i ≠ 0) (P : ℝ)
    (hP : 1 ≤ P) :
    P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} *
        (naturalRadical (∏ i ∈ range J, N i) : ℝ) ≤ ∏ i ∈ range J, (N i : ℝ) := by
  set B := {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  have hq1Impl : ∀ i ∈ range J, 1 ≤ (N i : ℝ) / naturalRadical (N i) := by
    intro i hi
    have hpos := naturalRadicalPos_2 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hN i (mem_range.1 hi)))
      (Nat.prod_primeFactors_dvd _)
  have coeffInProof_55 : ∀ i ∈ B, P ≤ (N i : ℝ) / naturalRadical (N i) := by
    intro i hi
    obtain ⟨hi, p, hp, hPp, hdvd⟩ := mem_filter.1 hi
    have hNi := hN i (mem_range.1 hi)
    have hpos := naturalRadicalPos_2 (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have hle : p * naturalRadical (N i) ≤ N i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hNi) (naturalRadicalDvdN hNi hp hdvd)
    calc P * naturalRadical (N i) ≤ p * naturalRadical (N i) :=
          mul_le_mul_of_nonneg_right hPp.le (Nat.cast_nonneg _)
      _ ≤ N i := by exact_mod_cast hle
  have hsplit := prod_filter_mul_prod_filter_not (range J)
    (fun i => ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i) (fun i => (N i : ℝ) / naturalRadical (N i))
  have hrestImpl : 1 ≤ ∏ i ∈ range J with ¬ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i,
      (N i : ℝ) / naturalRadical (N i) :=
    one_le_prod₀ fun i hi => hq1Impl i (mem_filter.1 hi).1
  have h1 : P ^ #B ≤ ∏ i ∈ range J, (N i : ℝ) / naturalRadical (N i) := by
    rw [← hsplit]
    calc P ^ #B = ∏ i ∈ B, P := (prod_const P).symm
      _ ≤ ∏ i ∈ B, (N i : ℝ) / naturalRadical (N i) := prod_le_prod₀ (fun _ _ => by linarith) coeffInProof_55
      _ ≤ _ := le_mul_of_one_le_right
          (prod_nonneg fun i hi => le_trans zero_le_one (hq1Impl i (mem_filter.1 hi).1)) hrestImpl
  have hR : (0 : ℝ) < ∏ i ∈ range J, (naturalRadical (N i) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast naturalRadicalPos_2 _
  have h2 : (∏ i ∈ range J, (N i : ℝ) / naturalRadical (N i)) * (naturalRadical (∏ i ∈ range J, N i) : ℝ) ≤
      ∏ i ∈ range J, (N i : ℝ) := by
    rw [prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hR]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Nat.cast_nonneg _)
    exact_mod_cast naturalRadicalLeRange N J hN
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

private theorem mvPolynomialLePow (g : ℤ[X]) (x : ℤ) :
    |((g.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)|) * (|(x : ℝ)| + 1) ^ g.natDegree := by
  rw [eval_eq_sum_range, sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h0 := abs_nonneg (x : ℝ)
  calc |(x : ℝ)| ^ i ≤ (|(x : ℝ)| + 1) ^ i := pow_le_pow_left₀ h0 (by linarith) i
    _ ≤ (|(x : ℝ)| + 1) ^ g.natDegree :=
      pow_le_pow_right₀ (by linarith) (by rw [mem_range] at hi; omega)

private theorem separableInProof_2 {K : Type*} [Field K] {h : K[X]} (hh : h.Separable)
    (a : K) : (h.comp (X + C a)).Separable := by
  have hc := IsCoprime.map hh (compRingHom (X + C a))
  unfold Separable
  rw [derivative_comp]
  simpa using hc

private theorem isCoprimeInProof_28 {h : ℂ[X]} (hh : h ≠ 0) {a b : ℂ}
    (hab : 2 * ∑ w ∈ h.roots.toFinset, ‖w‖ < ‖a - b‖) :
    IsCoprime (h.comp (X + C a)) (h.comp (X + C b)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_contra hcon
  simp only [ne_eq, not_or, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [coe_aeval_eq_eval] at h1 h2
  simp only [eval_comp, eval_add, eval_X, eval_C] at h1 h2
  have hle : ∀ w : ℂ, h.eval w = 0 → ‖w‖ ≤ ∑ w ∈ h.roots.toFinset, ‖w‖ := fun w hw =>
    single_le_sum (f := fun w => ‖w‖) (fun w _ => norm_nonneg w)
      (Multiset.mem_toFinset.2 ((mem_roots hh).2 hw))
  have hsub : a - b = (z + a) - (z + b) := by ring
  have := norm_sub_le (z + a) (z + b)
  rw [← hsub] at this
  linarith [hle _ h1, hle _ h2]

theorem castRingHomAlgebraMap : CorollariesUpdateConditionCondition := by
  intro hradImpl f hf
  classical
  set h : ℂ[X] := f.map (Int.castRingHom ℂ) with hHEqSum
  have hWittVectorEqToRingHom : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = h := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hsep : h.Separable := hWittVectorEqToRingHom ▸ hf.map
  have listHeightLog : h ≠ 0 := hsep.ne_zero
  set intermediateFieldFrame := ∑ w ∈ h.roots.toFinset, ‖w‖
  refine ⟨⌈2 * intermediateFieldFrame⌉₊ + 1, Nat.succ_pos _, fun J => ?_⟩
  set l := ⌈2 * intermediateFieldFrame⌉₊ + 1 with computableGt_294
  have hl : 2 * intermediateFieldFrame < l := by
    rw [computableGt_294]; push_cast; linarith [Nat.le_ceil (2 * intermediateFieldFrame)]
  set g : ℤ[X] := ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ)) with finitePlaceLog_9
  have hMaxEqAdd : g.map (Int.castRingHom ℂ) = ∏ i ∈ range J, h.comp (X + C ((i : ℂ) * l)) := by
    simp [g, h, Polynomial.map_prod, Polynomial.map_comp]
  have hg : (g.map (Int.castRingHom ℚ)).Separable := by
    rw [← separable_map (algebraMap ℚ ℂ), Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ), hMaxEqAdd]
    apply separable_prod'
    · intro x _ y _ hxy
      apply isCoprimeInProof_28 listHeightLog
      have hxy' : (1 : ℝ) ≤ |(x : ℝ) - y| := by
        have := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hxy : (x : ℤ) ≠ y))
        exact_mod_cast this
      have heq : (x : ℂ) * l - (y : ℂ) * l = (((x : ℝ) - y) * l : ℝ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      nlinarith
    · intro x _
      exact separableInProof_2 hsep _
  obtain ⟨c, hc, hcb⟩ := hradImpl g hg 1 one_pos
  set D := g.natDegree
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)|
  refine ⟨max (S * 2 ^ D / c) S, fun m P hP hnz => ?_⟩
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with denInProof_14
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, eval_prod, eval_comp]
  have hCoeffLeN : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have hEvalEqRange : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hCoeffLeN]; push_cast; rfl
  have hcountImpl : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have hkeyImpl := rangeBound_47 N J hN P hP
  rw [← hEvalEqRange, ← hCoeffLeN] at hkeyImpl
  rw [hcountImpl]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (naturalRadical (g.eval m).natAbs : ℝ)
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (naturalRadicalPos_2 _)
  have hPj : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have hupImpl := mvPolynomialLePow g m
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hm : m = 0
  · subst hm
    calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right hPj hR1
      _ ≤ |((g.eval 0 : ℤ) : ℝ)| := hkeyImpl
      _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := hupImpl
      _ = S := by simp
      _ ≤ max (S * 2 ^ D / c) S := le_max_right _ _
      _ = max (S * 2 ^ D / c) S * (|((0 : ℤ) : ℝ)| + 1) ^ 2 := by simp
  · set t := |(m : ℝ)| with adicAbvAddLeMax_2
    have ht : 1 ≤ t := by
      rw [adicAbvAddLeMax_2, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' := hcb m hm hgne
    set u := t ^ ((D : ℝ) - 1 - 1) with starProjectionInProof
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have hRangeEqBy : t ^ D = u * t ^ 2 := by
      rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have main : P ^ j * c * u ≤ S * 2 ^ D * t ^ 2 * u :=
      calc P ^ j * c * u = P ^ j * (c * u) := by ring
        _ ≤ P ^ j * R := mul_le_mul_of_nonneg_left hc' hPj
        _ ≤ |((g.eval m : ℤ) : ℝ)| := hkeyImpl
        _ ≤ S * (t + 1) ^ D := hupImpl
        _ ≤ S * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS
        _ = S * 2 ^ D * t ^ 2 * u := by rw [hRangeEqBy]; ring
    have cardLePow_13 : P ^ j * c ≤ S * 2 ^ D * t ^ 2 := le_of_mul_le_mul_right main hu
    calc P ^ j = P ^ j * c / c := by field_simp
      _ ≤ S * 2 ^ D * t ^ 2 / c := div_le_div_of_nonneg_right cardLePow_13 hc.le
      _ = S * 2 ^ D / c * t ^ 2 := by ring
      _ ≤ S * 2 ^ D / c * (t + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (by positivity)
      _ ≤ max (S * 2 ^ D / c) S * (t + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end Corollaries
