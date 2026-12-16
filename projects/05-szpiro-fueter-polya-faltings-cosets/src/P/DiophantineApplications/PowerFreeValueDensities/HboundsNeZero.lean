module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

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

private theorem coeffNatDegree (g : ℤ[X]) (S : ℕ)
    (hS : ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ S) (i : ℕ) :
    |g.coeff i| ≤ (S : ℤ) := by
  by_cases hi : i ≤ g.natDegree
  · have h1 : |(g.coeff i : ℝ)| ≤ ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| :=
      single_le_sum (f := fun i => |(g.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
        (mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 : ((|g.coeff i| : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by
      push_cast; exact h1.trans hS
    exact_mod_cast h2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact Int.natCast_nonneg S

theorem hboundsNeZero : CorollariesUpdateConditionCondition_25 := by
  intro hbounds hboundsInProof_2 K hradImpl f hf H hH J m P hP hnz
  classical
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  set l := corollariesUpdateCondition_8 H with computableGt_294
  set g : ℤ[X] := rangeInProof_28 f J l with finitePlaceLog_9
  have hg : (g.map (Int.castRingHom ℚ)).Separable := hboundsInProof_2 f H J hf hH
  obtain ⟨hdegImpl, hsum⟩ := hbounds f H J l rEqZero hH
  set subringMvPolynomial : ℕ := corollariesUpdateCondition_12 f.natDegree H J l with natDegreeInProof_35
  set D := g.natDegree with discrInProof_5
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)| with consInProof_35
  have hSLeMul : S ≤ subringMvPolynomial := by
    have e : g.natDegree = J * f.natDegree := hdegImpl
    change ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ subringMvPolynomial
    rw [e]
    exact hsum
  have hcoeff : ∀ i, |g.coeff i| ≤ (subringMvPolynomial : ℤ) := coeffNatDegree g subringMvPolynomial hSLeMul
  set c : ℕ := K (J * f.natDegree) subringMvPolynomial 0 with submoduleInProof_696
  have hconst :
      (corollariesUpdateCondition_18 K f.natDegree H J : ℝ) = subringMvPolynomial * 2 ^ (J * f.natDegree) * c + subringMvPolynomial := by
    simp only [corollariesUpdateCondition_18, submoduleInProof_696, natDegreeInProof_35, computableGt_294]; push_cast; ring
  rw [hconst, ← hdegImpl]
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with denInProof_14
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, rangeInProof_28, eval_prod, eval_comp]
  have hCoeffLeN : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have hEvalEqRange : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hCoeffLeN]; push_cast; rfl
  have hcountImpl : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
      (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have hkeyImpl := rangeBound_47 N J hN P hP
  rw [← hEvalEqRange, ← hCoeffLeN] at hkeyImpl
  rw [hcountImpl]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (naturalRadical (g.eval m).natAbs : ℝ) with maxInProof_118
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (naturalRadicalPos_2 _)
  have hPj : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have hupImpl : |((g.eval m : ℤ) : ℝ)| ≤ S * (|(m : ℝ)| + 1) ^ D := mvPolynomialLePow g m
  have hS0 : (0 : ℝ) ≤ subringMvPolynomial := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  by_cases hm : m = 0
  · subst hm
    have h0 : P ^ j ≤ subringMvPolynomial :=
      calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right hPj hR1
        _ ≤ |((g.eval 0 : ℤ) : ℝ)| := hkeyImpl
        _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := hupImpl
        _ = S := by simp
        _ ≤ subringMvPolynomial := hSLeMul
    have h1 : (0 : ℝ) ≤ subringMvPolynomial * 2 ^ D * c := by positivity
    simp only [Int.cast_zero, abs_zero, zero_add, one_pow, mul_one]
    linarith
  · set t := |(m : ℝ)| with adicAbvAddLeMax_2
    have ht : 1 ≤ t := by
      rw [adicAbvAddLeMax_2, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) ≤ (c : ℝ) * R := by
      have := hradImpl g hg subringMvPolynomial 0 hcoeff m hm hgne
      have e : g.natDegree = J * f.natDegree := hdegImpl
      rw [e] at this
      rw [hdegImpl]
      exact this
    set u := t ^ ((D : ℝ) - 1 - 1) with starProjectionInProof
    have hu' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) = u := by
      rw [starProjectionInProof]; norm_num
    rw [hu'] at hc'
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have hRangeEqBy : t ^ D = u * t ^ 2 := by
      rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have hA : 0 ≤ (subringMvPolynomial : ℝ) * 2 ^ D * t ^ 2 := by positivity
    have main : P ^ j * R ≤ subringMvPolynomial * 2 ^ D * c * t ^ 2 * R :=
      calc P ^ j * R ≤ |((g.eval m : ℤ) : ℝ)| := hkeyImpl
        _ ≤ S * (t + 1) ^ D := hupImpl
        _ ≤ subringMvPolynomial * (t + 1) ^ D := mul_le_mul_of_nonneg_right hSLeMul (by positivity)
        _ ≤ subringMvPolynomial * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS0
        _ = subringMvPolynomial * 2 ^ D * t ^ 2 * u := by rw [hRangeEqBy]; ring
        _ ≤ subringMvPolynomial * 2 ^ D * t ^ 2 * (c * R) := mul_le_mul_of_nonneg_left hc' hA
        _ = subringMvPolynomial * 2 ^ D * c * t ^ 2 * R := by ring
    have cardLePow_13 : P ^ j ≤ subringMvPolynomial * 2 ^ D * c * t ^ 2 :=
      le_of_mul_le_mul_right main (by linarith)
    have ht2Impl : t ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hB : (0 : ℝ) ≤ subringMvPolynomial * 2 ^ D * c := by positivity
    calc P ^ j ≤ subringMvPolynomial * 2 ^ D * c * t ^ 2 := cardLePow_13
      _ ≤ subringMvPolynomial * 2 ^ D * c * (t + 1) ^ 2 := mul_le_mul_of_nonneg_left ht2Impl hB
      _ ≤ (subringMvPolynomial * 2 ^ D * c + subringMvPolynomial) * (t + 1) ^ 2 := by nlinarith

end Corollaries.PowerFreeValues
