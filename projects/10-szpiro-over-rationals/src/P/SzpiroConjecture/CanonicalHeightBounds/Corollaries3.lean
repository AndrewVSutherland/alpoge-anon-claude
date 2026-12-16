module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

namespace Corollaries

open WeierstrassCurve

private lemma weierstrassCurveIsElliptic {A B : ℤ} (h : negCubicDiscr A B ≠ 0) :
    (shortWeierstrass A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortWeierstrass A B).Δ = -16 * (negCubicDiscr A B : ℚ) := by
    simp [shortWeierstrass, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

private lemma addOrderOfLeCard {A B : ℤ} (h : negCubicDiscr A B ≠ 0) {P : ShortWeierstrassPoint A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ Nat.card (AddCommGroup.torsion (ShortWeierstrassPoint A B)) := by
  have := weierstrassCurveIsElliptic h
  have : Finite (AddCommGroup.torsion (ShortWeierstrassPoint A B)) := Affine.finite_torsion
  rw [← AddSubgroup.addOrderOf_mk P (show P ∈ AddCommGroup.torsion (ShortWeierstrassPoint A B) from hP)]
  exact addOrderOf_le_card

private lemma notSuccSuccNsmul (hL0Impl : PrimeCondition_10) {A B : ℤ}
    (hd : negCubicDiscr A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : ShortWeierstrassPoint A B}
    (hQ : ¬ corollariesInProof_30 p Q) (m : ℕ) : ¬ corollariesInProof_30 p (m • Q) := by
  have h0 : ¬ corollariesInProof_30 p (0 : ShortWeierstrassPoint A B) := fun h => h
  have hneg : ¬ corollariesInProof_30 p (-Q) := by
    simpa using hL0Impl A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact hL0Impl A B hd p hp h5 _ _ ih hneg

private lemma notFactorial_3 (hL0Impl : PrimeCondition_10)
    (hL1Impl : PrimePadicValIntCondition) (hL2 : PrimeCondition_7) {A B : ℤ} (hd : negCubicDiscr A B ≠ 0)
    (hr : IsScalingMinimal A B) {p : ℕ} (hp : p ∈ natAbsPrimeFactors_3 A B) (P : ShortWeierstrassPoint A B)
    (m : ℕ) : ¬ corollariesInProof_30 p (m • (58).factorial • P) := by
  simp only [natAbsPrimeFactors_3, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, hPowEqLeTrans_6⟩ := hp
  have argumentInProof_7 : (p : ℤ) ∣ negCubicDiscr A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 argumentInProof_7 hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact notSuccSuccNsmul hL0Impl hd hpp h5 h12 _
  · have hmul := hL1Impl A B hd p hpp h5 argumentInProof_7 hA P
    obtain ⟨c, hc⟩ : (padicValInt p (negCubicDiscr A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (negCubicDiscr A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact notSuccSuccNsmul hL0Impl hd hpp h5 hmul _

private lemma addLePow_115 (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma addBound_431 (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma jLeMul {N c j J CsImpl subringMvPolynomial_2 S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (hJImpl : 0 ≤ J) (hCf : subringMvPolynomial_2 ≤ c) (hENNRealGt : J / 20 - CsImpl ≤ S)
    (hMulLeSub_2 : N * (N - 1) / 2 * S ≤ subringMvPolynomial_2 * (4 * N) * j * J) : J ≤ 20 * N * |CsImpl| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have hNpos : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - CsImpl) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - CsImpl) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left hENNRealGt ha
      _ ≤ subringMvPolynomial_2 * (4 * N) * j * J := hMulLeSub_2
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - CsImpl) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - CsImpl)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this hNpos
  have hCs : (N - 1) / 2 * CsImpl ≤ (N - 1) / 2 * |CsImpl| :=
    mul_le_mul_of_nonneg_left (le_abs_self CsImpl) (by linarith)
  have hMulEqMulNonneg_38 : 0 ≤ c * j * J := mul_nonneg hcj hJImpl
  have h3 : J / 40 ≤ (N - 1) / 2 * |CsImpl| := by nlinarith
  nlinarith [abs_nonneg CsImpl]

public theorem corollariesInProof_272 : PrimeConditionCondition_22 := by
  intro hZImpl corollariesInProof_537 hL0Impl hL1Impl hL2 corollariesInProof_535 torsionInProof_3
  obtain ⟨subringMvPolynomial_2, hCf⟩ := corollariesInProof_537
  obtain ⟨CsImpl, hCs⟩ := corollariesInProof_535
  set c : ℕ := ⌈|subringMvPolynomial_2|⌉₊ with submoduleInProof_696
  set j : ℕ := 160 * c + 2 with corollariesInProof_538
  set n : ℕ := 4 ^ (j - 1) with denInProof_13
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [denInProof_13, hj1]; exact addLePow_115 c
  set J₀ : ℝ := 20 * n * |CsImpl| with torsionInProof_2
  set R : ℕ := ⌈Real.exp J₀⌉₊ with maxInProof_118
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R
  let f : ℤ × ℤ → ℕ := fun q => Nat.card (AddCommGroup.torsion (ShortWeierstrassPoint q.1 q.2))
  refine ⟨max ((58).factorial * (2 * 4 ^ j)) (box.sup f), ?_⟩
  intro A B hd hr P hP
  by_cases hJImpl : logCurveHeight A B ≤ J₀
  ·
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (addOrderOfLeCard hd hP) ?_
    refine Finset.le_sup (f := f) (b := (A, B)) ?_
    have hmax : max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 ≤ Real.exp J₀ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact hJImpl
    have hEvalGt : Real.exp J₀ ≤ R := Nat.le_ceil _
    have hA3 : (|(A : ℝ)|) ≤ |(A : ℝ)| ^ 3 := by
      rcases eq_or_ne A 0 with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        exact le_self_pow₀ this (by norm_num)
    have hB2 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
      have := Int.le_self_sq (|B|)
      rw [sq_abs] at this
      exact_mod_cast this
    have supportCoeff_37 : |A| ≤ (R : ℤ) := by
      have : |(A : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_left ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    have integerInProof_17 : |B| ≤ (R : ℤ) := by
      have : |(B : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_right ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp supportCoeff_37, abs_le.mp integerInProof_17⟩
  ·
    replace hJImpl := not_le.mp hJImpl
    refine le_trans ?_ (le_max_left _ _)
    set Q : ShortWeierstrassPoint A B := (58).factorial • P with hcposInProof_4
    have hQ : IsOfFinAddOrder Q := hP.nsmul
    have hDPos : 0 < addOrderOf Q := hQ.addOrderOf_pos
    have hAddOrderOfEqBy : addOrderOf Q ≤ 2 * 4 ^ j := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      let e := Fintype.equivFin (Fin j → Fin 4)
      have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
      have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
        have := (e b).isLt
        omega
      let pts : (Fin j → Fin 4) → ShortWeierstrassPoint A B := fun b => ((e b : ℕ) + 1) • Q
      have hNeInProof : ∀ b, pts b ≠ 0 := fun b =>
        nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
      have hinj : Function.Injective (fun b => (pts b).xRep) := by
        intro b b' hxy
        rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
        · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
            nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
              (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
          exact e.injective (Fin.ext (by omega))
        · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
            rw [add_nsmul]
            exact eq_neg_iff_add_eq_zero.mp h
          have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
          have := hidx b
          have := hidx b'
          omega
      have hT : ∀ p ∈ natAbsPrimeFactors_3 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
          ∀ b (i : ℕ), ¬ corollariesInProof_30 p ((2 ^ i) • pts b) := by
        intro p hp
        have hp' := hp
        simp only [natAbsPrimeFactors_3, Finset.mem_filter, Nat.mem_primeFactors] at hp'
        refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
        have he : (2 ^ i) • pts b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
          simp only [pts, hcposInProof_4, smul_smul]
          rw [mul_assoc]
        rw [he]
        exact notFactorial_3 hL0Impl hL1Impl hL2 hd hr hp P _
      have hMulLeSub_2 := hCf A B hd j (by omega) pts hNeInProof hinj (natAbsPrimeFactors_3 A B) hT
      have hzeroImpl : ∑ b, filterLimUnder (pts b) = 0 :=
        Finset.sum_eq_zero fun b _ => (hZImpl A B hd (pts b)).2 hQ.nsmul
      rw [hzeroImpl, mul_zero, zero_add] at hMulLeSub_2
      have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
        rw [denInProof_13]
        push_cast
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have h4Impl : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [denInProof_13]; push_cast; rfl
      rw [h4, h4Impl] at hMulLeSub_2
      have hNBound_4 : 160 * c * j + 2 ≤ n := le_trans (addBound_431 c) hnj
      have hLogBound : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hNBound_4
      have hLeAbsSelfIdentity_6 : subringMvPolynomial_2 ≤ (c : ℝ) := (le_abs_self subringMvPolynomial_2).trans (Nat.le_ceil _)
      have hJ0Impl : 0 ≤ logCurveHeight A B :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      have := jLeMul hLogBound (Nat.cast_nonneg c) (Nat.cast_nonneg j) hJ0Impl hLeAbsSelfIdentity_6
        (hCs A B hd hr) hMulLeSub_2
      linarith
    have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, ← smul_smul, ← hcposInProof_4, addOrderOf_nsmul_eq_zero]
    exact (Nat.le_of_dvd (by positivity) hdvd).trans (Nat.mul_le_mul_left _ hAddOrderOfEqBy)

end Corollaries
