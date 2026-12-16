module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative
public import P.DiophantineApplications.BinaryPolynomialValues.EndMvPolynomial
public import P.DiophantineApplications.BinaryPolynomialValues.IsValueChooseEqZeroOfLt
public import P.DiophantineApplications.BinaryPolynomialValues.NatDegreeLeEval

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace AbsPowAbsSumLeSumAbsTheory
open MvPolynomial
open scoped Polynomial

theorem powSuccDivLeIff (k : ℕ) (e₁ A G y w V s : ℝ) (he₁ : 0 < e₁) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hy : 1 ≤ y) (hPowEqAeval : 2 * G / e₁ ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (h : e₁ * |s| * y ^ k ≤ A * y ^ (k - 1) * w ^ (k - 1) * V + G * y ^ (k - 1) * (1 + |s|))
    (hk : 1 ≤ k) :
    |s| * y ≤ 2 * (A + G) / e₁ * w ^ (k - 1) * (1 + V) := by
  have hyk : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hy0 : 0 < y ^ (k - 1) := by positivity
  have polynomialEval_19 : G ≤ e₁ * y / 2 := by rw [div_le_iff₀ he₁] at hPowEqAeval; linarith
  have hs := abs_nonneg s
  have hw1 : 1 ≤ w ^ (k - 1) := one_le_pow₀ hw
  have key : e₁ / 2 * (|s| * y) ≤ A * w ^ (k - 1) * V + G := by
    have h2 : y ^ (k - 1) * (e₁ / 2 * (|s| * y)) ≤ y ^ (k - 1) * (A * w ^ (k - 1) * V + G) := by
      rw [hyk] at h
      nlinarith [mul_le_mul_of_nonneg_left polynomialEval_19 (mul_nonneg hy0.le hs)]
    exact le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₁]
  nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.2 hw1) hV), mul_nonneg hG (sub_nonneg.2 hw1),
    mul_nonneg hG hV, mul_nonneg (mul_nonneg hG (sub_nonneg.2 hw1)) hV, mul_nonneg hA hV]

theorem yLePow_3 (k L : ℕ) (ε₀ K y V : ℝ) (hL : ε₀ * L ≤ 1 / 2) (hK : 0 ≤ K)
    (hy : 1 ≤ y) (hV : 0 ≤ V) (h : y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1)) :
    y ≤ K ^ 2 * (1 + V) ^ (4 * k + 2) := by
  have hy0 : 0 < y := by linarith
  have hw : (y ^ ε₀) ^ L ≤ Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy hL
  have hX : 0 ≤ (1 + V) ^ (2 * k + 1) := by positivity
  have h1 : Real.sqrt y * Real.sqrt y ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by
    rw [Real.mul_self_sqrt hy0.le]
    calc y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1) := h
      _ ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by gcongr
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h2 : Real.sqrt y ≤ K * (1 + V) ^ (2 * k + 1) := by
    have : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * (K * (1 + V) ^ (2 * k + 1)) := by linarith
    exact le_of_mul_le_mul_left this hsq
  have h3 := mul_self_le_mul_self hsq.le h2
  rw [Real.mul_self_sqrt hy0.le] at h3
  calc y ≤ K * (1 + V) ^ (2 * k + 1) * (K * (1 + V) ^ (2 * k + 1)) := h3
    _ = K ^ 2 * (1 + V) ^ (4 * k + 2) := by ring

theorem rpowNatCastRpowMul (k : ℕ) (ε ε₀ absSub_3 absSub_2 y V s : ℝ) (hε₀ : 0 < ε₀)
    (hε : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε) (hValueNonneg_160 : 0 ≤ absSub_3) (hValueNonneg_157 : 0 ≤ absSub_2) (hy : 1 ≤ y)
    (hV : 0 ≤ V)
    (hyV : y ≤ absSub_2 * (1 + V) ^ (4 * k + 2)) (hs : |s| * y ≤ absSub_3 * (y ^ ε₀) ^ (k - 1) * (1 + V)) :
    |s| * y ≤ absSub_3 * absSub_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hV1 : 1 ≤ 1 + V := by linarith
  have he : 0 ≤ ε₀ * (k - 1 : ℕ) := by positivity
  have h1 : (y ^ ε₀) ^ (k - 1) ≤ absSub_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    calc y ^ (ε₀ * (k - 1 : ℕ)) ≤ (absSub_2 * (1 + V) ^ (4 * k + 2)) ^ (ε₀ * (k - 1 : ℕ)) :=
          Real.rpow_le_rpow hy0 hyV he
      _ = absSub_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ((4 * k + 2 : ℕ) * (ε₀ * (k - 1 : ℕ))) := by
          rw [Real.mul_rpow hValueNonneg_157 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ absSub_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
          have h4 :
              ((4 * k + 2 : ℕ) : ℝ) * (ε₀ * (k - 1 : ℕ)) = ε₀ * (k - 1 : ℕ) * (4 * k + 2) := by
            push_cast; ring
          gcongr
          linarith
  calc |s| * y ≤ absSub_3 * (y ^ ε₀) ^ (k - 1) * (1 + V) := hs
    _ ≤ absSub_3 * (absSub_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε) * (1 + V) := by gcongr
    _ = absSub_3 * absSub_2 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

theorem rangeLeTrans (D i : ℕ) (c : ℕ → ℝ) (T V s : ℝ) (hT : 0 ≤ T)
    (hc : ∀ n, |c n| ≤ T ^ n * V) :
    |∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) * c (n + i) * (-s) ^ n| ≤
      (∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ)) * T ^ i * V * (1 + T * |s|) ^ D := by
  have hV : 0 ≤ V := le_trans (abs_nonneg _) ((hc 0).trans (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have hnDImpl : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hTs : 0 ≤ T * |s| := by positivity
  have h1 : (T * |s|) ^ n ≤ (1 + T * |s|) ^ D :=
    (pow_le_pow_left₀ hTs (by linarith) n).trans (pow_le_pow_right₀ (by linarith) hnDImpl)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
  have h2 : |c (n + i)| * |s| ^ n ≤ T ^ i * V * (1 + T * |s|) ^ D := by
    calc |c (n + i)| * |s| ^ n ≤ T ^ (n + i) * V * |s| ^ n := by gcongr; exact hc _
      _ = T ^ i * V * (T * |s|) ^ n := by ring
      _ ≤ T ^ i * V * (1 + T * |s|) ^ D := by gcongr
  calc ((n + i).choose i : ℝ) * |c (n + i)| * |s| ^ n
      = ((n + i).choose i : ℝ) * (|c (n + i)| * |s| ^ n) := by ring
    _ ≤ ((n + i).choose i : ℝ) * (T ^ i * V * (1 + T * |s|) ^ D) := by gcongr
    _ = ((n + i).choose i : ℝ) * T ^ i * V * (1 + T * |s|) ^ D := by ring

theorem yLeMvPolynomial (i k : ℕ) (e₂ M mvPolynomialInProof_61 absSub_3 y w V s : ℝ) (he₂ : 0 < e₂) (hM : 0 ≤ M) (hMvPolynomialNonneg_2 : 0 ≤ mvPolynomialInProof_61)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hs : |s| * y ≤ absSub_3 * w ^ (k - 1) * (1 + V))
    (h : e₂ * y ^ (i + 1) ≤ M * (mvPolynomialInProof_61 * y * w) ^ i * V * (1 + mvPolynomialInProof_61 * y * w * |s|) ^ (2 * k)) :
    y ≤ M * mvPolynomialInProof_61 ^ i * (1 + mvPolynomialInProof_61 * absSub_3) ^ (2 * k) / e₂ * w ^ (i + k * (2 * k)) *
      (1 + V) ^ (2 * k + 1) := by
  have hwk : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ']; congr 1; omega
  have hPowEqOneLePow_83 : 1 ≤ w ^ k := one_le_pow₀ hw
  have hZImpl : 1 + mvPolynomialInProof_61 * y * w * |s| ≤ (1 + mvPolynomialInProof_61 * absSub_3) * w ^ k * (1 + V) := by
    have : mvPolynomialInProof_61 * y * w * |s| ≤ mvPolynomialInProof_61 * absSub_3 * w ^ k * (1 + V) := by
      calc mvPolynomialInProof_61 * y * w * |s| = mvPolynomialInProof_61 * w * (|s| * y) := by ring
        _ ≤ mvPolynomialInProof_61 * w * (absSub_3 * w ^ (k - 1) * (1 + V)) := by gcongr
        _ = mvPolynomialInProof_61 * absSub_3 * (w * w ^ (k - 1)) * (1 + V) := by ring
        _ = mvPolynomialInProof_61 * absSub_3 * w ^ k * (1 + V) := by rw [hwk]
    nlinarith [mul_le_mul hPowEqOneLePow_83 (le_refl (1 + V)) (by linarith) (by linarith : (0:ℝ) ≤ w ^ k)]
  have hZ0 : 0 ≤ 1 + mvPolynomialInProof_61 * y * w * |s| := by positivity
  have hpowImpl : (1 + mvPolynomialInProof_61 * y * w * |s|) ^ (2 * k) ≤
      (1 + mvPolynomialInProof_61 * absSub_3) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k) := by
    calc (1 + mvPolynomialInProof_61 * y * w * |s|) ^ (2 * k) ≤ ((1 + mvPolynomialInProof_61 * absSub_3) * w ^ k * (1 + V)) ^ (2 * k) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hy0 : 0 < y ^ i := by positivity
  have h2 : y ^ i * (e₂ * y) ≤ y ^ i * (M * mvPolynomialInProof_61 ^ i * (1 + mvPolynomialInProof_61 * absSub_3) ^ (2 * k) *
      w ^ (i + k * (2 * k)) * (1 + V) ^ (2 * k + 1)) := by
    have hV1 : V ≤ 1 + V := by linarith
    calc y ^ i * (e₂ * y) = e₂ * y ^ (i + 1) := by ring
      _ ≤ M * (mvPolynomialInProof_61 * y * w) ^ i * V * (1 + mvPolynomialInProof_61 * y * w * |s|) ^ (2 * k) := h
      _ ≤ M * (mvPolynomialInProof_61 * y * w) ^ i * (1 + V) *
          ((1 + mvPolynomialInProof_61 * absSub_3) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k)) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₂]
  linarith

end AbsPowAbsSumLeSumAbsTheory

open MvPolynomial AbsPowAbsSumLeSumAbsTheory in
theorem hsuppPoly : ArithmeticDeductionCondition_16 := by
  intro orderInProof_33 f k a b ε hk hε argumentInProof_39
  obtain ⟨F, a', b', hLeRflIdentity_4, hFMemIntermediateField, hsupp, ⟨mk, hHsupp_4, hmk0, hmk1⟩, ⟨auxTerm, hHsupp_5, hmi⟩⟩ := argumentInProof_39
  have hk1Impl : 1 ≤ k := by omega
  have hpj : (polyInProof F (auxTerm 0)).coeff (auxTerm 1) = F.coeff auxTerm := polyEqCoeff F auxTerm
  have hCoeffNeMemSupportIff : F.coeff auxTerm ≠ 0 := mem_support_iff.1 hHsupp_5
  have hp0 : polyInProof F (auxTerm 0) ≠ 0 := fun h => hCoeffNeMemSupportIff (by rw [← hpj, h, Polynomial.coeff_zero])
  have hpd : auxTerm 1 ≤ (polyInProof F (auxTerm 0)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hpj]; exact hCoeffNeMemSupportIff)
  obtain ⟨e₀, R₀, he₀, hR₀, hlowImpl⟩ := natDegreeLeEval _ hp0
  have hD : ∀ m ∈ F.support, m 0 ≤ 2 * k := fun m hm => by
    rcases (hsupp m hm).1 with h | h <;> omega
  set i := auxTerm 0 with hi
  set L := i + k * (2 * k) with hL
  set ε₀ : ℝ := min (1 / (2 * ((L : ℝ) + 1))) (ε / ((4 * k + 2) * k)) with minInProof_36
  have hValueEqZero_15 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hMinLeLeftIdentity_18 : ε₀ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ L := by positivity
    linarith)
  have hMulEqBy_278 : ε₀ * L ≤ 1 / 2 := by
    have h1 : ε₀ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have hAddEqBy_131 : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε := by
    have h1 : ε₀ * ((4 * k + 2) * k) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ (4 * k + 2) * k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  obtain ⟨H, C₀, hH, hC₀, pderivInProof_11⟩ := orderInProof_33 f ε₀ hε₀
  set δ := a' - a with hAddIdentity_8
  have hValueNonneg : 0 < |δ| := abs_pos.2 (sub_ne_zero.2 hLeRflIdentity_4)
  set α := a' / (a' - a) with hα
  set β := 1 / (a' - a) with hβ
  set κ := |δ| / 2 with hκ
  set K₁ := 2 + |a| + κ with hK₁
  set K₃ := 2 * |α| + |β| * K₁ with hK₃
  set mvPolynomialInProof_61 := C₀ * K₁ * K₃ with hMvPolynomialNonneg_2
  set icoInProof_12 := 1 + κ + |b| + |δ| + |b'| with hMvPolynomialEqBy_12
  set γ := F.coeff mk with hγ
  have hValueNonneg_24 : γ ≠ 0 := mem_support_iff.1 hHsupp_4
  set e₁ := k * |γ| * (|δ| / 4) ^ k with he₁
  set SmoothHypersurfacesImpl := ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) with modMonomialInProof
  set G := SmoothHypersurfacesImpl * icoInProof_12 ^ (k - 1) with hG
  set absSub_3 := 2 * (mvPolynomialInProof_61 ^ (k - 1) + G) / e₁ with hValueNonneg_160
  set M := ∑ n ∈ Finset.range (2 * k + 1), ((n + i).choose i : ℝ) with hM
  set e₂ := e₀ * (|δ| / 4) ^ (i + 1) with he₂
  set absSub_2 := M * mvPolynomialInProof_61 ^ i * (1 + mvPolynomialInProof_61 * absSub_3) ^ (2 * k) / e₂ with hValueNonneg_157
  set c := max (max 1 (4 * |b'| / |δ|)) (max (2 * G / e₁) (4 * R₀ / |δ|)) with hc
  have hValueNonneg_22 : 0 < κ := by positivity
  have hAbsNonnegIdentity_9 : 1 ≤ K₁ := by have := abs_nonneg a; linarith
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hcb : 4 * |b'| / |δ| ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have rangeConst : 2 * G / e₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcR : 4 * R₀ / |δ| ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hLeTransIdentity_2 : 0 < e₁ :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 hValueNonneg_24)) (pow_pos (div_pos hValueNonneg four_pos) k)
  have hMulPosIdentity : 0 < e₂ := mul_pos he₀ (pow_pos (div_pos hValueNonneg four_pos) _)
  have hValueNonneg_80 : 0 ≤ C₀ := by linarith
  have hAbsNonnegIdentity_6 : 0 ≤ K₃ := by have := abs_nonneg α; have := abs_nonneg β; positivity
  have hMvPolynomialEqMulNonneg : 0 ≤ mvPolynomialInProof_61 := mul_nonneg (mul_nonneg hValueNonneg_80 (by linarith)) hAbsNonnegIdentity_6
  have hByIdentity_688 : 1 ≤ icoInProof_12 := by
    have := abs_nonneg b; have := abs_nonneg b'; have := abs_nonneg δ; linarith
  have hSmoothHypersurfacesEqSumNonneg : 0 ≤ SmoothHypersurfacesImpl := Finset.sum_nonneg fun m _ => by positivity
  have hG0Impl : 0 ≤ G := mul_nonneg hSmoothHypersurfacesEqSumNonneg (pow_nonneg (by linarith) _)
  have hDivNonnegIdentity_10 : 0 ≤ absSub_3 := div_nonneg (by have := pow_nonneg hMvPolynomialEqMulNonneg (k - 1); linarith) hLeTransIdentity_2.le
  have hM0Impl : 0 ≤ M := Finset.sum_nonneg fun n _ => by positivity
  have hDivNonnegIdentity_13 : 0 ≤ absSub_2 := div_nonneg (mul_nonneg (mul_nonneg hM0Impl (pow_nonneg hMvPolynomialEqMulNonneg _))
    (pow_nonneg (by have := mul_nonneg hMvPolynomialEqMulNonneg hDivNonnegIdentity_10; linarith) _)) hMulPosIdentity.le
  clear_value c absSub_2 e₂ M absSub_3 G SmoothHypersurfacesImpl e₁ γ icoInProof_12 mvPolynomialInProof_61 K₃ K₁ κ β α δ ε₀ L
  refine ⟨H, max (absSub_2 ^ 2) (absSub_3 * (absSub_2 ^ 2) ^ (ε₀ * (k - 1 : ℕ))), hH, κ, c, hValueNonneg_22, by linarith, ?_⟩
  intro z hz cardFinset
  obtain ⟨hz1Impl, hz2⟩ := hz
  simp only [Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hz1Impl hz2
  set x : ℝ := (z.1 : ℝ) with hx
  set y : ℝ := (z.2 : ℝ) with hy
  set V := |(val f z : ℝ)| with hV
  have hV0 : 0 ≤ V := abs_nonneg _
  have hy1 : 1 ≤ y := hc1.trans hz2.le
  have hyb : 4 * |b'| / |δ| ≤ y := hcb.trans hz2.le
  have hPowEqAeval : 2 * G / e₁ ≤ y := rangeConst.trans hz2.le
  have hyR : 4 * R₀ / |δ| ≤ y := hcR.trans hz2.le
  have hxa : |x - a * y| ≤ κ * y := hz1Impl
  have hNormEqBy_24 : |x| ≤ (|a| + κ) * y := by
    have h1 : |x| ≤ |x - a * y| + |a * y| := by
      have := abs_add_le (x - a * y) (a * y); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    linarith
  set s := x - a * y - b with hs
  set t := x - a' * y - b' with ht
  set w := y ^ ε₀ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 hε₀.le
  set φ := aeval (aevalNeIdeal x y α β) (map (algebraMap ℚ ℝ) f) with hDerivativeIdentity_4
  clear_value w t s V y x
  have hφ : φ = aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F := by
    rw [hDerivativeIdentity_4, hFMemIntermediateField, hα, hβ, hs, ht]; exact aevalIdentity_306 a a' b b' x y hLeRflIdentity_4 F
  have heightLeFinrank : logHeightLeFinrank_2 z ≤ K₁ * y := by
    have : logHeightLeFinrank_2 z = 1 + |x| + |y| := by rw [hx, hy]; rfl
    rw [this, abs_of_pos (by linarith : (0 : ℝ) < y), hK₁]
    linarith
  have hUnfoldIdentity_4 : 0 ≤ logHeightLeFinrank_2 z := by unfold logHeightLeFinrank_2; positivity
  have hPowEqBy_643 : logHeightLeFinrank_2 z ^ ε₀ ≤ K₁ * w := by
    calc logHeightLeFinrank_2 z ^ ε₀ ≤ (K₁ * y) ^ ε₀ := Real.rpow_le_rpow hUnfoldIdentity_4 heightLeFinrank hε₀.le
      _ = K₁ ^ ε₀ * w := by rw [hw]; exact Real.mul_rpow (by linarith) (by linarith)
      _ ≤ K₁ * w := by
        gcongr
        calc K₁ ^ ε₀ ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hAbsNonnegIdentity_9 hMinLeLeftIdentity_18
          _ = K₁ := Real.rpow_one K₁
  have hPQ : |α| * (1 + |y|) + |β| * (1 + |x|) ≤ K₃ * y := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
    have h1 : 1 + |x| ≤ K₁ * y := by rw [hK₁]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have h3 : |α| * (1 + y) ≤ |α| * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
    rw [hK₃]; linarith
  have hT0Impl : 0 ≤ C₀ * logHeightLeFinrank_2 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) := by positivity
  have hT : C₀ * logHeightLeFinrank_2 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ mvPolynomialInProof_61 * y * w := by
    calc C₀ * logHeightLeFinrank_2 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ C₀ * (K₁ * w) * (K₃ * y) := by
          gcongr
      _ = mvPolynomialInProof_61 * y * w := by rw [hMvPolynomialNonneg_2]; ring
  have hcoefImpl : ∀ n, |φ.coeff n| ≤ (mvPolynomialInProof_61 * y * w) ^ n * V := fun n => by
    refine (evalPderiv_2 x y α β (C₀ * logHeightLeFinrank_2 z ^ ε₀) (1 + |y|) (1 + |x|) V _
      (fun i j => ?_) n).trans ?_
    · rw [hx, hy, evalEqPderiv_2, hV]; exact pderivInProof_11 z cardFinset i j
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0Impl hT n) hV0
  have heightBound_8 : |s| ≤ icoInProof_12 * y := by
    have h1 : |s| ≤ |x - a * y| + |b| := by rw [hs]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
    have h3 := mul_nonneg (abs_nonneg δ) (by linarith : (0 : ℝ) ≤ y)
    have h4 := mul_nonneg (abs_nonneg b') (by linarith : (0 : ℝ) ≤ y)
    rw [hMvPolynomialEqBy_12]; linarith
  have hMinpoly : x - a * y - δ * y - b' = t := by rw [hAddIdentity_8, ht]; ring
  have heightLogHeight : |t| ≤ icoInProof_12 * y := by
    rw [← hMinpoly]
    have h1 : |x - a * y - δ * y - b'| ≤ |x - a * y| + |δ * y| + |b'| := by
      have := abs_sub (x - a * y - δ * y) b'
      have := abs_sub (x - a * y) (δ * y)
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b')
    have h3 := mul_nonneg (abs_nonneg b) (by linarith : (0 : ℝ) ≤ y)
    rw [hMvPolynomialEqBy_12]; linarith
  have ringHomBound_7 : |δ| / 4 * y ≤ |t| := by
    have h1 : |δ * y| ≤ |x - a * y| + |t| + |b'| := by
      have : δ * y = (x - a * y) - t - b' := by rw [← hMinpoly]; ring
      rw [this]
      have := abs_sub ((x - a * y) - t) b'
      have := abs_sub (x - a * y) t
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    rw [div_le_iff₀ hValueNonneg] at hyb
    rw [hκ] at hxa
    linarith
  have hR1 : 1 ≤ icoInProof_12 * y := one_le_mul_of_one_le_of_one_le hByIdentity_688 hy1
  have hlead := aevalPolynomial_4 F k hk1Impl hsupp mk hmk0 hmk1 s t (icoInProof_12 * y) hR1 heightBound_8 heightLogHeight
  rw [← hφ, ← hγ, ← modMonomialInProof] at hlead
  have hPowLeMvPolynomial : e₁ * |s| * y ^ k ≤ mvPolynomialInProof_61 ^ (k - 1) * y ^ (k - 1) * w ^ (k - 1) * V +
      G * y ^ (k - 1) * (1 + |s|) := by
    have h1 : e₁ * |s| * y ^ k ≤ |k * γ * s * t ^ k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc e₁ * |s| * y ^ k = k * |γ| * |s| * (|δ| / 4 * y) ^ k := by rw [he₁, mul_pow]; ring
        _ ≤ k * |γ| * |s| * |t| ^ k := by gcongr
    have h2 : |k * γ * s * t ^ k| ≤ |φ.coeff (k - 1)| + SmoothHypersurfacesImpl * (icoInProof_12 * y) ^ (k - 1) * (1 + |s|) := by
      have := abs_sub_abs_le_abs_sub (k * γ * s * t ^ k) (φ.coeff (k - 1))
      rw [abs_sub_comm] at this
      linarith
    calc e₁ * |s| * y ^ k ≤ (mvPolynomialInProof_61 * y * w) ^ (k - 1) * V + SmoothHypersurfacesImpl * (icoInProof_12 * y) ^ (k - 1) * (1 + |s|) := by
          linarith [hcoefImpl (k - 1)]
      _ = _ := by rw [hG, mul_pow, mul_pow, mul_pow]; ring
  have hstep1 := powSuccDivLeIff k e₁ (mvPolynomialInProof_61 ^ (k - 1)) G y w V s hLeTransIdentity_2 (pow_nonneg hMvPolynomialEqMulNonneg _) hG0Impl
    hy1 hPowEqAeval hw1 hV0 hPowLeMvPolynomial hk1Impl
  rw [← hValueNonneg_160] at hstep1
  have hMulIdentity_246 := polyEqRange F s t i (2 * k) hD
  rw [← hφ] at hMulIdentity_246
  have hsum := rangeLeTrans (2 * k) i (fun n => φ.coeff n) (mvPolynomialInProof_61 * y * w) V s
    (mul_nonneg (mul_nonneg hMvPolynomialEqMulNonneg (by linarith)) (by linarith)) hcoefImpl
  rw [← hMulIdentity_246, ← hM] at hsum
  have normAddLe : R₀ ≤ |t| := by
    rw [div_le_iff₀ hValueNonneg] at hyR
    linarith
  have ht1Impl : 1 ≤ |t| := hR₀.trans normAddLe
  have hdegImpl : i + 1 ≤ (polyInProof F i).natDegree := by omega
  have h3 : e₂ * y ^ (i + 1) ≤ e₀ * |t| ^ (polyInProof F i).natDegree := by
    calc e₂ * y ^ (i + 1) = e₀ * (|δ| / 4 * y) ^ (i + 1) := by rw [he₂, mul_pow]; ring
      _ ≤ e₀ * |t| ^ (i + 1) := by gcongr
      _ ≤ e₀ * |t| ^ (polyInProof F i).natDegree := by gcongr
  have hstep2 := yLeMvPolynomial i k e₂ M mvPolynomialInProof_61 absSub_3 y w V s hMulPosIdentity hM0Impl hMvPolynomialEqMulNonneg hy1 hw1 hV0 hk1Impl hstep1
    (h3.trans ((hlowImpl t normAddLe).trans hsum))
  rw [← hValueNonneg_157, ← hL, hw] at hstep2
  rw [hw] at hstep1
  have hyV := yLePow_3 k L ε₀ absSub_2 y V hMulEqBy_278 hDivNonnegIdentity_13 hy1 hV0 hstep2
  have hValuationEqOne_4 :=
    rpowNatCastRpowMul k ε ε₀ absSub_3 (absSub_2 ^ 2) y V s hε₀ hAddEqBy_131 hDivNonnegIdentity_10 (by positivity) hy1 hV0 hyV hstep1
  have hRangeEqOneLePow : 0 ≤ (1 + V) ^ (4 * k + 2) := by positivity
  have hpow2 : 0 ≤ (1 + V) ^ (1 + ε) := by positivity
  exact ⟨hyV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRangeEqOneLePow),
    hValuationEqOne_4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2)⟩

end Arithmetic.Deduction.BinaryValues
