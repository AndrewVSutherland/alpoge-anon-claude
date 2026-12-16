module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ToNNRealEqZero

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace ToNNRealOneToNNRealLeToNNRealTheory

theorem expPos_4 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {k : ℤ} (hk : ExpCondition_10 h η β k) :
    (0 ≤ k ∧ k < logInProof_13 η) ∧ RampProfiles.ExpCondition_12 η β k := by
  have hh := hN.h_pos; have hη := hN.hValuePos_2; have hβ := hN.hValuePos; have hβ' := hN.hLe_12
  obtain ⟨h1, h2⟩ := hk
  unfold artinLSeriesCutOutInWeight_3 at h1 h2
  unfold measureUnitAddTorus at h2
  have e0 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by linarith)
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · by_contra hc
    push_neg at hc
    have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hc.le
    have : Real.exp (k * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk hη.le)
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact h3
    unfold logInProof_13
    rw [Int.lt_ceil]
    linarith

theorem mulLeCexp_2 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {k : ℤ} (hk : ¬ExpCondition_10 h η β k) {l : ℕ} {b : ℝ} (hb0Impl : 0 ≤ b)
    (hb1 : b ≤ 1) : maxMin_4 h β r b (r * b) l (measureUnitAddTorus h η k) ≤ cexpInProof_2 β r := by
  have hh := hN.h_pos; have hr := hN.hOneLeR; have hβ := hN.hValuePos; have hβ' := hN.hLe_12
  have hη := hN.hValuePos_2; have existsCongr := hN.hLe_3
  have ha := valuePos_94 hh
  have hρ := unfoldLt_2 (β := β) hr
  have hD : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hR0Impl : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have sqrtCard_3 : 60 * (r : ℝ) ≤ β * artinLSeriesCutOutInWeight β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold artinLSeriesCutOutInWeight
    linarith
  have hab : artinLSeriesCutOutInWeight_3 h * b ≤ artinLSeriesCutOutInWeight_3 h := mul_le_of_le_one_right ha.le hb1
  have hm1 := min_le_left (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k)
  have hm2Impl := min_le_right (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k)
  have hcaseImpl : 6 * min (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) - 2 * measureUnitAddTorus h η k ≤ 4 * artinLSeriesCutOutInWeight_3 h - 2 * artinLSeriesCutOutInWeight_3 h * β := by
    unfold ExpCondition_10 at hk
    rcases not_and_or.1 hk with hlowImpl | hAddBound_17
    · push_neg at hlowImpl
      have hexpImpl : Real.exp η ≤ 1 + 2 * η := by
        have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
        rw [abs_of_pos hη] at this
        linarith [le_abs_self (Real.exp η - 1)]
      have hμ1 : measureUnitAddTorus h η k ≤ h * Real.exp (k * η) * (1 + 2 * η) := by
        unfold measureUnitAddTorus
        rw [show ((k : ℝ) + 1) * η = k * η + η by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hexpImpl (mul_pos hh (Real.exp_pos _)).le
      have coeffFinsupp_4 : h * Real.exp (k * η) * (1 + 2 * η) ≤ artinLSeriesCutOutInWeight_3 h * (1 - β) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_right hlowImpl.le (by linarith)
      have e1 := mul_le_mul_of_nonneg_left existsCongr ha.le
      have e2 : 0 ≤ artinLSeriesCutOutInWeight_3 h * β * η := mul_nonneg (mul_nonneg ha.le hβ.le) hη.le
      nlinarith [mul_nonneg ha.le hβ.le]
    · push_neg at hAddBound_17
      linarith
  have hkeyImpl : 3 * artinLSeriesCutOutInWeight_3 h * b + max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * measureUnitAddTorus h η k) ≤
      4 * artinLSeriesCutOutInWeight_3 h - 2 * artinLSeriesCutOutInWeight_3 h * β := by
    have := mul_le_mul_of_nonneg_left hβ' ha.le
    rcases le_total 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * measureUnitAddTorus h η k) with hc | hc
    · rw [max_eq_right hc]; linarith
    · rw [max_eq_left hc]; linarith
  have hT0Impl := le_max_left (0 : ℝ) (6 * min (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * measureUnitAddTorus h η k)
  unfold maxMin_4 cexpInProof_2
  rw [div_le_div_iff₀ hD (by linarith)]
  generalize max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) (measureUnitAddTorus h η k) - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * measureUnitAddTorus h η k) = T at hkeyImpl hT0Impl ⊢
  have e1 : T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤ T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) hT0Impl
  have e2 : (artinLSeriesCutOutInWeight β r : ℝ) / 2 * (3 * artinLSeriesCutOutInWeight_3 h * b + T) ≤ (artinLSeriesCutOutInWeight β r : ℝ) / 2 * (4 * artinLSeriesCutOutInWeight_3 h - 2 * artinLSeriesCutOutInWeight_3 h * β) :=
    mul_le_mul_of_nonneg_left hkeyImpl (by linarith)
  have e3Impl : artinLSeriesCutOutInWeight_3 h * r * b ≤ artinLSeriesCutOutInWeight_3 h * r := mul_le_of_le_one_right (mul_nonneg ha.le hr0) hb1
  have e4 : artinLSeriesCutOutInWeight_3 h * (60 * r) ≤ artinLSeriesCutOutInWeight_3 h * (β * artinLSeriesCutOutInWeight β r) := mul_le_mul_of_nonneg_left sqrtCard_3 ha.le
  have e5 : 0 ≤ artinLSeriesCutOutInWeight_3 h * β * artinLSeriesCutOutInWeight β r := mul_nonneg (mul_nonneg ha.le hβ.le) hR0Impl
  have hN' : 3 * artinLSeriesCutOutInWeight_3 h * (r * b + artinLSeriesCutOutInWeight β r * b / 2) + T * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * artinLSeriesCutOutInWeight β r * artinLSeriesCutOutInWeight_3 h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℝ) ≤ 3 * artinLSeriesCutOutInWeight_2 β r)]

theorem toNNRealLeOne_5 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) :
    Real.toNNReal ((2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r)) ≤ 1 := by
  have hρ := unfoldLt_2 (β := β) hN.hOneLeR
  have hErrEqMulLeMulOfNonnegRight : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hR0Impl : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hMulBound_33 := mul_nonneg hN.hValuePos.le hR0Impl
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal ((div_le_one (by linarith)).2 (by rw [hErrEqMulLeMulOfNonnegRight]; linarith))
    _ = 1 := Real.toNNReal_one

theorem mulLeCexp (hN : PowBoundAddBoundLamSqLeData h η β r k₀) :
    (2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r) ≤ cexpInProof_2 β r := by
  have hMulBound_33 := mul_nonneg hN.hValuePos.le (Nat.cast_nonneg (α := ℝ) (artinLSeriesCutOutInWeight β r))
  unfold cexpInProof_2
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem castPosUnfold (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) : (RampProfiles.logbPrimeSmul r η k₀ i).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.hOneLeR; omega)
  have hE : (0 : ℤ) ≤ logInProof_13 η := by
    unfold logInProof_13
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.hValuePos_2.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [RampProfiles.logbPrimeSmul, RampProfiles.subringIdentity]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [RampProfiles.logbPrimeSmul, RampProfiles.subringIdentity]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have hJNeR : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [RampProfiles.logbPrimeSmul, RampProfiles.subringIdentity]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [RampProfiles.logbPrimeSmul] at hNeInProof
    split_ifs at hNeInProof with h1 h2 h3
    all_goals first
      | exact absurd rfl hNeInProof
      | exact ⟨le_trans hN.hValueNonpos h1.1, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

theorem sumIdentity_371 (hh : 0 < h) (hr : 1 ≤ r) (b μ : ℝ) :
    ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), maxMin_4 h β r b (r * b) l μ =
      ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), ((artinLSeriesCutOutInWeight β r : ℝ) - (l : ℕ) + r) / artinLSeriesCutOutInWeight_2 β r * b := by
  have ha := (valuePos_94 hh).ne'
  have hρ := (unfoldLt_2 (β := β) hr).ne'
  have hs : ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - (l : ℕ)) = 0 := by
    have hG := Finset.sum_range_id_mul_two (artinLSeriesCutOutInWeight β r + 1)
    rw [Nat.add_sub_cancel] at hG
    have hF := Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (artinLSeriesCutOutInWeight β r + 1)
    have hG' : (∑ l : Fin (artinLSeriesCutOutInWeight β r + 1), ((l : ℕ) : ℝ)) * 2 = ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * artinLSeriesCutOutInWeight β r := by
      rw [hF]
      have hc := congrArg (Nat.cast (R := ℝ)) hG
      push_cast at hc
      linear_combination hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  simp only [maxMin_4]
  generalize max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) = T
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ l : Fin (artinLSeriesCutOutInWeight β r + 1),
        (T / (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) - b / artinLSeriesCutOutInWeight_2 β r) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - (l : ℕ)) :=
        Finset.sum_congr rfl fun l _ => by field_simp; ring
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end ToNNRealOneToNNRealLeToNNRealTheory

end ArtinLSeries.CutOutInWeightImpl

