import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

noncomputable section
namespace Arithmetic.E.RuleSystemTransfer

theorem powLeJ_4 {b : ℕ} {J t : ℝ} (hb : 20 ≤ b) (ht : 8 ≤ t)
    (hJImpl : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J := by
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have h3 : t ^ 3 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Impl (by omega)
  have h8Impl : 8 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have e : t ^ 3 = t * t ^ 2 := by ring
  linarith

theorem powBoundInProof_553 {Q : ℕ} {t : ℝ} (hQ : 100 ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    400 * (Q : ℝ) ^ 14 ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ1Impl : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have depCondition_6 : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hPowEqPowAdd_2 : (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 = (Q : ℝ) ^ 16 := by ring
  have hPowEqPowLePowRight_10 : (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ hQ1Impl (by norm_num)
  have hPowEqPowMul_17 : (Q : ℝ) ^ 600 = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
  have toIntegerInProof : ((Q : ℝ) ^ 200) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  linarith

theorem depthSize_2 : ArithmeticAllDegreesFormCondition_19 := by
  intro _ n b C Q c₀ J t hB hQ hn ht
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ1Impl : (1 : ℝ) ≤ Q := by linarith
  have elimInProof_170 : (Q : ℝ) ≤ t := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQ1Impl (by norm_num)
      _ ≤ t := ht
  have hExpIdentity_15 : (8 : ℝ) ≤ t := by linarith
  have hJImpl : 8 * t ^ 2 ≤ J := powLeJ_4 hB.hBBound hExpIdentity_15 hB.hPowLeJ
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith [hB.powBoundInProof_9]
  have h12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ hQ1Impl (show 1 ≤ 12 by norm_num))
  have h13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ hQ1Impl (show 1 ≤ 13 by norm_num))
  have hValuationSubringEqMul : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left hJ0Impl (by norm_num) h12
  have hMulIdentity_105 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left hJ0Impl (by norm_num) h13
  have hPowIdentity_959 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have hPowIdentity_443 : 0 ≤ J / (Q : ℝ) ^ 13 := by positivity
  have hmul : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [insertRange_5, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast (show i ≤ Q ^ 13 + 1 by omega)
      have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hupImpl : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hi' hPowIdentity_443
      have hlowImpl : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := mul_nonneg hi0Impl hPowIdentity_443
      have e : ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) = J + J / (Q : ℝ) ^ 13 := by
        rw [add_mul, hmul, one_mul]
      have ht2Impl : 0 ≤ t ^ 2 := sq_nonneg t
      unfold insertRange_3
      constructor <;> linarith
  · have hc : (insertRange_5 J t Q).card ≤ Q ^ 13 + 3 := by
      unfold insertRange_5
      calc _ ≤ ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => insertRange_3 J t Q + i * (J / (Q : ℝ) ^ 13)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (Q ^ 13 + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Q ^ 13 + 3 := by rw [Finset.card_range]
    have hc' : ((insertRange_5 J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by exact_mod_cast hc
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans (by norm_num) h13
    have h4 : (Q : ℝ) ^ 13 + 3 ≤ 4 * (Q : ℝ) ^ 13 := by linarith
    have hstepImpl : 100 * (n : ℝ) * (insertRange_5 J t Q).card ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) (hc'.trans h4) (Nat.cast_nonneg _)
        (by positivity)
    have e : 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) = 400 * (Q : ℝ) ^ 14 := by ring
    linarith [powBoundInProof_553 hQ ht]

end Arithmetic.E.RuleSystemTransfer
