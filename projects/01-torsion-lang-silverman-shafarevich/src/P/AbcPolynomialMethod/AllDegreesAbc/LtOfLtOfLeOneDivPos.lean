import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (traceEqMul mvPolynomialSupport_2 inrAevalIff_2)

namespace ProdUnivEqProdRangeProdRangeSuccTheory

variable {F : Type} [Field F] [NumberField F]

theorem normFinrankEqZero (hH : NumberFieldMaxCondition) : normFinrank (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : varLocalHeight (0 : 𝓞 F) = 0 := by simp [Arithmetic.modularFormCard.varLocalHeight, NumberField.house]
  linarith

theorem normFinrankBound_3 (hH : NumberFieldMaxCondition) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    normFinrank (M * ∏ i ∈ Finset.range t, f i) ≤ normFinrank M + ∑ i ∈ Finset.range t, normFinrank (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end ProdUnivEqProdRangeProdRangeSuccTheory

open ProdUnivEqProdRangeProdRangeSuccTheory in
theorem ltOfLtOfLeOneDivPos : NumberFieldCondition_30 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M hJImpl hz hg hM hMJ
  have hk0Impl : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk0Impl
  have hkInProof : (0 : ℝ) < k := by linarith
  have hKNeIdeal : (k : ℝ) ≠ 0 := ne_of_gt hkInProof
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr hkInProof
  have hL : ∀ j, 0 ≤ normFinrank (z (u j)) ∧ normFinrank (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have hNeInProof : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, normFinrankEqZero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : arithmeticAllDegreesForm_3 s z u M ≠ 0 := by
    unfold arithmeticAllDegreesForm_3
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hNeInProof j j.isLt
  have hscImpl : ((mvPolynomialSupport_2 k : ℕ) : ℝ) = 4 * k := by simp [mvPolynomialSupport_2]
  have hkH : ((traceEqMul k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [traceEqMul]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨hgjImpl, hValueNonneg_24, hγ'⟩ := hg j hj
    have hMulIdentity_113 : (0 : ℝ) < 4 * k := by linarith
    have e1 : inrAevalIff_2 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [inrAevalIff_2, hscImpl]
    refine ⟨?_, hNeInProof j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans hgjImpl (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold arithmeticAllDegreesForm_3
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [hscImpl]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) hMulIdentity_113.le
    · have e2 : (g j : ℝ) * (normFinrank (z (u j)) / ((mvPolynomialSupport_2 k : ℕ) * J)) = (g j * (normFinrank (z (u j)) / J)) / (4 * k) := by
        rw [hscImpl]; field_simp
      rw [e1, e2, hkH]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have hk2Impl : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have finsuppSingle_53 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hdivImpl : (γ j + 1 / k) / (4 * k) ≤ (g j * (normFinrank (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have fieldRangeInProof_3 : normFinrank (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ hJImpl]; linarith [(hL j).2]
      have hNormFinrankEqDivNonneg : 0 ≤ normFinrank (z (u j)) / J := div_nonneg (hL j).1 hJImpl.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast hgjImpl
      have := mul_le_mul hgk fieldRangeInProof_3 hNormFinrankEqDivNonneg (by linarith)
      nlinarith
  · have hAlgebraMapIdentity_8 : normFinrank (arithmeticAllDegreesForm_3 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold arithmeticAllDegreesForm_3
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (normFinrankBound_3 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, normFinrank (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [hkH, hscImpl]
    have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right hKBound_2 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end Arithmetic.AllDegreesForm.WeightedHomogenization
