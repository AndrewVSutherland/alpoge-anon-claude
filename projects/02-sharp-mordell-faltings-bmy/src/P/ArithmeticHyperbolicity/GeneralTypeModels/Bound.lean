import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace projectiveVarietiesSmooth_2

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem differentialEqAevalAeval {p : ℕ} (D : Derivation L K K) (Y : Fin p → K) (P : MvPolynomial (Fin p) L) :
    D (MvPolynomial.aeval Y P) =
      ∑ j, MvPolynomial.aeval Y (MvPolynomial.pderiv j P) * D (Y j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ, Finset.sum_add_distrib, add_mul]
  | mul_X P i h =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, h, smul_eq_mul,
      MvPolynomial.pderiv_X, Finset.mul_sum]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Pi.single_apply, apply_ite, map_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_one]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem univMembership {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun a _ => hM _ _) _

theorem bound {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) (i : Fin n) (h x : K) (r : Fin n → K) (hr : ∀ a, r a ∈ O)
    (hh : 1 ≤ O.valuation h) (hdetImpl : (M.updateCol i (x • r)).det = h * M.det) :
    O.valuation M.det ≤ O.valuation x := by
  have hd : (M.updateCol i r).det ∈ O := by
    refine univMembership O _ fun a j => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [hr a, hM a j]
  rw [Matrix.det_updateCol_smul] at hdetImpl
  calc O.valuation M.det ≤ O.valuation h * O.valuation M.det := le_mul_of_one_le_left' hh
    _ = O.valuation x * O.valuation (M.updateCol i r).det := by rw [← map_mul, ← hdetImpl, map_mul]
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hd) _
    _ = O.valuation x := mul_one _

end projectiveVarietiesSmooth_2

theorem projectiveVarietiesSmooth_2 : OrderCondition_6 := by
  intro integralNormalizationInProof L K _ _ _ _ E p e O π u D y hE hL hπ hu he hD hy
  set W := O.comap (algebraMap E K) with hWdef
  set Y : Fin p → K := fun i => (y i : K) with hAlgebraMapEqAeval
  have hu0 : (u : K) ≠ 0 := by exact_mod_cast hu.1
  have hUMemO : O.valuation (u : K) < 1 := (comapIffValuation_15 (algebraMap E K) O u).1 hu.valuationLtOne_8
  have hW : W ≠ ⊤ := by
    intro hW
    have h1 : u⁻¹ ∈ W := hW ▸ ValuationSubring.mem_top _
    have h2 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 h1)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    exact absurd hUMemO (not_lt.2 ((inv_le_one₀ h3).1 h2))
  have subringMembership_2 : ∀ a : L, algebraMap L E a ∈ W := fun a => by
    rw [hWdef, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hL a
  have hyWImpl : ∀ i, y i ∈ W := fun i => ValuationSubring.mem_comap.2 (hy i)
  obtain ⟨P, i, hP, hPi⟩ := integralNormalizationInProof L E p W y hE hW subringMembership_2 hyWImpl
  have hcoe : ∀ Q : MvPolynomial (Fin p) L, algebraMap E K (MvPolynomial.aeval y Q) =
      MvPolynomial.aeval Y Q := fun Q => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have hValuationEqBy_17 : 1 ≤ O.valuation (MvPolynomial.aeval Y (MvPolynomial.pderiv i P)) := by
    by_contra h
    rw [not_le, ← hcoe, ← comapIffValuation_15] at h
    exact absurd hPi (ne_of_lt h)
  set g := MvPolynomial.aeval Y P / (u : K) with hgdef
  have hg : g ∈ O := by
    have h1 := (comapIffValuation_11 (algebraMap E K) O _ _).1 ((hu.2 _).1 hP)
    rw [hcoe] at h1
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    rw [← O.valuation_le_one_iff, hgdef, map_div₀]
    exact (div_le_one₀ h3).2 h1
  have hugImpl : MvPolynomial.aeval Y P = (u : K) * g := by
    rw [hgdef, mul_div_cancel₀ _ hu0]
  set M : Matrix (Fin p) (Fin p) K := Matrix.of fun a j => D a (Y j) with hMdefImpl
  have hM : ∀ a j, M a j ∈ O := fun a j => hD a _ (hy j)
  have key : (M.updateCol i fun a => D a ((u : K) * g)).det =
      MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * M.det := by
    have := Matrix.det_updateCol_sum M i (fun j => MvPolynomial.aeval Y (MvPolynomial.pderiv j P))
    rw [smul_eq_mul] at this
    rw [← this, ← hugImpl]
    congr 2
    funext a
    rw [projectiveVarietiesSmooth_2.differentialEqAevalAeval]
    simp [hMdefImpl, mul_comm]
  have hMatrixGt : adjugateEqPerm D Y = M.det := rfl
  have hValueNeZero : π ≠ 0 := hπ.1
  have hOMembership : π ∈ O := (O.valuation_le_one_iff _).1 hπ.valuationLtOne_8.le
  have hDetEqUnivMembership : M.det ∈ O := projectiveVarietiesSmooth_2.univMembership O M hM
  rcases Nat.eq_zero_or_pos e with rfl | hEPos
  · rw [pow_zero] at he
    rw [hMatrixGt, he]
    exact ⟨mul_le_one' ((O.valuation_le_one_iff _).2 hDetEqUnivMembership) hπ.valuationLtOne_8.le,
      fun _ => (O.valuation_le_one_iff _).2 hDetEqUnivMembership⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set ε := (u : K) / π ^ (k + 1) with univErase_21
  have hValuationLtOne_4 : π ^ (k + 1) ≠ 0 := pow_ne_zero _ hValueNeZero
  have hMulDivCancelIdentity_2 : (u : K) = π ^ (k + 1) * ε := by rw [univErase_21, mul_div_cancel₀ _ hValuationLtOne_4]
  have hValuationLeOneIffIdentity_2 : ε ∈ O := by
    rw [← O.valuation_le_one_iff, univErase_21, map_div₀, he, map_pow, div_self]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hValueNeZero)
  have hValuationEqOne : ∀ a, D a ((u : K) * g) = π ^ k * (π * ε * D a g +
      g * (π * D a ε + ε * ((k : K) + 1) * D a π)) := fun a => by
    rw [Derivation.leibniz, hMulDivCancelIdentity_2, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  refine ⟨?_, fun h0 => ?_⟩
  · have hb := projectiveVarietiesSmooth_2.bound O M hM i _ (π ^ k)
      (fun a => π * ε * D a g + g * (π * D a ε + ε * ((k : K) + 1) * D a π))
      (fun a => add_mem (mul_mem (mul_mem hOMembership hValuationLeOneIffIdentity_2) (hD a g hg)) (mul_mem hg (add_mem
        (mul_mem hOMembership (hD a ε hValuationLeOneIffIdentity_2))
          (mul_mem (mul_mem hValuationLeOneIffIdentity_2 (add_mem (natCast_mem O k) (one_mem O))) (hD a π hOMembership)))))
      hValuationEqBy_17 (by rw [← key]; congr 2; funext a; rw [hValuationEqOne]; rfl)
    rw [hMatrixGt, he, pow_succ]
    rw [map_pow] at hb
    exact mul_le_mul_left hb _
  · have hIsUnitIdentity : ∀ a, D a ((u : K) * g) = π ^ (k + 1) * (ε * D a g + g * D a ε) := fun a => by
      rw [Derivation.leibniz, hMulDivCancelIdentity_2, Derivation.leibniz, Derivation.leibniz_pow, h0]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]
      ring
    have hb := projectiveVarietiesSmooth_2.bound O M hM i _ (π ^ (k + 1)) (fun a => ε * D a g + g * D a ε)
      (fun a => add_mem (mul_mem hValuationLeOneIffIdentity_2 (hD a g hg)) (mul_mem hg (hD a ε hValuationLeOneIffIdentity_2))) hValuationEqBy_17
      (by rw [← key]; congr 2; funext a; rw [hIsUnitIdentity]; rfl)
    rw [hMatrixGt, he, ← map_pow]
    exact hb

end Arithmetic.GeneralTypeModels
