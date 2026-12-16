module
public import P.DiophantineApplications.BinaryPolynomialValues.SuccBoxMem
public import P.DiophantineApplications.BinaryPolynomialValues.EvalEqCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues

open MvPolynomial

theorem pderivFinsupp : MvPolynomialSupportCondition_2 := by
  classical
  intro F k e hk he hF hmkImpl
  obtain ⟨mk, hmkImpl, hmk0, hmk1⟩ := hmkImpl
  set h := (pderiv 0)^[k - 2] F with hh
  set mt : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 k with hmt
  have hSubNeNormPosIff : mt 0 = 2 := by simp [hmt]
  have hHshift : mt 1 = k := by simp [hmt]
  have hshift : ∀ m : Fin 2 →₀ ℕ, (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 0 = m 0 + (k - 2) ∧
      (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 1 = m 1 := by
    intro m; simp
  have hsupp : ∀ m ∈ h.support, (m 0 + m 1 ≤ k + 1 ∧ ¬ (m 0 = 1 ∧ m 1 = k)) ∨ m = mt := by
    intro m hm
    obtain ⟨r, -, hc⟩ := AbsPowPosAndPosOrNegAndNegOfMulPosTheory.pderivEqCoeff (k - 2) F m
    have isHomogeneousGt : m + Finsupp.single 0 (k - 2) ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [hc, h0, zero_mul]
    obtain ⟨h1, h2⟩ := hF _ isHomogeneousGt
    obtain ⟨a0, a1⟩ := hshift m
    rw [a0, a1] at h1 h2
    rcases h1 with h1 | ⟨h1, h1Impl⟩
    · left; omega
    · right; ext i; fin_cases i <;> simp [hmt] <;> omega
  have hmem : mt ∈ h.support := by
    obtain ⟨r, hr, hc⟩ := AbsPowPosAndPosOrNegAndNegOfMulPosTheory.pderivEqCoeff (k - 2) F mt
    have hmk' : mt + Finsupp.single 0 (k - 2) = mk := by
      ext i; fin_cases i <;> simp [hmt] <;> omega
    rw [MvPolynomial.mem_support_iff] at hmkImpl ⊢
    rw [hc, hmk']
    exact mul_ne_zero hmkImpl hr
  obtain ⟨C, hcomapImpl, hC⟩ := AbsPowPosAndPosOrNegAndNegOfMulPosTheory.sMemEval k (h.coeff mt) (MvPolynomial.mem_support_iff.mp hmem)
    ((h.support.erase mt).filter fun m => m 0 = 0) ((h.support.erase mt).filter fun m => ¬ m 0 = 0)
    h.coeff (fun m => m 0) (fun m => m 1)
    (fun m hm => MvPolynomial.mem_support_iff.mp
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
    (by
      intro m hm m' hm' h1
      have h0 := (Finset.mem_filter.mp hm).2
      have h0Impl := (Finset.mem_filter.mp hm').2
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [h0, h0Impl]
      · exact h1)
    (by
      intro m hm
      obtain ⟨hm1, hm0⟩ := Finset.mem_filter.mp hm
      obtain ⟨hNeInProof, hms⟩ := Finset.mem_erase.mp hm1
      rcases hsupp m hms with h1 | h1
      · exact ⟨by omega, h1⟩
      · exact absurd h1 hNeInProof)
    he
  refine ⟨C, hcomapImpl, fun B σ G s t hB hPowLeMul_2 hσ hG hs ht hpts =>
    hC B σ G s t hB hPowLeMul_2 hσ hG hs ht fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpts i
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hvImpl := AbsPowPosAndPosOrNegAndNegOfMulPosTheory.evalEqCoeff_6 h hmem (s i) (t i)
  rw [hSubNeNormPosIff, hHshift] at hvImpl
  rw [hvImpl] at h5
  exact h5

end Arithmetic.Deduction.BinaryValues
