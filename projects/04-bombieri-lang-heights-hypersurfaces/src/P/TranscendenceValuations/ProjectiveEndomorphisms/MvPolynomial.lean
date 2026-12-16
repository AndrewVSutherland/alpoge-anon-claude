import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.ALeCard
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

namespace X

lemma integrableEqStep_3 {L : Type} [Field L] {r : ℕ} (v : AbsoluteValue L ℝ)
    (M : Matrix (Fin r) (Fin r) L) : polynomialMvPolynomial_2 v M = submoduleInProof_43 v M := rfl

lemma logBound_38 (r : ℕ) : Real.log (r.factorial : ℝ) ≤ r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)

lemma logLeMvPolynomial {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) :
    2 * Real.log (isNonarchimedeanFactorial v r) ≤ 2 * mvPolynomialInProof_2.logInProof v r := by
  by_cases hvImpl : IsNonarchimedean ⇑v
  · simp [isNonarchimedeanFactorial, mvPolynomialInProof_2.logInProof, hvImpl]
  · have h1 : isNonarchimedeanFactorial v r = (r.factorial : ℝ) * (r : ℝ) ^ r := by simp [isNonarchimedeanFactorial, hvImpl]
    have h2 : mvPolynomialInProof_2.logInProof v r = 2 * r * Real.log r := by simp [mvPolynomialInProof_2.logInProof, hvImpl]
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have hp : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (by exact_mod_cast h) r
      rw [Real.log_mul hf.ne' hp.ne', Real.log_pow]
      have := logBound_38 r
      linarith

theorem addValuationInProof : mvPolynomialInProof_2.injectiveNeSubmatrix := by
  intro L _ v r r' S hS
  obtain ⟨g, hg, hdetImpl, hle⟩ := ProjectiveLineDynamics.injectiveNeSubmatrix v S (Fintype.linearIndependent_iff.mpr fun d hd => by
    have hSd : S.mulVec d = 0 := by
      funext l
      have h := congrFun hd l
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
    exact fun i => congrFun (hS d hSd) i)
  exact ⟨⟨g, hg⟩, hdetImpl, hle⟩

theorem lamInlInr_2 : mvPolynomialInProof_2.logLeSubmodule := by
  intro L _ v r r' M M' S T la la' a a' hM hM' hT submoduleFrame_2 hMulEqDiagonal ha hla hProdMemLa
  have h := logLeSubmodule_4 v M M' S T la la' a a' hM hM' hT submoduleFrame_2 hMulEqDiagonal ha hla hProdMemLa
  have hk := logLeMvPolynomial v r
  rw [integrableEqStep_3, integrableEqStep_3]
  linarith

theorem relHcard : mvPolynomialInProof_2.finitePlaceLeHeight := by
  intro L _ _ r M hM
  obtain ⟨h1, h2⟩ := ProjectiveLineDynamics.finitePlaceLeHeight M hM
  have hl := logBound_38 r
  have hn : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl hn
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨fun S => ?_, fun v => ?_⟩
  · have h := h1 S
    simp only [integrableEqStep_3]
    linarith
  · have h := h2 v
    rw [integrableEqStep_3]
    linarith

theorem mvPolynomialInProof_568 : mvPolynomialInProof_2.aLeCard := by
  intro L Pt ι _ _ V V' g Z Z' hVV hg hZZ
  obtain ⟨z, z', c, hz, hz', hd, hd', H⟩ := ProjectiveLineDynamics.aLeCard V V' g Z Z' hVV hg hZZ
  refine ⟨z, z', c, hz, hz', hd, hd', fun v s t a a' hst ht ha hla hProdMemLa => ?_⟩
  have h := H v s t a a' hst ht ha hla hProdMemLa
  have hk := logLeMvPolynomial v (finrankLeMinpoly V Z)
  rw [integrableEqStep_3, integrableEqStep_3]
  linarith

end X

end ProjectiveLineDynamics
