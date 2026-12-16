import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated
open NumberField Height MvPolynomial Module

namespace ArithmeticOrderOneCentersIsolated_2

theorem aevalIdentityLeMax {F : Type} [Field F] (v : AbsoluteValue F ℝ) {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (p : Polynomial F)
    (hp : ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (mvPolynomialIffEval : Fin m → Fin r → Fin (natDegreeSupport r n + 1))
        (detNeZero_2 : Fin m → (Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1)), m ≤ inlInr_15 r n ∧
        (p.coeff k = ((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2).det ∨
          p.coeff k = -((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2).det))
    (x : ℝ) (hx : 0 ≤ x)
    (hMatrixGt : ∀ (m : ℕ) (mvPolynomialIffEval : Fin m → Fin r → Fin (natDegreeSupport r n + 1))
      (detNeZero_2 : Fin m → (Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1)), m ≤ inlInr_15 r n →
      v ((matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).submatrix mvPolynomialIffEval detNeZero_2).det ≤ x) (k : ℕ) :
    v (p.coeff k) ≤ x := by
  rcases hp k with h | ⟨m, mvPolynomialIffEval, detNeZero_2, hm, h | h⟩
  · rw [h, map_zero]
    exact hx
  · rw [h]
    exact hMatrixGt m mvPolynomialIffEval detNeZero_2 hm
  · rw [h, AbsoluteValue.map_neg]
    exact hMatrixGt m mvPolynomialIffEval detNeZero_2 hm

theorem oneBound_261 {r n : ℕ} (hn : 1 ≤ n) : 1 ≤ inlInr_51 r n := by
  have mulLeAdd : 0 < inlInr_15 r n := by unfold inlInr_15; positivity
  have heq : 0 < arithmeticOrderOneCentersIsolated_2 n := by unfold arithmeticOrderOneCentersIsolated_2; positivity
  unfold inlInr_51
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem logHeightEqZero_5 (F : Type) [Field F] [NumberField F] : logHeight ![(1 : F), 1] = 0 := by
  have h : ![(1 : F), 1] = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h, logHeight_one]

end ArithmeticOrderOneCentersIsolated_2

open ArithmeticOrderOneCentersIsolated_2 in
theorem hCoeffHRoot : ArithmeticOrderOneCentersIsolated_2 := by
  intro arithmeticLevelSeven_35 lKCondition hCoeff naturalInProof_54 hx'UInProof_2 hRoot iSupConstZero_2 hOne hPBound_6 hLog hCoeffHRoot_2 κ τ F _ _ _ _ _ _ c z n S s hcard hzs hc hD
  set r := Fintype.card {t // t ≠ s} with hr
  let e : Fin r ≃ {t // t ≠ s} := (Fintype.equivFin _).symm
  have hLogBound_67 : r + 1 = Fintype.card τ := by
    rw [hr, Fintype.card_subtype_compl (fun t => t = s), Fintype.card_subtype_eq]
    have : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have hPowNeLeftNeZeroOfMul : Fintype.card τ ≤ n := by
    rw [Fintype.card_sum] at hcard
    omega
  have hrn : r + 1 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set f := mvPolynomialInProof_345 c s e S.R
  set a : Fin r → F := fun i => z (e i).1
  obtain ⟨hzeroImpl, hjacImpl⟩ := arithmeticLevelSeven_35 κ τ F c z n S s r e hzs hD
  have hdegImpl := lKCondition κ τ F c z n S s r e hD
  set d : ℝ := (finrank ℚ F : ℝ)
  set A : ℝ := (inlInr_51 r n : ℝ) with hA
  set E : ℕ := inlInr_57 r n
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast oneBound_261 hn
  have hHCoeff := hOne F κ c hc
  have hcoord : ∀ i : Fin r, logHeight ![a i, 1] ≤ d * Real.log A + E * logHeight c + d * Real.log 2 := by
    intro i
    obtain ⟨p, hp0, hpa, hpc⟩ := naturalInProof_54 F r n f a i hn hdegImpl hzeroImpl hjacImpl
    have oneLeExpExp := hRoot F p (a i) hp0 hpa
    have hloc := iSupConstZero_2 F (Fin (p.natDegree + 1)) κ (fun k => p.coeff k) c A E hA1
      (fun v _ k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        refine aevalIdentityLeMax v f i p hpc _ (by positivity) (fun m mvPolynomialIffEval detNeZero_2 hm => ?_) k
        exact (hx'UInProof_2 F v r n f i _ hn hB hdegImpl
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m mvPolynomialIffEval detNeZero_2 hm).1)
      (fun v hvImpl k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        have hna : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v hvImpl
        refine aevalIdentityLeMax v f i p hpc _ (by positivity) (fun m mvPolynomialIffEval detNeZero_2 hm => ?_) k
        exact (hx'UInProof_2 F v r n f i _ hn hB hdegImpl
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m mvPolynomialIffEval detNeZero_2 hm).2 hna
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).2 hna))
    rw [hHCoeff] at hloc
    linarith
  have hsum : logHeight z ≤ ∑ i : Fin r, logHeight ![a i, 1] := by
    refine (hPBound_6 F τ z s hzs).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hzs, logHeightEqZero_5, zero_add]
    exact (Equiv.sum_comp e (fun t : {t // t ≠ s} => logHeight ![z t.1, 1])).symm
  have hsum' : logHeight z ≤ r * (d * Real.log A + E * logHeight c + d * Real.log 2) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum fun i _ => hcoord i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLogLeAdd_3 := hLog r n hn hrn
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := hCoeffHRoot_2 n r hn hrn
  set L : ℕ := inlInr_15 r n * (r * (natDegreeSupport r n + 1)) + r * arithmeticOrderOneCentersIsolated r n * inlInr_15 r n * (2 * n * (n + 1))
  have hAbsNonnegIdentity : (r : ℝ) * E ≤ factorialMvPolynomial n := by exact_mod_cast hcomapImpl
  have realInProof_136 : (r : ℝ) * (L + 1) ≤ factorialMvPolynomial n := by exact_mod_cast submoduleMatrix_8
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hd0Impl : 0 ≤ d := by positivity
  have listHeightLog : 0 ≤ logHeight c := logHeight_nonneg c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h1 : d * Real.log A ≤ d * L := mul_le_mul_of_nonneg_left (by rw [hA]; exact hLogLeAdd_3) hd0Impl
  have h2 : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left hLogIdentity_3 hd0Impl
  have h3 : (r : ℝ) * (d * Real.log A) ≤ r * (d * L) := mul_le_mul_of_nonneg_left h1 hr0
  have h4 : (r : ℝ) * (d * Real.log 2) ≤ r * (d * 1) := mul_le_mul_of_nonneg_left h2 hr0
  have h5 : (r : ℝ) * (L + 1) * d ≤ factorialMvPolynomial n * d := mul_le_mul_of_nonneg_right realInProof_136 hd0Impl
  have h6Impl : (r : ℝ) * E * logHeight c ≤ factorialMvPolynomial n * logHeight c := mul_le_mul_of_nonneg_right hAbsNonnegIdentity listHeightLog
  nlinarith

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
