module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticFrameCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame

namespace ArithmeticFrameCondition

theorem heightEqFinrank_3 (hB : NumberFieldHeightCondition_3) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem valueNonneg_428 {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ logHeightNatDegree g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem evalEqZero_170 {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end ArithmeticFrameCondition

open ArithmeticFrameCondition in
theorem hAMax : ArithmeticFrameCondition := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f hmonImpl hdegImpl hsep h0 h1 η hη hValueNonneg_21 hOneBound_22
  subst hdegImpl
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f hmonImpl hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have algebraMapInProof_150 : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have hValueNonnegIdentity_21 : 0 ≤ η := (valueNonneg_428 f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hNatDegreeEqCastNonneg : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hvalImpl : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have oneLeExpExp : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := evalEqZero_170 e j
    rw [hj, hvalImpl] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have hsh : logHeightNatDegree (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη hkInProof.le
  have hptImpl : ∀ t : F, evalTaylor (∏ j, (X - C (e j))) (algebraMap F L t) = k * evalTaylor f t := by
    intro t; rw [← hfe, (hM F L).2]
  have hAddZeroIdentity : evalTaylor (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), hptImpl]; exact mul_le_mul_of_nonneg_left hValueNonneg_21 hkInProof.le
  have hWiIdentity : evalTaylor (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), hptImpl]; exact mul_le_mul_of_nonneg_left hOneBound_22 hkInProof.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using oneLeExpExp 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using oneLeExpExp 1 h1 j
  obtain ⟨hroots, hsmoothInProof_2⟩ := hA' L e he he0 he1 (k * η) hsh hAddZeroIdentity hWiIdentity
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, heightEqFinrank_3 hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have hmainImpl : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [algebraMapInProof_150] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left hmainImpl hkInProof
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have h1Impl : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB hNatDegreeEqCastNonneg) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg hNatDegreeEqCastNonneg hLogIdentity_3]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := hsmoothInProof_2 (algebraMap F L t) (oneLeExpExp t ht)
    rw [heightEqFinrank_3 hB, hptImpl, algebraMapInProof_150] at h
    have hmainImpl : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + evalTaylor f t)) := by linarith
    have hc := le_of_mul_le_mul_left hmainImpl hkInProof
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + evalTaylor f t := by
      linarith [valueNonneg_428 (evalTaylor_2 f t), show evalTaylor f t = logHeightNatDegree (evalTaylor_2 f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg hNatDegreeEqCastNonneg hB0, mul_nonneg hNatDegreeEqCastNonneg hLogIdentity_3]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
