import P.LocalDegreesAtPrimes.ImageDefectBasics.MatrixSubCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.SubDegCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesRelCondition

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix

namespace MatrixSubCondition

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem fromRowsEqT (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    projLeftMatrix κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, projLeftMatrix]

theorem fromColsIdentity_5 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) =
        c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem fromRowsLeQ [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ}
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem submoduleSystemBound_8 (A : SubmoduleMaskElimMaskData) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ) ≤
      SubmoduleSystem.Sub.comap (intMatrixCast A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - intMatrixCast A.F (c • inclRightMatrix κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : arithmeticAction A.M.W (intMatrixCast A.F t) x = 0 := (Submodule.mem_bot A.F).1 (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hx.2)
  refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [arithmeticActionIdentity_8, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [arithmeticActionEqSum, Pi.zero_apply, intMatrixCast, Matrix.map_apply] at this
    simpa [arithmeticActionEqSum, intMatrixCast, inclRightMatrix] using this
  · simp only [arithmeticActionEqSum, intMatrixCast, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inclRightMatrix, one_apply]

end MatrixSubCondition

open MatrixSubCondition in
theorem hqNatCastNeZero (mul : ElimConditionValuationCondition.MatrixSubCondition_7) (evalDistinct : ElimConditionValuationCondition.MatrixSubCondition_4) (proj : ElimConditionValuationCondition.SubMatrixCondition_2)
    (smul : ElimConditionValuationCondition.SubMatrixCondition) (congr : ElimConditionValuationCondition.MatrixSubCondition_6) : MatrixSubCondition := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change ElimConditionValuationCondition.addLeCard A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have hkerImpl : A.B.toGaussianGeometry.IsStepGenerated (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) :=
    SubmoduleSystem.GeneratedBy.inf hS (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot κ))
  have hmul := mul A (projLeftMatrix κ ι) g S hS
  rw [fromRowsEqT, congr A g ((q : ℤ) • inclRightMatrix κ ι) _ (submoduleSystemBound_8 A t _ S),
      smul A _ _ hkerImpl hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have himgImpl := evalDistinct A g (fromCols 0 1) (q : ℤ) q S hS hq' (fromColsIdentity_5 t _)
      (fromRowsLeQ ht)
  have hCutEqMin := proj A (S.map (intMatrixCast A.F g)) (SubmoduleSystem.GeneratedBy.map _ hS)
  have hrows := MatrixDegreeCalculus.cardBound_11 (g := g) fun _ =>
      ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := MatrixDegreeCalculus.logBound_147 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := MatrixDegreeCalculus.logBound_132 (Fintype.card (κ ⊕ ι))
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast A.F t) S, add_mul] at himgImpl
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open Arithmetic.AllDegreesForm

namespace LogDegCondition_2

theorem logNonneg_19 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end LogDegCondition_2

theorem gamSumEmpty (gam : SubBigOperatorsTheory.PrimesLogCondition_2) : LogDegCondition_2 := by
  intro A k E e he hR
  have h := gam A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := LogDegCondition_2.logNonneg_19 E.H E.sumR hR
  have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end
