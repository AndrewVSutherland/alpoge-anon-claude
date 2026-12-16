import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace opensIsAffineOpen

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def isHomogeneousEqEval_2 (Y : Model L K) (z : K) (hz : z ≠ 0) : Model L K where
  M := Y.M + 1 + Y.M
  x := Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x fun i => Y.x i * z
  x_zero := by
    have h : (0 : Fin (Y.M + 1 + (Y.M + 1))) = Fin.castAdd (Y.M + 1) (0 : Fin (Y.M + 1)) := rfl
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) 0 = 1
    rw [h, Fin.append_left, Y.x_zero]
  x_ne := by
    intro j
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) j ≠ 0
    refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
      (motive := fun j => Fin.append Y.x (fun i => Y.x i * z) j ≠ 0) (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact Y.x_ne i
    · rw [Fin.append_right]; exact mul_ne_zero (Y.x_ne i) hz
  adjoin_x := by
    rw [eq_top_iff, ← Y.adjoin_x]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
    exact Fin.append_left _ _ i

theorem castAddIdentity_8 (Y : Model L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (isHomogeneousEqEval_2 Y z hz).x (Fin.castAdd (Y.M + 1) i) = Y.x i :=
  Fin.append_left (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem natAddEqMul (Y : Model L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (isHomogeneousEqEval_2 Y z hz).x (Fin.natAdd (Y.M + 1) i) = Y.x i * z :=
  Fin.append_right (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem chartBound_3 (Y : Model L K) (z : K) (hz : z ≠ 0) (j : Fin ((isHomogeneousEqEval_2 Y z hz).M + 1)) :
    ∃ b, Y.chartImpl b ≤ (isHomogeneousEqEval_2 Y z hz).chartImpl j ∧
      (z ∈ (isHomogeneousEqEval_2 Y z hz).chartImpl j ∨ z⁻¹ ∈ (isHomogeneousEqEval_2 Y z hz).chartImpl j) := by
  refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
    (motive := fun j => ∃ b, Y.chartImpl b ≤ (isHomogeneousEqEval_2 Y z hz).chartImpl j ∧
      (z ∈ (isHomogeneousEqEval_2 Y z hz).chartImpl j ∨ z⁻¹ ∈ (isHomogeneousEqEval_2 Y z hz).chartImpl j))
    (fun b => ?_) (fun b => ?_) j
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inl ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
      simp only [castAddIdentity_8]
    · refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) b, ?_⟩
      simp only [castAddIdentity_8, natAddEqMul]
      field_simp
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inr ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) i, ?_⟩
      simp only [natAddEqMul]
      exact mul_div_mul_right _ _ hz
    · refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) b, ?_⟩
      simp only [castAddIdentity_8, natAddEqMul]
      field_simp

end opensIsAffineOpen

theorem opensIsAffineOpen : OpensIsAffineOpenCondition := by
  intro L K _ _ _ Y T
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Y, fun b => ⟨b, le_rfl⟩, fun b z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a T _ ih =>
    obtain ⟨Y', hoverImpl, hT⟩ := ih
    by_cases h0 : a = 0
    · refine ⟨Y', hoverImpl, fun b z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inl (h0 ▸ zero_mem _)
      · exact hT b z hz
    · refine ⟨opensIsAffineOpen.isHomogeneousEqEval_2 Y' a h0, fun j => ?_, fun j z hz => ?_⟩
      · obtain ⟨b', hb', -⟩ := opensIsAffineOpen.chartBound_3 Y' a h0 j
        obtain ⟨b, hb⟩ := hoverImpl b'
        exact ⟨b, hb.trans hb'⟩
      · obtain ⟨b', hb', ha'⟩ := opensIsAffineOpen.chartBound_3 Y' a h0 j
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ha'
        · exact (hT b' z hz).imp (fun h => hb' h) (fun h => hb' h)

end Arithmetic.GeneralTypeModels
