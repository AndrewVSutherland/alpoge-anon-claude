import P.EffectiveHeightBounds.KappaConstants.FinitePlaceNumberField
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

theorem castNonnegMatrixIdentity {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : ComputableCondition_12 A)
    (hP : NumberFieldFinitePlaceCondition_9 C) (hadmImpl : NumberFieldCondition_24) (hNe : NumberFieldCondition_21) (hunitInProof_7 : NumberFieldFinitePlaceCondition_8) :
    ComputableCondition_7 (maxInProof_32 A C) := by
  intro n q d t hn K _ _ hd L hgen x hx finsuppSingle_53 hbig
  obtain ⟨hL0Impl, hD0, _, hLr⟩ := hunitInProof_7 K n q L ∅
  have hHcast : 1 ≤ listHeightLog L := by simp only [listHeightLog]; linarith
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hC0Impl : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have matrixIdentity_56 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ maxInProof_32 A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ maxInProof_32 A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at matrixIdentity_56
  have ha1Impl : (1 : ℝ) ≤ maxInProof_32 A C n q d t := by nlinarith
  have hpos : 0 ≤ (maxInProof_32 A C n q d t : ℝ) * listHeightLog L := by positivity
  have hx0 : 0 ≤ affineHeight x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have htrImpl := hadmImpl K n q L x
  by_cases hq : q ≤ n
  · have hqnImpl : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * affineHeight x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have lamInProof_78 : listHeight L ≤ (maxInProof_32 A C n q d t : ℝ) * listHeightLog L := by
    have : listHeight L ≤ listHeightLog L := by simp only [listHeightLog]; linarith
    nlinarith
  have hOneLeLog : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    finsuppSingle_53 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans lamInProof_78)
  obtain ⟨T, infinitePlaceInProof_42, submoduleZMod_2, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx hOneLeLog
  have coeffInProof_56 : (A n q d (2 * t + 1) : ℝ) * listHeightLog L ≤ (maxInProof_32 A C n q d t : ℝ) * listHeightLog L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have hsmImpl_2 : ∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ (A n q d (2 * t + 1) : ℝ) * listHeightLog L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => finsuppSingle_53 y hy (h.trans coeffInProof_56)
  have hCardEqBy_7 : (A n q d (2 * t + 1) : ℝ) * listHeightLog L < affineHeight x := lt_of_le_of_lt coeffInProof_56 hbig
  have key := hS n q d (2 * t + 1) hn K hd L x hx hsmImpl_2 hCardEqBy_7 T infinitePlaceInProof_42 submoduleZMod_2 hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have pderivInProof_11 : (C n q : ℝ) * listHeightLog L * (2 * ((t : ℝ) + 1)) ≤ affineHeight x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * listHeightLog L ≤ (maxInProof_32 A C n q d t : ℝ) * listHeightLog L :=
      mul_le_mul_of_nonneg_right matrixIdentity_56 (by linarith)
    nlinarith
  have hAlgebraMapIdentity_52 : (C n q : ℝ) * listHeightLog L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * affineHeight x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact pderivInProof_11
  nlinarith

end ExplicitBounds.SubspaceTheorem
