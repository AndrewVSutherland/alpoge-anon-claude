import P.EffectiveHeightBounds.FormHeights.Kappa40
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

theorem computableCondition_5 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCondition_6 A) (hSP : NumberFieldUnivConditionCondition)
    (hT : NumberFieldUnivConditionCondition_2) (h0 : NumberFieldSuccCondition) (hunitInProof_7 : NumberFieldFinitePlaceCondition_8) : ManyTermAbcWith (kappa40 A) := by
  intro n d t hn K _ _ hd x hsum hValuationLeOne
  obtain ⟨T, infinitePlaceInProof_42, submoduleZMod_2, hfr, hN1, hAddBound_28⟩ := hSP K n hn x hsum hValuationLeOne
  obtain ⟨hTorsionPointsIdentity, hContDiffIdentity⟩ := hT K n (by omega) x hsum hValuationLeOne
  obtain ⟨_, hD0, hDiscr_5, _⟩ := hunitInProof_7 K n 0 (fun _ => 0) T
  have hDPos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hDiscr_3 : 0 ≤ logRadical x := by rw [← hN1]; positivity
  have hH0 : listHeightLog (succInProof (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLogEqLogNonneg_41 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hLogLeAdd_2 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (kappa40 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [kappa40]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have hLogIdentity_161 : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have hb0Impl : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have inlInr : 0 ≤ Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) hLogIdentity_161
  have naturalInProof_40 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hLogLeAdd_2 (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (idealAbsNorm T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have haHImpl : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hLogIdentity_179 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases hbig : (A n d t' : ℝ) * listHeightLog (succInProof (K := K) n) < affineHeight (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum hValuationLeOne hbig T infinitePlaceInProof_42 submoduleZMod_2 hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight x := mul_le_mul_of_nonneg_left hTorsionPointsIdentity (by positivity)
    have hstepImpl : ((n : ℝ) + 1) * affineHeight x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight x +
        (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have hByIdentity_33 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have hAffineHeightIdentity : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * affineHeight x = affineHeight x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hstepImpl (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have hmainImpl : (t' : ℝ) * affineHeight x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 inlInr
    have h3 := mul_le_mul_of_nonneg_right hByIdentity_33 hLogIdentity_179
    have hfin : (t' : ℝ) * affineHeight x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at hbig
    rw [hH0] at hbig
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end ExplicitBounds.SubspaceTheorem
