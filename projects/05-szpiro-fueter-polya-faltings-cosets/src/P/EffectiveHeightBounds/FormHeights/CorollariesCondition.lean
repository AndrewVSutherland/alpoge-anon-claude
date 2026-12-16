module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth
public import P.DiophantineApplications.AbcStatementSettings.NoVanishingSubsum

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def CorollariesCondition_264 : Prop := ∀ κ C : ℝ, κ < 3 → ¬ Corollaries.UnivGcdCondition_3 4 κ C

theorem corollariesExp {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hZImpl : UnivGcdCondition_7)
    (h2 : UnivGcdCondition_6) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.UnivGcdCondition_3 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd hValuationLeOne i
  have hNeInProof : ∀ j, a j ≠ 0 := by
    intro j hj
    have := hValuationLeOne {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this <;> omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := hZImpl n a hgcd hNeInProof
  have hNatDegreeEqBy_3 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have hUnivConditionEqBy : NoVanishingSubsum (fun j => (a j : ℚ)) := by
    intro I hI hSupportMonomialIdentity h
    apply hValuationLeOne I hI hSupportMonomialIdentity
    simp only at h
    exact_mod_cast h
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) hNatDegreeEqBy_3 hUnivConditionEqBy
  rw [hH, h2.2] at key
  have hradImpl : AbcStatement.naturalRadical ((∏ j, a j).natAbs) = primeFactorsInProof (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [hradImpl]
  have hr0 : (0 : ℝ) < primeFactorsInProof (∏ j, (a j).natAbs) := by linarith
  have hk0Impl : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (hNeInProof i)
  have hsup : 0 < arithmeticRoth_4 a := lt_of_lt_of_le (by linarith) (hle i)
  have hU' := mul_le_mul_of_nonneg_left hU hk0Impl
  calc |(a i : ℝ)| ≤ arithmeticRoth_4 a := hle i
    _ = Real.exp (Real.log (arithmeticRoth_4 a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (primeFactorsInProof (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (primeFactorsInProof (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]

end Arithmetic.Roth.Subspace
