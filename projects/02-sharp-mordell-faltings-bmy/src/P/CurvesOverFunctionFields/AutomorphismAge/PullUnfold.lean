import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem pullUnfold : CardConditionCondition_22 := by
  intro hC arithmeticSubmoduleMatrix_87 toBlocksInProof_3 L K _ _ _ _ X E φ e ζ d s hP
  obtain ⟨-, hp1, hA⟩ := toBlocksInProof_3 L K X
  have hI := hC.placeCondition
  have hAevalEqPow : ∀ n : ℕ, pull X φ ^ n = pull X (φ ^ n) := fun n => ((hA φ φ).2.2.1 n).2.symm
  have hmapImpl : ∀ v ∈ X.R 2 E, pull X φ v ∈ X.R 2 E := by
    intro v hvImpl
    unfold Frame.R at hvImpl ⊢
    rw [hI] at hvImpl ⊢
    intro P
    obtain ⟨P0, rfl⟩ := (hA φ φ).2.2.2.1.2 P
    by_cases hv0Impl : v = 0
    · left; rw [hv0Impl, map_zero]
    have h1 := ((arithmeticSubmoduleMatrix_87 L K K X X φ).2.2 P0 (arithmeticActionImpl φ P0) rfl).1 v hv0Impl
    have h2 := hvImpl P0
    rw [P0.valuationIdentityIff hv0Impl] at h2
    right
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
    rw [hP.inv P0]
    change _ ≤ (arithmeticActionImpl φ P0).valuationIdentity (φ v * X.D (φ X.x) ^ 2)
    linarith
  have hdegImpl : ((2 : ℤ) • X.K + E).asIdealEqP = 2 * (genusImpl L K : ℤ) - 2 + d := by
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7 L K X, hP.card]
    have := congrArg (Nat.cast : ℕ → ℤ) hP.deg
    push_cast at this
    linarith
  have hst := hP.intermediateFieldAlgebraicNumbers
  have hderivLift := hC.ratFunc_10 L K ((2 : ℤ) • X.K + E) (by rw [hdegImpl]; omega)
  rw [hdegImpl] at hderivLift
  have hfr : (finrank L (X.R 2 E) : ℤ) = 2 * (genusImpl L K : ℤ) - 2 + d + 1 - genusImpl L K := hderivLift
  refine ⟨⟨hP.pos, hP.prim, hC.ratFunc_5 L K _, hmapImpl, fun v _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [hAevalEqPow, hP.pow, hp1, Module.End.one_apply]
  · have := hP.deg
    omega
  · rw [hdegImpl]
    have := hP.deg
    omega
  · intro j hj
    obtain ⟨v, hvImpl, hv0Impl⟩ : ∃ v ∈ X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j), v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hb
      apply hj
      unfold finInf
      rw [hb]
      simp
    have logHeightLeFinrank : pull X φ v = ζ ^ j • v := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hvImpl).2
    have hpowImpl : ∀ n : ℕ, (pull X φ ^ n) v = (ζ ^ j) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, logHeightLeFinrank, map_smul, ih, smul_smul, ← pow_succ']
    have h1 := hpowImpl (orderOf φ)
    rw [hAevalEqPow, pow_orderOf_eq_one, hp1, Module.End.one_apply] at h1
    have h3 : (ζ ^ j) ^ orderOf φ = 1 := by
      by_contra hNeInProof
      apply hv0Impl
      have h4 : ((ζ ^ j) ^ orderOf φ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hNeInProof)
    rw [← pow_mul] at h3
    exact (hP.prim.pow_eq_one_iff_dvd _).1 h3

end Arithmetic.FunctionFieldCurves.AutomorphismAge
