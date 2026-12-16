import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

namespace Arithmetic.MilnorWood.VolumePositivity

theorem hdiffExistsDerivation : DualCutOutInWeightCondition := by
  intro bGt diamondInProof _ mulNePow diamondInProof_2 n X _ U β hU hβ h ε hε
  have hα : U.ContinuousOnClosedBallCondition U.α :=
    Submodule.subset_span (bGt.detIdentityZeroLeOne (n + 1) X U hU.1).2.2.2.2.2.2.1
  have hExpBound_9 : (0 : ℝ) < ε / 2 := by positivity
  have hsum : U.ContinuousOnClosedBallCondition ((ε / 2) • U.α + β) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hα) hβ
  have key : 0 < U.integralIdentity ((ε / 2) • U.α + β) := by
    rcases h with h | h
    · have ht := h (2 / ε) (by positivity)
      have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (U.α + (2 / ε) • β) :=
        Submodule.add_mem _ hα (Submodule.smul_mem _ _ hβ)
      have evalEqNatDegree := (diamondInProof n X U _ hU primeFactorsInProof_6).2.1 (ε / 2) hExpBound_9
      have heq : (ε / 2) • (U.α + (2 / ε) • β) = (ε / 2) • U.α + β := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [← heq, evalEqNatDegree]
      exact mul_pos (pow_pos hExpBound_9 _) ht
    · have hsecImpl := mulNePow n X U hU
      have hle := (diamondInProof_2 n X Empty U (fun i => i.elim) hU (fun i => i.elim)).2 ((ε / 2) • U.α) β
        (Submodule.smul_mem _ _ hα) hβ h
      rw [(diamondInProof n X U U.α hU hα).2.1 (ε / 2) hExpBound_9, hsecImpl.2.1] at hle
      exact lt_of_lt_of_le (mul_pos (pow_pos hExpBound_9 _) (Nat.cast_pos.mpr hsecImpl.1)) hle
  have hInlIdentityIdentity := (diamondInProof n X U _ hU hsum).2.2.2.2.2.2.1 key (ε / 2) hExpBound_9
  convert hInlIdentityIdentity using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Arithmetic.MilnorWood.VolumePositivity
