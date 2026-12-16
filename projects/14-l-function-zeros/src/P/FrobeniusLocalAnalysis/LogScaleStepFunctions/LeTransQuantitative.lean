module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpLog

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem leTransQuantitative {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {c₁ c c' : ℕ} (h : NeZeroExpCondition L w c₁ c) (hc : c ≤ c') :
    NeZeroExpCondition L w c₁ c' := by
  intro β sc g hW a q hq0Impl hst hon ha1Impl hq hLogLePow_13
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hWcImpl : w.AlgebraMapCondition_4 c sc g sc.T := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w hW hT hc
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.1.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hS : sc.ω.S.Nonempty := by
    by_contra hNeInProof
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    have h1 := sc.ω.expLeAdd
    rw [hNeInProof, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hS
  have hY : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans (sc.existsComputableEffectiveCase P hP).2
  have hq' : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 hc) (pow_nonneg hY _)) hq
  obtain ⟨J⟩ := h β sc g hWcImpl a q hst hon ha1Impl hq' hLogLePow_13
  have isPreconnectedInProof_12 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hc
  refine ⟨⟨J.Y, J.eqv, J.topInProof_2, J.fix, fun X hX => ?_, J.names⟩⟩
  obtain ⟨y, hy, hd⟩ := J.approx X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono isPreconnectedInProof_12,
    hy.ht.trans (mul_le_mul_of_nonneg_left isPreconnectedInProof_12 (by linarith))⟩, hd⟩

end ArtinLSeries.IsGaloisBigOperatorsTheory
