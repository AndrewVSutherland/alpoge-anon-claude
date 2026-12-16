module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

def u₀ (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F :=
  E.spanUniv (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def hasStrictFDerivAtInProof (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F := (E.A)⁻¹ • spanUniv_12 F

theorem rangeIdentity_8 (F : E.LocalLogConditionRLeTopLeData) : F.u = E.A • u₀ F := rfl

theorem valueNeZero_210 (E : LocalResolutionData L) : E.A ≠ 0 := by
  have hb : 0 < E.g.β := E.g.hValuePos
  have hZImpl : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  intro h
  have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [LocalResolutionData.A, NNReal.coe_zero, Real.coe_toNNReal _ (mul_pos hb hZImpl).le] at h'
  exact (mul_pos hb hZImpl).ne' h'

theorem spanUnivIdentity_8 (F : E.LocalLogConditionRLeTopLeData) : E.A • (u₀ F ⊞₂ hasStrictFDerivAtInProof F) = F.u ⊞₂ spanUniv_12 F := by
  rw [RadialMetricAction.boxIdentity, hasStrictFDerivAtInProof, smul_smul, mul_inv_cancel₀ (valueNeZero_210 E), one_smul, rangeIdentity_8]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory

end
