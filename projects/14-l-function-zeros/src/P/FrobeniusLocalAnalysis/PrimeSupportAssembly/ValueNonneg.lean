module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RpowPosOfPosNEqTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

theorem valueNonneg_4 (hN : subalgebraInProof.N = 0) : 0 ≤ subalgebraInProof.D := by
  haveI : IsEmpty (Fin subalgebraInProof.N) := by rw [hN]; infer_instance
  obtain ⟨y, hy, -⟩ := subalgebraInProof.hNeZeroGt (fun ν => isEmptyElim ν) (by
    refine ⟨⟨∅, ?_⟩, fun c => ?_⟩
    · intro x x' _
      exact Subsingleton.elim _ _
    · simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, div_one]
      have hc : ∀ ω : MixedSampleSpace, (fun ν : Fin subalgebraInProof.N => (isEmptyElim ν : MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) ω) = c :=
        fun ω => Subsingleton.elim _ _
      simp only [hc, eq_self_iff_true, eventProbability, Set.setOf_true]
      simp)
  exact (Ext.heightNonneg _ hy.fin).trans hy.ht

end ArtinLSeries.RpowPosOfPosNEqTheory
