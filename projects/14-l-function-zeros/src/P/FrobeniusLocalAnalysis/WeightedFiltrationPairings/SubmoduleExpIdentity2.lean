module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.PowLeftInjMotiveTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section rightInvInProof

variable {E : LocalResolutionData L}

def elimInProof_9 (F : E.NeZeroSubmoduleExpIdentityMLeNData) (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance instNeZeroElim_6 (F : E.NeZeroSubmoduleExpIdentityMLeNData) (i : Option (Fin F.M)) : NeZero (elimInProof_9 F i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def submoduleExpIdentity_2 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : ∀ i : Option (Fin F.M), MixedSampleSpace → expIdentity E.w.D (elimInProof_9 F i)
  | none => F.X
  | some k => F.elimInProof_4 k

theorem elimCoeffIdentity_2 (F : E.NeZeroSubmoduleExpIdentityMLeNData) :
    IsUniformLocal F.X ∧ E.LocalResolutionDataCondition F.elimInProof_4 ∧ (∀ k, IsUniformLocal (E.coeffIdentity F.X (F.elimInProof_4 k))) ∧ E.LocalResolutionDataCondition (submoduleExpIdentity_2 F) := by
  have hU := F.valuationIdentity_2
  obtain ⟨hX, hXs, -⟩ := (ArithmeticProofFramework.ResidueGeometry.indepIff (E := F.X) (E' := fun ω k => F.elimInProof_4 k ω)).1 hU
  refine ⟨hX, hXs, fun k => ?_, ?_⟩
  · let e : (expIdentity E.w.D F.q × (Fin F.M → expIdentity E.w.D F.q₁)) ≃ (expIdentity E.w.D F.q × (Fin F.M → expIdentity E.w.D F.q₁)) :=
      { toFun := fun p => (fun j => p.1 j + (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        invFun := fun p => (fun j => p.1 j - (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := ExportDependsOnTheory.submoduleIndep hU e
    exact ((ArithmeticProofFramework.ResidueGeometry.indepIff (E := E.coeffIdentity F.X (F.elimInProof_4 k)) (E' := fun ω k => F.elimInProof_4 k ω)).1 h).1
  · let e : (expIdentity E.w.D F.q × (Fin F.M → expIdentity E.w.D F.q₁)) ≃ (∀ i : Option (Fin F.M), expIdentity E.w.D (elimInProof_9 F i)) :=
      { toFun := fun p i => Option.rec (motive := fun i => expIdentity E.w.D (elimInProof_9 F i)) p.1 (fun k => p.2 k) i
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun p => rfl
        right_inv := fun f => by funext i; cases i <;> rfl }
    have h := ExportDependsOnTheory.submoduleIndep hU e
    have hfunImpl : (fun o i => submoduleExpIdentity_2 F i o) = fun ω => e (F.X ω, fun k => F.elimInProof_4 k ω) := by
      funext o i
      cases i <;> rfl
    show IsUniformLocal (fun o i => submoduleExpIdentity_2 F i o)
    rw [hfunImpl]
    exact h

end rightInvInProof

theorem matrixEqDistBound_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, ∀ j, radius (F.matrixInProof_23 j) = F.distBound_5 := by
  obtain ⟨c3Impl, h3⟩ := ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.MLeNToNNRealOneTheory.residueIdentityLeTop_2 (L := L)
  refine ⟨c3Impl, fun E hE F j => ?_⟩
  have elimSym_2 : E.MatrixPosCardBitsData F.m F.c F.q := (h3 E hE F).1 F.c (by simp) F.q (by simp)
  have powDvdIdeal : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.c := ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  obtain ⟨hX, -, hEvalAddMonoidHomIdentity, -⟩ := elimCoeffIdentity_2 F
  obtain ⟨g, hg⟩ := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.conj hX (hEvalAddMonoidHomIdentity j)
  unfold NeZeroSubmoduleExpIdentityMLeNData.matrixInProof_23 NeZeroSubmoduleExpIdentityMLeNData.distBound_5
  rw [← hg, ← (E.ℛ.eqv powDvdIdeal elimSym_2.2.2.2.2) g F.X hX]
  have h := GaussianGeometry.matrixIdentity_34 (A := E.w.W) g (E.ℛ.fractionRingAlgebraMap F.c F.q F.X) (E.ℛ.fractionRingAlgebraMap F.c F.q F.X)
  rw [RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow, ← GaussianGeometry.arithmeticActionLeftMulMatrix] at h
  exact (pow_left_inj₀ (RadialMetricAction.valueNonneg _) (RadialMetricAction.valueNonneg _) two_ne_zero).1 h

end ArtinLSeries.LocalResolutionData.DivAddModMLeNTheory.PowLeftInjMotiveTheory

end
