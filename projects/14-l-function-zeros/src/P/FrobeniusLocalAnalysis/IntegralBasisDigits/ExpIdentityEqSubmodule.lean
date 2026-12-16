module
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity2
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.NEqAdmTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityEqSubmodule (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
    (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (h : IsUniformLocal fun ω => (Ê ω, H ω)) :
    IsUniformLocal (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) E.top (E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H ω)) ∧
      ∀ ω, E.w.submoduleInProof_5 1 (fun ω => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) E.top
          (E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H ω)) ω =
        E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H ω := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hm : E.P ^ r * E.localResolutionData r = E.top := by
    simp only [LocalResolutionData.localResolutionData, LocalResolutionData.top, ← pow_add, Nat.add_sub_cancel' hr]
  have hrep : ∀ ω j, (E.w.linearIndependentMemSubmodule 1).repr (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (H ω)) j =
      (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ℤ) := by
    intro ω j
    rw [map_add, Finsupp.add_apply, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, reprIdentity, reprIdentity]
    push_cast
    simp [nsmul_eq_mul]
  have hkeyImpl : ∀ ω, expIdentity_2 (E.w.linearIndependentMemSubmodule 1) E.top (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (H ω)) =
      RingEquivCongrModEqOfLtTheory.expIdentity_43 (E.P ^ r) (E.localResolutionData r) E.top hm (Ê ω, H ω) := by
    intro ω
    funext j
    rw [RingEquivCongrModEqOfLtTheory.expIdentityEqZMod]
    simp only [expIdentity_2, hrep ω j, Int.cast_natCast]
  refine ⟨?_, fun ω => ?_⟩
  · have hU := ExportDependsOnTheory.submoduleIndep h (RingEquivCongrModEqOfLtTheory.expIdentity_43 (E.P ^ r) (E.localResolutionData r) E.top hm)
    convert hU using 1
    funext ω
    exact hkeyImpl ω
  · show lieLeNorm (E.w.linearIndependentMemSubmodule 1) (expIdentity_2 (E.w.linearIndependentMemSubmodule 1) E.top (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Ê ω) +
        ((E.P ^ r : ℕ) : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (H ω))) =
      lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (H ω)
    apply (E.w.linearIndependentMemSubmodule 1).repr.injective
    ext j
    rw [reprIdentity]
    simp only [expIdentity_2]
    rw [hrep ω j, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := ZMod.val_lt (Ê ω j)
    have h2 := ZMod.val_lt (H ω j)
    rw [← hm]
    calc (Ê ω j).val + E.P ^ r * (H ω j).val < E.P ^ r + E.P ^ r * (H ω j).val := Nat.add_lt_add_right h1 _
      _ = E.P ^ r * ((H ω j).val + 1) := by ring
      _ ≤ E.P ^ r * E.localResolutionData r := Nat.mul_le_mul_left _ h2

end ArtinLSeries.NEqAdmTheory

end
