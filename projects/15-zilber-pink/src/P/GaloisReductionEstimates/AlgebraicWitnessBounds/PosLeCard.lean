module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.SubMemKerIffFiniteQuotientOfFreeOfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem posLeCard (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ))
    (hX : IsUniformLocal (fun o γ => X γ o)) (pos : κ → ν) (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    radius (resInProof_3 w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
  classical
  let r : (∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) →+ (∀ α : κ, expIdentity w.D (AlgebraicNumbersImpl (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : expIdentity w.D (AlgebraicNumbersImpl (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : IsUniformLocal fun o (α : κ) => X (pos α) o := hX.comp (cardEqFintypeCardCardSubtype r hr)
  have hI : MutuallyIndependent fun α => X (pos α) := (iffCardSubmoduleIndep.mp hU).2
  have hC : MutuallyIndependent fun α => submoduleInProof_48 p (X (pos α)) :=
    locLocGt hI (fun _ x => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) x))
  have hKP : ∃ a : AlgebraicClosureZMod p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod p.1.P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hsq : radius (resInProof_3 w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (submoduleInProof_48 p (X (pos α))) := by
    rw [← matrixEqPow]
    exact matrixEqAdd (w.A.res p.1.P) hKP hC hC.1 t t
  have hNeInProof : RingHom.ker p.1.ι ≠ ⊥ := by
    intro h0
    have hm := ringHomMembership p.1.ι
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero (R := 𝓞 L)).2 p.1.P.2.ne_zero hm
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ hNeInProof
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (submoduleInProof_48 p (X (pos α))) ≤ q := by
    intro α
    let Y : MixedSampleSpace → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o => Ideal.Quotient.mk _ (lieLeNorm (w.linearIndependentMemSubmodule 1) (X (pos α) o))
    have hY : Loc Y := (hI.1 α).comp (fun x => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lieLeNorm (w.linearIndependentMemSubmodule 1) x))
    have hfunImpl : IsDeterminedBy (submoduleInProof_48 p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (logIdentityCardBoundLe hY hfunImpl).trans (ZeroFreeHalfPlane.logBound_3 hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ => ?_
  have h0 : 0 ≤ H (submoduleInProof_48 p (X (pos α))) := valueNonneg_20 _
  have ht0Impl : (0 : ℝ) ≤ t α := (t α).2
  have ht1Impl : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  have httImpl : (t α : ℝ) * t α ≤ 1 := by nlinarith
  calc (t α : ℝ) * t α * H (submoduleInProof_48 p (X (pos α))) ≤ 1 * H (submoduleInProof_48 p (X (pos α))) :=
        mul_le_mul_of_nonneg_right httImpl h0
    _ ≤ q := by rw [one_mul]; exact hH α

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.SubMemKerIffFiniteQuotientOfFreeOfTheory
