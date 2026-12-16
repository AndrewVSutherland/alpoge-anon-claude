module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.PosEqRes
public import P.GaloisReductionEstimates.LiftingModels.PosBound
public import P.GaloisReductionEstimates.LiftingModels.DistLeSum
public import P.GaloisReductionEstimates.LiftingModels.ResIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distLeCard_20 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {k : mixedRenamingGroup} {TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData}
    (hk : ∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) (hAddIdentity_12 : ∀ α, moveVar k (W α) = W α)
    (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (hBMemW : BallEvalCondition.Is (fun o α => W α o))
    (hGt_11 : BallEvalCondition.LocSetoidCondition (fun o γ => X γ o))
    (hRangeGt : TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • resInProof_3 w p X pos t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P)) 
      (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (W α)) t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * binEntropyBound (sc.τ / 4) sc.T) := by
  rw [ResIsGaloisTheory_2.posEqRes hG hk t]
  have prodMulDistribHprod := ResIsGaloisTheory_2.resIdentity_28 hG hBX t ht
  have hf : 0 ≤ 2 * binEntropyBound (sc.τ / 4) sc.T := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  calc _ = dist (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (submoduleExpIdentity w X pos W (pos α))) t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P))
          (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P)) := by rw [prodMulDistribHprod]
    _ ≤ dist (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (submoduleExpIdentity w X pos W (pos α))) t)
          (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) t) + dist (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.top (w.A.res p.1.P)) := distBound _ _ _ _
    _ ≤ ∑ α, (t α : ℝ) * (2 * binEntropyBound (sc.τ / 4) sc.T) := by
        rw [dist_self, add_zero]
        exact ResIsGaloisTheory_2.distLeSum_4 hG t
    _ ≤ ∑ _α : κ, (1 : ℝ) * (2 * binEntropyBound (sc.τ / 4) sc.T) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ht α) hf
    _ = Fintype.card κ * (2 * binEntropyBound (sc.τ / 4) sc.T) := by simp

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory
