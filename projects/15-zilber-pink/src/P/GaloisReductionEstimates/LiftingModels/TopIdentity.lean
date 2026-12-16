module
public import P.GaloisReductionEstimates.LiftingModels.ZModElim
public import P.GaloisReductionEstimates.LiftingModels.TopGt
public import P.GaloisReductionEstimates.LiftingModels.DistLeCard
public import P.GaloisReductionEstimates.LiftingModels.MatrixNonneg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topIdentity_28 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {k : mixedRenamingGroup} {TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData}
    (hk : ∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) (hAddIdentity_12 : ∀ α, moveVar k (W α) = W α)
    (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (hBMemW : BallEvalCondition.Is (fun o α => W α o))
    (hGt_11 : BallEvalCondition.LocSetoidCondition (fun o γ => X γ o))
    (hRangeGt : TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    k • BallEvalCondition.top (w.A.res p.1.P) = BallEvalCondition.top (w.A.res p.1.P) ∧
    ∃ artinLSeriesCutOutInWeight_3 C : (w.A.res p.1.P).M.F, ExpIdentitySpanCondition w p W C ∧ artinLSeriesCutOutInWeight_3 ⊞₂ C = BallEvalCondition.top (w.A.res p.1.P) ∧
      radius (BallEvalCondition.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        conePairing (BallEvalCondition.top (w.A.res p.1.P)) C ∧
      L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) artinLSeriesCutOutInWeight_3 ∧ L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (BallEvalCondition.top (w.A.res p.1.P)) ∧
      dist (k • resInProof_3 w p X pos t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P)) (artinLSeriesCutOutInWeight_3 ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * binEntropyBound (sc.τ / 4) sc.T) ∧
      0 ≤ conePairing (BallEvalCondition.top (w.A.res p.1.P)) (resInProof_3 w p X pos t) := by
  have hWr : BallEvalCondition.top (w.A.res p.1.P) = entropyFiltration (w.A.res p.1.P) (fun o α => W α o) := by
    unfold FamElimInrDepNilData.top entropyFiltration
    rw [show Setoid.ker (fun o α => W α o) = BallEvalCondition.existsArithmeticAbelianHeights from hBMemW]
  obtain ⟨C, hC, prodMulDistribHprod, sqrtLog_7⟩ := ResIsGaloisTheory.resEqTop_2 hG hk hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt t ht
  obtain ⟨h₁, h₂⟩ := ResIsGaloisTheory.topGt hG hk hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt t ht
  refine ⟨?_, _, C, hC, prodMulDistribHprod, sqrtLog_7, h₁, h₂, ResIsGaloisTheory.distLeCard_20 hG hk hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt t ht,
    ResIsGaloisTheory.matrixNonneg_13 hG hk hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt t ht⟩
  rw [hWr, locIdentity k hBMemW.detLog]
  congr 1
  funext o α
  exact congrFun (hAddIdentity_12 α) o

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
