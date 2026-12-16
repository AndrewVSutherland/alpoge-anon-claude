module
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixIdentity_319 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.CardLogCondition (AlgebraicNumbersImpl (pos α))) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω)
    (indepInProof_38 : IsUniformLocal (fun o => ((fun γ => X γ o), (fun α => W α o)))) :
    conePairing (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow hpos) fun α => X (pos α)))
             (w.resInProof p (Λ.mvPolynomialEqAeval (submoduleExpIdentity w X pos W))) =
      conePairing (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow hpos) (submoduleExpIdentity_15 w X pos W)))
        (w.resInProof p (Λ.mvPolynomialEqAeval X)) := by
  classical
  obtain ⟨algebraicClosureInProof_18, hWt, overIndep_2⟩ := indepIff.mp indepInProof_38
  have hXLeExp : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.mp algebraicClosureInProof_18).1
  let expIdentityAlgebraicNumbers_2 : (κ → expIdentity w.D ω) → ∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ) := fun u γ =>
    if h : ∃ α, pos α = γ then expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl γ) (lieLeNorm (w.linearIndependentMemSubmodule 1) (u h.choose)) else 0
  obtain ⟨g, hg, hgW⟩ := locIdentity_5 algebraicClosureInProof_18 overIndep_2 fun u => Equiv.addRight (expIdentityAlgebraicNumbers_2 u)
  have hGDivisibility : ∀ γ, moveVar g (X γ) = submoduleExpIdentity w X pos W γ := by
    intro γ
    funext o
    have h1 : moveVar g (X γ) o = X γ o + expIdentityAlgebraicNumbers_2 (fun α => W α o) γ := congrFun (congrFun hg o) γ
    rw [h1]
    unfold submoduleExpIdentity
    simp only [expIdentityAlgebraicNumbers_2]
    split_ifs with h
    · rfl
    · exact add_zero _
  have hTotalDegreeLeG : ∀ α, moveVar g (W α) = W α := fun α => by
    funext o
    exact congrFun (congrFun hgW o) α
  have hLocEqPos : ∀ α, moveVar g (submoduleExpIdentity_15 w X pos W α) = X (pos α) := by
    intro α
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    have hch : hex.choose = α := hinj hex.choose_spec
    have h1 : X (pos α) (g.1.symm o) = expIdentity_3 (w.linearIndependentMemSubmodule 1) (X (pos α) o) (lieLeNorm (w.linearIndependentMemSubmodule 1) (W α o)) := by
      have h := congrFun (hGDivisibility (pos α)) o
      rw [show submoduleExpIdentity w X pos W (pos α) = w.submoduleSubfieldZMod 1 (X (pos α)) (w.submoduleInProof_5 1 (W α)) by
        unfold submoduleExpIdentity; rw [dif_pos hex, hch]] at h
      exact h
    have h2 : W α (g.1.symm o) = W α o := congrFun (hTotalDegreeLeG α) o
    show expIdentity_3 (w.linearIndependentMemSubmodule 1) (X (pos α) (g.1.symm o)) (-lieLeNorm (w.linearIndependentMemSubmodule 1) (W α (g.1.symm o))) = X (pos α) o
    rw [h1, h2]
    simp only [expIdentity_3]
    rw [add_assoc, ← expIdentityIdentity, add_neg_cancel, expIdentityEqZero, add_zero]
  have hUf : ∀ α, IsUniformLocal (submoduleExpIdentity_15 w X pos W α) := by
    intro α
    have h : moveVar g⁻¹ (X (pos α)) = submoduleExpIdentity_15 w X pos W α := by
      rw [← hLocEqPos α]
      funext o
      simp [moveVar, Equiv.Perm.inv_def]
    rw [← h]
    exact (hXLeExp (pos α)).locInProof g⁻¹
  have hu : g • K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow hpos) (submoduleExpIdentity_15 w X pos W) =
      K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow hpos) fun α => X (pos α) := by
    simp only [PairMemDomUpperData.NeZeroCardLogPartData.rationalPointEqOne, spanIdentity_2]
    congr 1
    funext α
    rw [PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eqv _ g _ (hUf α), hLocEqPos α]
  have hvImpl : g • Λ.mvPolynomialEqAeval X = Λ.mvPolynomialEqAeval (submoduleExpIdentity w X pos W) := by
    simp only [PairMemDomUpperData.FamImpl.mvPolynomialEqAeval, spanIdentity_2]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (hXLeExp γ), hGDivisibility γ]
  rw [← hu, ← hvImpl, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, SubmoduleMaskElimMaskData.resIdentity_5, SubmoduleMaskElimMaskData.resIdentity_5, GaussianGeometry.matrixIdentity_34]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
