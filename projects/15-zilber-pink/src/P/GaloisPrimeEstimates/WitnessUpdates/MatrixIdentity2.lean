module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisReductionEstimates.LiftingModels.RangeLeCard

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

theorem matrixIdentity_340 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : IsUniformLocal (fun o γ => X γ o)) (finiteTypeEqSpec : κ → ν)
    (hinj : Function.Injective finiteTypeEqSpec) (hzeroImpl : ∀ α, Λ.part (finiteTypeEqSpec α) = 0) (hft : ∀ α, K.CardLogCondition (AlgebraicNumbersImpl (finiteTypeEqSpec α)))
    (X₀ : ∀ α, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α))) (hValuationIdentity_3 : IsUniformLocal (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (K.inlInrLeSelfPow hft) fun α => X (finiteTypeEqSpec α))) =
      conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (K.inlInrLeSelfPow hft) X₀)) := by
  classical
  have hCardEqMulLeMulRight_2 : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 hX).1
  let S := {γ : ν // γ ∉ Set.range finiteTypeEqSpec}
  let f : (∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) → (∀ γ : S, expIdentity w.D (AlgebraicNumbersImpl γ.1)) × (∀ α, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α))) :=
    fun x => (fun γ => x γ.1, fun α => x (finiteTypeEqSpec α))
  have hcast : ∀ (b : ∀ α, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α))) (α α' : κ) (e : finiteTypeEqSpec α' = finiteTypeEqSpec α),
      cast (congrArg (fun γ => expIdentity w.D (AlgebraicNumbersImpl γ)) e) (b α') = b α := by
    intro b α α' e
    obtain rfl := hinj e
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext γ
      by_cases h : γ ∈ Set.range finiteTypeEqSpec
      · obtain ⟨α, rfl⟩ := h
        exact congrFun (congrArg Prod.snd hxy) α
      · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
    · rintro ⟨a', b⟩
      refine ⟨fun γ => if h : γ ∈ Set.range finiteTypeEqSpec then
          cast (congrArg (fun γ => expIdentity w.D (AlgebraicNumbersImpl γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : finiteTypeEqSpec α ∈ Set.range finiteTypeEqSpec := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let iooCarrier := Equiv.ofBijective f hf
  have hAB : IsUniformLocal (pairVariables (fun o (γ : S) => X γ.1 o) (fun o α => X (finiteTypeEqSpec α) o)) :=
    ExportDependsOnTheory.submoduleIndep hX iooCarrier
  let e2 := (iooCarrier.prodCongr (Equiv.refl (∀ α, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have hProdAssoc : IsUniformLocal (pairVariables (pairVariables (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (finiteTypeEqSpec α) o)) :=
    ExportDependsOnTheory.submoduleIndep hValuationIdentity_3 e2
  obtain ⟨k, hkA, hKLePow⟩ := IsUniformLocal.residualByPowEqDecayLog hAB (IsUniformLocal.computableGt hProdAssoc)
  have hoff : ∀ γ, γ ∉ Set.range finiteTypeEqSpec → moveVar k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun hkA o) ⟨γ, h⟩
  have hftImpl : ∀ α, moveVar k (X (finiteTypeEqSpec α)) = X₀ α := fun α => funext fun o => congrFun (congrFun hKLePow o) α
  have hptImpl : k • Λ.mvPolynomialEqAeval X = Λ.mvPolynomialEqAeval X := by
    rw [NcardUnivNcardImageLeTheory.existsSmulInvSmulCastNeZero Λ X (fun γ => moveVar k (X γ)) hCardEqMulLeMulRight_2 k (fun γ => rfl)]
    unfold PairMemDomUpperData.FamImpl.mvPolynomialEqAeval
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range finiteTypeEqSpec
    · obtain ⟨α, rfl⟩ := h
      simp [hzeroImpl α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have hAlgebraicNumbersIdentity_6 : k • K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (K.inlInrLeSelfPow hft) (fun α => X (finiteTypeEqSpec α)) =
      K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) (K.inlInrLeSelfPow hft) X₀ := by
    unfold PairMemDomUpperData.NeZeroCardLogPartData.rationalPointEqOne
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [(K.U.idealUpdateMembership α _ _ _).eqv k _ (hCardEqMulLeMulRight_2 (finiteTypeEqSpec α)), hftImpl α]
  have hred : ∀ y : w.W.M.F, w.resInProof p (k • y) = k • w.resInProof p y := fun y => SubmoduleMaskElimMaskData.resIdentity_5 _ _ k y
  rw [← matrixIdentity_11 k (w.resInProof p (Λ.mvPolynomialEqAeval X)), ← hred, ← hred, hptImpl, hAlgebraicNumbersIdentity_6]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
