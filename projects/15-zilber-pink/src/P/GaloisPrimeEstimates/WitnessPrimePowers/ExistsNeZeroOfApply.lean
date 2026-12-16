module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ExistsLogLab
public import P.GaloisPrimeEstimates.WitnessPrimePowers.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessPrimePowers.SubmoduleMatrixGtPart
public import P.GaloisPrimeEstimates.WitnessPrimePowers.CardLeMatrixCondition
public import P.GaloisPrimeEstimates.WitnessPrimePowers.InlInr
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ExistsNeZeroLeRfl2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsNeZeroOfApply_2 (hH : NeZeroMeasurableConditionCondition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ partInProof_3 : ℕ, c₂ ≤ partInProof_3 ∧ ∀ cF : ℕ, partInProof_3 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ sc₂ : UltrafilterTendstoAtTopRepData, QuantitativeCondition_2 w sc sc₂ g c₂ cF →
      Nonempty (NeZeroLeRflOfApplyPhiData w c sc sc₂ g σ iA tA S q J X V Ps) := by
  obtain ⟨cH, hCLeH, interInProof⟩ := existsLogLab hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨subringInProof_20, hcJ⟩ := interInProof cF hcF
  obtain ⟨cS, hcSImpl⟩ := CoeffCondition.existsNeZeroLeRfl_5 (L := L)
  obtain ⟨algebraMapInProof, hAlgebraMapLeT⟩ := CoeffCondition.existsNeZeroLeRfl_7 (L := L) cH c₂ cF
  obtain ⟨isAdicCompleteIdeal_2, hCNotMemAdjoin⟩ := CoeffCondition.cardLeMatrixCondition (L := L) cH c₂
  obtain ⟨mvPolynomialBound, hcCImpl⟩ := CoeffCondition.existsNeZeroLeRfl_9 (L := L)
  refine ⟨max (max subringInProof_20 cS) (max algebraMapInProof (max isAdicCompleteIdeal_2 mvPolynomialBound)), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp sc₂ hinImpl
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, matrixInProof_954⟩ :=
    hcJ c (by omega) w sc sc₂ g hyp.logBound hyp.eta hinImpl
  have hNeInProof := hcSImpl c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp
  haveI hNZ : ∀ γ : QuantitativeCarrier κ Ps sc.n, NeZero (elimFind (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨hNeInProof γ⟩
  obtain ⟨carrierInProof, hMvPolynomialIdentity_24, hTotalDegreeEqBy_2, Z, hExpIdentityIdentity, hu, hinl, hfunImpl, hExpLeMul_4⟩ :=
    CoeffCondition.submoduleExpIdentity_17 w g sc.T sc.n Ps q X V hyp.valuationIdentity_2
  obtain ⟨subringInProof_4, hSubring_11, hLocEqPos, hSubring_9⟩ :=
    hAlgebraMapLeT c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp sc₂ hinImpl sc₁ h1 h2 h3 h4 h5 h6Impl h7 h8Impl matrixInProof_954 hNZ
  have hEvalAddMonoidHomIdentity : IsUniformLocal (fun t γ => hExpIdentityIdentity γ t) := ExportDependsOnTheory.submoduleSubmoduleHA hExpLeMul_4
  have hunif : ∀ γ, IsUniformLocal (hExpIdentityIdentity γ) := (ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep.mp hEvalAddMonoidHomIdentity).1
  obtain ⟨hsplit, hHsplitCoeffCondition, hSumIdentity_13, -⟩ := CoeffCondition.FamImpl.spanIdentity_43 subringInProof_4 hExpIdentityIdentity hEvalAddMonoidHomIdentity
  have hfix := CoeffCondition.FamImpl.submoduleMatrixGtPart subringInProof_4 hExpIdentityIdentity hEvalAddMonoidHomIdentity Z hfunImpl
  choose y hy hy' using fun x => hSubring_9 x (hExpIdentityIdentity (Sum.inr x)) (hunif (Sum.inr x))
  have hAddIdentity_10 : (boxSum Finset.univ fun i => subringInProof_4.part (Sum.inr i) (hExpIdentityIdentity (Sum.inr i))) =
      boxSum Finset.univ fun i => boxSum Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, hHcard_4⟩ := hcCImpl c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp
  have orderTopInProof_2 := hCNotMemAdjoin c (by omega) w sc sc₂ g cF y hyp.logBound hinImpl hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have hSpanIdentity_13 : (boxSum Finset.univ fun α => subringInProof_4.part (Sum.inl α) (hExpIdentityIdentity (Sum.inl α))) = w.spanUniv_8 J X := by
    unfold PairMemDomUpperData.spanUniv_8
    congr 1
    funext α
    rw [hinl α]
    exact hSubring_11 α (X α)
  have hsq : radius (boxSum Finset.univ fun i => subringInProof_4.part (Sum.inr i) (hExpIdentityIdentity (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [hSumIdentity_13]
    calc ∑ i, radius (subringInProof_4.part (Sum.inr i) (hExpIdentityIdentity (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := subringInProof_4.powEqFinrank (Sum.inr i) (hExpIdentityIdentity (Sum.inr i)) (hunif (Sum.inr i))
          rwa [hinImpl.1.2.1, hinImpl.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := hHcard_4
      _ = (sc.T ^ 4) ^ 2 := by ring
  have hcoordEach_2 : 0 ≤ sc.T ^ 4 := by have := sc.tEqLeSelfPowLe; positivity
  refine ⟨{
    carrierInProof := carrierInProof
    Z := Z
    valuationIdentity_2 := hu
    subringMvPolynomial := (boxSum Finset.univ fun i => subringInProof_4.part (Sum.inr i) (hExpIdentityIdentity (Sum.inr i)))
    topInProof_2 := hHsplitCoeffCondition
    fix := hfix
    filterLeB := ?_
    approx := hAddIdentity_10 ▸ orderTopInProof_2
    hExpIdentityIdentity := hExpIdentityIdentity
    hInlIdentity := hinl
    hExpIdentityIdentity_2 := hfunImpl
    hGt_3 := hExpLeMul_4
    Λ := subringInProof_4
    wittVectorIdentity := ?_
    existsValuationSubringAlgebraic_2 := hLocEqPos }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, hcoordEach_2]
  · rw [hsplit, hSpanIdentity_13]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
