module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition
public import P.SzpiroConjecture.DiscriminantVolumes.ExistsNatOneDivLtMax

@[expose] public section

namespace Corollaries.ConductorCount

open AbcStatement Corollaries.ConductorCountBounds

theorem corollariesConductorCount_12 {C₁ C₂ : ℕ → ℕ} (h₁ : CardCondition_20 C₁)
    (h₂ : PrimeConditionCardCondition C₂) (liftCondition_217 : PrimeConditionCardCondition_2) (hCoeffInProof_23 : PrimeFactorsCardCondition) (onePointData : CorollariesCondition_30)
    (dualInProof_78 : NatAbsPrimeCondition) (typCondition_2 : PrimeConditionIccCondition) (hCoeffInProof_20 : ZMODConditionCorollariesCondition)
    (hRed : PrimeConditionPrimeFactorsCondition) (argumentInProof_9 : CardConditionCondition_31) (skelInProof_10 : CardConditionCondition_20) (hCoeffInProof_22 : CorollariesConductorCountCondition_3)
    (boundsInProof : CardConditionCondition_19) : CardIccCondition C₁ C₂ :=
  boundsInProof typCondition_2 hCoeffInProof_20 onePointData (hCoeffInProof_22 hRed hCoeffInProof_23) C₁ C₂
    (skelInProof_10 hRed C₁ C₂ (argumentInProof_9 dualInProof_78 liftCondition_217 C₁ C₂ h₁ h₂))

theorem hCoeffInProof_7 (h₁ : CardConditionMaxCondition) (h₂ : MaxCondition_11)
    (cardCondition_64 : ∀ C₁ C₂, CardCondition_20 C₁ → PrimeConditionCardCondition C₂ → CardIccCondition C₁ C₂)
    (liftCondition_217 : PrimeConditionCardCondition_2) (argumentInProof_15 : VolumeToRealCondition) (hCoeff : MultipliablePrimesCondition_2) (argumentInProof_3 : CardConditionCondition_27)
    (boundsInProof : CorollariesConductorCountCondition_4) : MaxCondition_23 :=
  fun K C hK hC => boundsInProof hCoeff argumentInProof_15 _ _ (h₂ K C hK hC) (argumentInProof_3 liftCondition_217 _ (h₁ K C hK hC))
    (cardCondition_64 _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem himageImageEq (h : MaxCondition_23)
    (iSupConstZero_3 : ZMODCondition_2 primeHaveI) (hCoeffInProof_21 : BijOnWeierstrassCurveCondition) :
    NcardConditionMaxCondition := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC primeHaveI iSupConstZero_3 n X hX
  have himage := (hCoeffInProof_21 X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (hCoeffInProof_21 X).injOn.ncard_image]
  exact hb

theorem existsNatOneDivLtGcongr (h : NcardConditionMaxCondition) : QualitativeNaturalAbcNcardCondition := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := existsGcongrLeCeil hA
  obtain ⟨C, hC⟩ := existsCorollaries hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨corollariesInProof_52 (maxInProof_21 K C) (allDegreesFormRange (maxInProof_21 K C)) n, fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem corollariesConductorCount_10 (h : QualitativeNaturalAbcNcardCondition) (hPos : MultipliablePrimesCondition)
    (iSupConstZero_3 : ZMODCondition_2 primeHaveI) (hCoeffInProof_25 : NcardConditionCondition_7) :
    QualitativeNaturalAbcCondition_13 :=
  fun hA hC => hCoeffInProof_25 (hPos primeHaveI iSupConstZero_3).2 (h hA hC)

end Corollaries.ConductorCount
