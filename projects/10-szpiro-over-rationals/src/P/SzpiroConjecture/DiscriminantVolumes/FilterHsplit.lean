module

public import P.SzpiroConjecture.DiscriminantVolumes.ExistsNatOneDivLtMax
public import P.SzpiroConjecture.DiscriminantVolumes.ZeroLeOneHrad
public import P.SzpiroConjecture.DiscriminantVolumes.NatAbsNatAbsMul
public import P.SzpiroConjecture.DiscriminantVolumes.FilterHsplit2
public import P.SzpiroConjecture.DiscriminantVolumes.CardCondition
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableComputableGt
public import P.SzpiroConjecture.DiscriminantVolumes.LowFilter
public import P.SzpiroConjecture.DiscriminantVolumes.VolumeNeTopOfLeNeTop
public import P.SzpiroConjecture.DiscriminantVolumes.TransLeRpowPosOfPos
public import P.SzpiroConjecture.DiscriminantVolumes.PrimeCondition
public import P.SzpiroConjecture.DiscriminantVolumes.ZeroLtOneTransLe
public import P.SzpiroConjecture.DiscriminantVolumes.FiniteIccProd
public import P.SzpiroConjecture.DiscriminantVolumes.HtriplePrimeFactors
public import P.SzpiroConjecture.DiscriminantVolumes.Corollaries
public import P.SzpiroConjecture.DiscriminantVolumes.NatAbsLeMaxLeft
public import P.SzpiroConjecture.DiscriminantVolumes.LeOrGtHcard
public import P.SzpiroConjecture.DiscriminantVolumes.HrowsIcc
public import P.SzpiroConjecture.DiscriminantVolumes.MoebiusEqOneDivOfMulEqOneRight
public import P.SzpiroConjecture.DiscriminantVolumes.PrimeFactorsCard
public import P.SzpiroConjecture.DiscriminantVolumes.NatAbsMaxBound
public import P.SzpiroConjecture.DiscriminantVolumes.HTripleHtriple
public import P.SzpiroConjecture.DiscriminantVolumes.ToFinsetFilter
public import P.SzpiroConjecture.DiscriminantVolumes.HtailENNReal
public import P.SzpiroConjecture.DiscriminantVolumes.UnfoldMeasureRealDef
public import P.SzpiroConjecture.DiscriminantVolumes.HmonoHanti
public import P.SzpiroConjecture.DiscriminantVolumes.WeierstrassCurve
public import P.SzpiroConjecture.DiscriminantVolumes.MaxOneLeMulOfOneLeOfOneLe
public import P.SzpiroConjecture.DiscriminantVolumes.MaxUnfold

public section

namespace Corollaries.ConductorCountBounds

open AbcStatement

theorem maxUnfold_2 : CardConditionMaxCondition :=
  corollariesInProof_238 natAbsNatAbsMul hTripleHtriple
    natAbsMaxBound zeroLeOneHrad htriplePrimeFactors primeFactorsCard
    maxUnfold_3 maxOneLeMulOfOneLeOfOneLe

theorem lowFilter_2 : MaxCondition_11 :=
  maxCondition_14 maxUnfold_2 primeFactorsCard filterHsplit
    cardCondition_41 lowFilter

theorem lowFilter_4 : MaxCondition_35 :=
  maxCondition_7 maxUnfold_2 lowFilter_2
    natAbsLeMaxLeft leOrGtHcard

theorem hmonoHantiHrowsIcc : MaxCondition_34 :=
  maxCondition_15 maxUnfold_2 volumeNeTopOfLeNeTop
    transLeRpowPosOfPos unfoldMeasureRealDef hmonoHanti finiteIccProd
    hrowsIcc toFinsetFilter moebiusEqOneDivOfMulEqOneRight
    htailENNReal zeroLtOneTransLe_3 primeCondition_15

theorem maxUnfold_4 : QualitativeNaturalAbcCardCondition :=
  existsNatOneDivLtMax_4 maxUnfold_2

theorem lowFilter_3 : QualitativeNaturalAbcCondition_24 :=
  existsNatOneDivLtMax_2 lowFilter_2

theorem lowFilter_5 : QualitativeNaturalAbcCondition_33 := existsNatOneDivLtMax_3 lowFilter_4

theorem corollariesInProof_464 : QualitativeNaturalAbcCondition_18 := existsNatOneDivLtMax hmonoHantiHrowsIcc

theorem corollariesInProof_213 : ComputableMaxCondition := computableComputableGt_3

theorem computableInProof_118 (hA : ComputableNaturalAbc)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ CoprimeNaturalRadicalCondition C) :
    (∃ D, Computable D ∧ CardCondition_20 D) ∧ (∃ D, Computable D ∧ PrimeConditionCardCondition D) ∧
      (∃ D, Computable D ∧ PrimeConditionMaxNumCondition D) ∧ (∃ D, Computable D ∧ PrimeConditionCardCondition_3 D) := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  obtain ⟨h₁, h₂, h₃, h₄⟩ := corollariesInProof_213 K C hK hC
  exact ⟨⟨_, h₁, maxUnfold_2 K C hK' hC'⟩,
    ⟨_, h₂, lowFilter_2 K C hK' hC'⟩, ⟨_, h₃, lowFilter_4 K C hK' hC'⟩,
    ⟨_, h₄, hmonoHantiHrowsIcc K C hK' hC'⟩⟩

theorem qualitativeNaturalAbc_17 (h : CardCondition_59) : QualitativeNaturalAbc := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, naturalInequalityAtMax hε hC⟩

theorem maxGt_8 (C : ℕ → ℕ) (h : CardCondition_20 C) :
    NumberFieldFinrankCondition_22 fun n => max (C n) 2 := fun n => by
  simpa using naturalInequalityAtMax (by positivity) (h n)

theorem qualitativeNaturalAbc_18 (h : PrimeConditionMaxNumCondition_2) : QualitativeNaturalAbc := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, naturalInequalityAt_3 hC⟩

theorem qualitativeNaturalAbcIff_3 (hC : MvPolynomialCardCondition_19) : CardCondition_59 ↔ QualitativeNaturalAbc :=
  ⟨qualitativeNaturalAbc_17, fun hA => maxUnfold_4 hA hC⟩

theorem qualitativeNaturalAbcIff_2 (hC : MvPolynomialCardCondition_19) : PrimeConditionMaxNumCondition_2 ↔ QualitativeNaturalAbc :=
  ⟨qualitativeNaturalAbc_18, fun hA => lowFilter_5 hA hC⟩

theorem valuePos_268 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < volumeToReal σ ∧ volumeToReal σ ≤ 1 :=
  ⟨(volumeNeTopOfLeNeTop σ hσ).2.1, (volumeNeTopOfLeNeTop σ hσ).2.2.1⟩

theorem hrowsIccHmonoHanti : PrimeConditionNcardCondition_3 :=
  htailENNReal volumeNeTopOfLeNeTop transLeRpowPosOfPos
    (hrowsIcc unfoldMeasureRealDef hmonoHanti finiteIccProd)
    finiteIccProd toFinsetFilter moebiusEqOneDivOfMulEqOneRight

theorem filterHsplit_2 : PrimeConditionCardCondition_2 := filterHsplit primeFactorsCard

end Corollaries.ConductorCountBounds
