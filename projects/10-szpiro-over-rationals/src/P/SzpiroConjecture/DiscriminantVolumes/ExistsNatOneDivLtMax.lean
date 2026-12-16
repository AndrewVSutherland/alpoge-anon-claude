module
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition
public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

open AbcStatement

theorem existsGcongrLeCeil (h : QualitativeNaturalAbc) : ∃ K : ℕ → ℕ, NumberFieldFinrankCondition_22 K := by
  choose K hK using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈K n⌉₊, fun n a b c ha hb hab habc => ?_⟩
  refine (hK n a b c ha hb hab habc).trans ?_
  gcongr
  exact Nat.le_ceil _

theorem existsCorollaries (h : MvPolynomialCardCondition_19) : ∃ C : ℕ → ℕ, CoprimeNaturalRadicalCondition C := by
  choose C hC using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈C n⌉₊, fun n X Y hX hY S hS => (hC n X Y hX hY S hS).trans ?_⟩
  have : 0 ≤ Y * X ^ (1 / ((n : ℝ) + 1)) := by positivity
  calc C n * Y * X ^ (1 / ((n : ℝ) + 1)) = C n * (Y * X ^ (1 / ((n : ℝ) + 1))) := by ring
    _ ≤ ⌈C n⌉₊ * (Y * X ^ (1 / ((n : ℝ) + 1))) := by gcongr; exact Nat.le_ceil _
    _ = _ := by ring

theorem corollariesInProof_238 (h₁ : NatAbsCoprimeCondition) (h₂ : CorollariesCondition_133)
    (h₃ : CorollariesCondition_193) (h₄ : CorollariesCondition_189) (h₅ : CorollariesCondition_155) (h₆ : PrimeFactorsCardCondition)
    (h₇ : CorollariesCondition_208) (h₈ : MaxCondition_31) : CardConditionMaxCondition :=
  fun K C hK hC => h₈ (h₃ h₁ (h₂ h₁)) K C (h₄ K hK)
    (h₇ (h₃ h₁ (h₂ h₁)) (h₅ h₁) h₆ K C hK (h₄ K hK) hC)

theorem maxCondition_14 (h : CardConditionMaxCondition) (h₆ : PrimeFactorsCardCondition)
    (h₉ : CorollariesCondition_175) (h₁₀ : CardCondition_26) (h₁₁ : CardConditionCondition_25) : MaxCondition_11 :=
  fun K C hK hC => h₁₁ _ (h K C hK hC) (h₉ h₆) h₁₀

theorem maxCondition_7 (h : CardConditionMaxCondition) (h' : MaxCondition_11)
    (h₁₂ : MaxNumCondition) (h₁₃ : CardConditionCorollariesCondition) : MaxCondition_35 :=
  fun K C hK hC => h₁₃ _ _ (h K C hK hC) (h' K C hK hC) h₁₂

theorem maxCondition_15 (h : CardConditionMaxCondition) (h₁ : VolumeToRealCondition)
    (h₂ : VolumeENNRealCondition) (h₃ : NcardCondition_3) (h₄ : IccVolumeCondition) (h₅ : CorollariesCondition_30)
    (h₆ : NcardConditionCondition_5) (h₇ : PrimeConditionNcardCondition_2) (h₈ : IccArithmeticFunctionCondition_3)
    (h₉ : CorollariesCondition_157) (h₁₀ : CardConditionCondition_30) (h₁₁ : CorollariesCondition_124) :
    MaxCondition_34 :=
  fun K C hK hC => h₁₁ _ (h₉ h₁ h₂ (h₆ h₃ h₄ h₅) h₅ h₇ h₈) h₁ h₅ (h₁₀ _ (h K C hK hC))

theorem existsNatOneDivLtMax_4 (h : CardConditionMaxCondition) : QualitativeNaturalAbcCardCondition := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := existsGcongrLeCeil hA
  obtain ⟨C, hC⟩ := existsCorollaries hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨maxInProof_21 K C n, fun X Z hX hZImpl S hS => (h K C hK hC n X Z hX hZImpl S hS).trans ?_⟩
  gcongr

theorem existsNatOneDivLtMax_2 (h : MaxCondition_11) : QualitativeNaturalAbcCondition_24 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := existsGcongrLeCeil hA
  obtain ⟨C, hC⟩ := existsCorollaries hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨allDegreesFormRange (maxInProof_21 K C) n, fun X hX S hS => (h K C hK hC n X hX S hS).trans ?_⟩
  gcongr

theorem existsNatOneDivLtMax_3 (h : MaxCondition_35) : QualitativeNaturalAbcCondition_33 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := existsGcongrLeCeil hA
  obtain ⟨C, hC⟩ := existsCorollaries hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨corollariesInProof_78 (maxInProof_21 K C) (allDegreesFormRange (maxInProof_21 K C)) n,
    fun X Z hX hZImpl S hS => (h K C hK hC n X Z hX hZImpl S hS).trans ?_⟩
  gcongr

theorem existsNatOneDivLtMax (h : MaxCondition_34) : QualitativeNaturalAbcCondition_18 := by
  intro hA hC σ hσ ε hε
  obtain ⟨K, hK⟩ := existsGcongrLeCeil hA
  obtain ⟨C, hC⟩ := existsCorollaries hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨corollariesInProof_56 (maxInProof_21 K C) n, fun X hX => ?_⟩
  obtain ⟨S, hS, hb⟩ := h K C hK hC σ hσ n X hX
  refine ⟨S, hS, hb.trans ?_⟩
  gcongr

end Corollaries.ConductorCountBounds
