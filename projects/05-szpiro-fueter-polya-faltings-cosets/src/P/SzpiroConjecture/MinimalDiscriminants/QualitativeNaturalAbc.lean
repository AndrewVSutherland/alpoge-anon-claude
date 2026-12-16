module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma naturalInequalityAt {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma oneBound_247 (hInt : NaturalInequalityAtCondition_2) (habc : QualitativeNaturalAbc) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ MaxGcdCondition_2 ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right _ _, hInt ε _ (naturalInequalityAt hK (le_max_left _ _))⟩

theorem oneBound_148 (hInt : NaturalInequalityAtCondition_2) (isIntegralInProof_181 : MaxConditionCondition_2)
    (rpowNonneg_4 : MaxConditionCondition_3) : QualitativeNaturalAbcCondition_17 := by
  intro habc
  refine rpowNonneg_4 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := oneBound_247 hInt habc hε
  exact ⟨K, isIntegralInProof_181 ε K hε hε' hK h⟩

theorem oneBound_236 (hInt : NaturalInequalityAtCondition_2) (isIntegralInProof_181 : CorollariesCondition_15)
    (rpowNonneg_4 : CorollariesCondition_202) : QualitativeNaturalAbcCondition_31 := by
  intro habc
  refine rpowNonneg_4 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := oneBound_247 hInt habc hε
  exact ⟨K, isIntegralInProof_181 ε K hε hε' hK h⟩

theorem oneBound_172 (hInt : NaturalInequalityAtCondition_2) (rpowNonneg_3 : CorollariesCondition_15)
    (rpowNonneg_2 : WeierstrassCurveIsGloballyMinimal_2) (isIntegralInProof_181 : CorollariesCondition_19) (rpowNonneg_4 : CorollariesCondition_201) : QualitativeNaturalAbcCondition := by
  intro habc
  refine rpowNonneg_4 fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := oneBound_247 hInt habc hε
  exact ⟨K, isIntegralInProof_181 ε K hε hε' hK rpowNonneg_2 (rpowNonneg_3 ε K hε hε' hK h)⟩

theorem corollariesInProof_331 (leMaxRight : QualitativeNaturalAbcCondition) (hLogLeZ : CorollariesCondition_162) :
    QualitativeNaturalAbcCondition_21 :=
  fun habc => hLogLeZ (leMaxRight habc)

theorem qualitativeNaturalAbc_15 (leMaxRight : QualitativeNaturalAbcCondition) (onePointData : CorollariesCondition_145) :
    QualitativeNaturalAbc → WeierstrassCurveIsGloballyMinimal_21 :=
  fun habc => onePointData (leMaxRight habc)

end Corollaries
