module

public import P.EntropyEstimates.ShiftedEntropyInequality.IndicatorToNNReal
public import P.EntropyEstimates.ShiftedEntropyInequality.NatDegreeEqAlgebraMap
public import P.EntropyEstimates.ShiftedEntropyInequality.YIdentity

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter ArtinLSeries.Filter.SubfieldMassSubConeData

theorem zModEqOne_19 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    SubringValuationCondition p 1 X (fun _ => 1) (some 0) ∧ maxNatDegree (1 : (ZMod p)[X]) X = 1 := by
  have hl : maxNatDegree (1 : (ZMod p)[X]) X = 1 := PrimeSubfieldCondition_7.zModEqOne_11
  refine ⟨⟨isCoprime_one_left, hl.ge, fun v _ => ?_, ?_⟩, hl⟩
  · obtain ⟨h1, h2⟩ := PrimeSubfieldCondition_7.subfieldVAdd (1 : (ZMod p)[X]) X _ (PrimeSubfieldCondition_7.onePointEqX _)
    refine ⟨h1, ?_⟩
    rw [h2, hl, PrimeSubfieldCondition_7.vAddEqOne]
  · rw [PrimeSubfieldCondition_7.subfieldOnePoint_2, PrimeSubfieldCondition_7.onePointEqX]

theorem sumBound_116 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (e : Fin 3 → ℕ) (d : ℕ) (hsum : ∑ v, e v = 2 * d + 1)
    (pairInProof_27 : ∀ v v', v ≠ v' → d < e v + e v') :
    ∃ (f g : (ZMod p)[X]) (e' : Fin 3 → ℕ) (t : SpecAlgebraicClosureCarrier), SubringValuationCondition p f g e' t ∧ (∀ v, e' v ≤ e v) ∧
      ∑ v, e v + 2 * maxNatDegree f g + 1 ≤ 2 * ∑ v, e' v := by
  classical
  have hSumBoundLePow : ∑ x ∈ onePointZMod_16 p, e (idealInclusion_2 p x) = 2 * d + 1 := by
    rw [PrimeSubfieldCondition_7.sumIdentity_105 (p := p) (fun v => e v)]; exact hsum
  have hIdealInclusionEqBy_5 : ∀ x ∈ onePointZMod_16 p, ∀ y ∈ onePointZMod_16 p, x ≠ y → d < e (idealInclusion_2 p x) + e (idealInclusion_2 p y) := by
    intro x hx y hy hxy
    refine pairInProof_27 _ _ fun h => hxy ?_
    rw [← PrimeSubfieldCondition_7.idealInclusionEqX hx, ← PrimeSubfieldCondition_7.idealInclusionEqX hy, h]
  obtain ⟨f, g, hcop, hMinpolyIdentity_2, hIsCoprimeOneLeft, c, hc, hN⟩ :=
    ArtinLSeries.SubalgebraAbsoluteValueCondition.natDegreeEqAlgebraMap (onePointZMod_16 p) (PrimeSubfieldCondition_7.cardIdentity_71 (p := p)) (fun x => e (idealInclusion_2 p x)) d hSumBoundLePow hIdealInclusionEqBy_5
  obtain ⟨e', heImpl⟩ : ∃ e' : Fin 3 → ℕ, ∀ v, e' v = e v - c (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := PrimeSubfieldCondition_7.yIdentity_4 (p := p) (onePoint_4 f g (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)))
  refine ⟨f, g, e', t, ⟨hcop, hMinpolyIdentity_2, fun v hvImpl => ?_, ?_⟩, fun v => by rw [heImpl]; exact Nat.sub_le _ _, ?_⟩
  · rw [heImpl] at hvImpl ⊢
    have hlt : c (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)) < e (idealInclusion_2 p (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v))) := by
      rw [PrimeSubfieldCondition_7.idealInclusionEqV (p := p)]; omega
    obtain ⟨hvalImpl, hordImpl⟩ := (hN _ (PrimeSubfieldCondition_7.idealInclusionMembership v)).2 hlt
    obtain ⟨h1, h2⟩ := PrimeSubfieldCondition_7.subfieldVAdd f g _ hvalImpl
    refine ⟨h1, ?_⟩
    rw [h2]
    rw [PrimeSubfieldCondition_7.idealInclusionEqV (p := p)] at hordImpl
    exact hordImpl
  · rw [ht, PrimeSubfieldCondition_7.subfieldOnePoint_2]
  · have cardInProof_126 : ∑ x ∈ onePointZMod_16 p, c x = ∑ v, c (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)) := by
      rw [← PrimeSubfieldCondition_7.sumIdentity_105 (p := p) (fun v => c (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)))]
      exact Finset.sum_congr rfl fun x hx => by rw [PrimeSubfieldCondition_7.idealInclusionEqX hx]
    have key : ∑ v, e v ≤ ∑ v, e' v + ∑ v, c (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by rw [heImpl]; omega
    rw [cardInProof_126] at hc
    omega

end ArtinLSeries.Filter.ToNNRealCoeCastSuccTheory
