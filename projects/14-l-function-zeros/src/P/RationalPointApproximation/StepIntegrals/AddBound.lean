module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.RationalPointApproximation.StepIntegrals.MatrixBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addBound_268 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {x : ∀ P : Nat.Primes, (w.A.res P).M.F} {e δ ν : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ)
    (hδ : δ ≤ 1 / 2) (hx : ∀ P ∈ ω.S, radius (x P) ≤ ν) : radius y ≤ ν + 3 * e + δ := by
  classical
  obtain ⟨g, hg0, hgeImpl, hDepGtIdentity⟩ := h
  have hw0 := ω.nonneg
  have he0 : 0 ≤ e :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (hg0 P)) hgeImpl
  set G := ω.S.filter (fun P => dist (w.polynomialIdentity P y) (x P) ≤ g P + δ ∧ 0 < ω.w P) with hG
  have evalInProof_32 : 1 / 2 ≤ ∑ P ∈ G, ω.w P := by
    unfold TotalDegreeRegularCondition.EvalGtNcardCondition at hDepGtIdentity
    have hsplit := Finset.sum_filter_add_sum_filter_not ω.S
      (fun P => dist (w.polynomialIdentity P y) (x P) ≤ g P + δ) ω.w
    have hG' : ∑ P ∈ ω.S.filter (fun P => dist (w.polynomialIdentity P y) (x P) ≤ g P + δ), ω.w P =
        ∑ P ∈ G, ω.w P := by
      rw [hG, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases h1 : dist (w.polynomialIdentity P y) (x P) ≤ g P + δ
      · by_cases h2 : 0 < ω.w P
        · simp [h1, h2]
        · have h3 : ω.w P = 0 := le_antisymm (not_lt.1 h2) (hw0 P)
          simp [h1, h3]
      · simp [h1]
    have h1 := ω.expLeAdd
    have h4 : ∑ P ∈ ω.S.filter (fun P => ¬ dist (w.polynomialIdentity P y) (x P) ≤ g P + δ), ω.w P ≤ δ := by
      convert hDepGtIdentity using 2
    linarith
  have hDetIdentityDistinct : G.Nonempty := Finset.nonempty_of_sum_ne_zero (f := ω.w) (ne_of_gt (by linarith))
  obtain ⟨P, hPG, hPle⟩ := Finset.exists_le_of_sum_le (f := fun P => ω.w P * g P)
    (g := fun P => ω.w P * (2 * e)) hDetIdentityDistinct (by
      have hsub : ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hw0 P) (hg0 P)
      have hmul : ∑ P ∈ G, ω.w P * (2 * e) = (∑ P ∈ G, ω.w P) * (2 * e) := Finset.sum_mul _ _ _ |>.symm
      show ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ G, ω.w P * (2 * e)
      rw [hmul]
      nlinarith)
  obtain ⟨errInProof_14, hdist, hPosIffNeZeroIdentity⟩ : P ∈ ω.S ∧ dist (w.polynomialIdentity P y) (x P) ≤ g P + δ ∧ 0 < ω.w P := by
    have := Finset.mem_filter.1 hPG
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hgPImpl : g P ≤ 2 * e := le_of_mul_le_mul_left hPle hPosIffNeZeroIdentity
  have hSp : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 errInProof_14)
  have hMinEqMinLeRight : ArithmeticProofFramework.totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
  have hmAImpl : ArithmeticProofFramework.totalRank ((w.A.res P).M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact (w.A.res P).mass
  have hyc : radius y = radius y.shiftByNegFirstMoment := by
    have h1 := L2Filtration.powIdentity_3 hMinEqMinLeRight y
    rw [hy.mean] at h1
    exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 (by rw [h1]; ring)
  have hy1 : radius y = radius (w.polynomialIdentity P y).shiftByNegFirstMoment := by
    rw [hyc, w.polynomialIdentityIffValuation hSp]
    unfold ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.resInProof
    exact (ZeroFreeHalfPlane.Field.PairCondition.resIdentity_41 (w.res (w.pairNode P hSp)) y).symm
  have htriImpl : radius (w.polynomialIdentity P y) ≤ radius (x P) + dist (w.polynomialIdentity P y) (x P) := by
    unfold RadialMetricAction.radius
    linarith [dist_triangle (w.polynomialIdentity P y) (x P) 0]
  calc radius y = radius (w.polynomialIdentity P y).shiftByNegFirstMoment := hy1
    _ ≤ radius (w.polynomialIdentity P y) := L2Filtration.rBound_2 hmAImpl _
    _ ≤ radius (x P) + dist (w.polynomialIdentity P y) (x P) := htriImpl
    _ ≤ ν + (g P + δ) := add_le_add (hx P errInProof_14) hdist
    _ ≤ ν + 3 * e + δ := by linarith

end ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
