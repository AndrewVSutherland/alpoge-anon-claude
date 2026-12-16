module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private theorem distBound_209 (P : Nat.Primes) (x y : w.W.M.F) : dist (w.polynomialIdentity P x) (w.polynomialIdentity P y) ≤ dist x y := by
  unfold polynomialIdentity
  split_ifs with hP
  · exact w.distBound_3 _ x y
  · simp only [dist_self]
    exact dist_nonneg

theorem NameSpanChartKindData.mono {ω : TotalDegreeRegularCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : MixedSampleSpace → expIdentity w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.NameSpanChartKindData ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.NameSpanChartKindData ω n a β X x e' τ' ε' := by
  unfold NameSpanChartKindData TotalDegreeRegularCondition.EvalGtNcardCondition at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem NameSpanChartKindData.evalBoundInProof_4 {ω : TotalDegreeRegularCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : MixedSampleSpace → expIdentity w.D q}
    {x x' : w.W.M.F} {e τ ε r : ℝ} (h : w.NameSpanChartKindData ω n a β X x e τ ε) (hx : dist x x' ≤ r) :
    w.NameSpanChartKindData ω n a β X x' (e + r) τ ε := by
  unfold NameSpanChartKindData TotalDegreeRegularCondition.EvalGtNcardCondition at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.polynomialIdentity P x') (w.derivationInProof.coneImpl P n a E)
        ≤ dist (w.polynomialIdentity P x') (w.polynomialIdentity P x) + dist (w.polynomialIdentity P x) (w.derivationInProof.coneImpl P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (distBound_209 w P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem NeZeroSubmoduleZModDigitsData.mono {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.NeZeroSubmoduleZModDigitsData ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.topInProof_2, ζ.fix, fun X hX => ?_, fun X hX => NameSpanChartKindData.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem NeZeroSubmoduleZModDigitsData.eNNRealLeBall {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) : (ζ.Y X).firstMoment = 0 := by
  exact (ζ.topInProof_2 X hX).eNNRealLeBall

theorem NeZeroSubmoduleZModDigitsData.eqvRefl {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε) : IsCenteredEquivariant ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.topInProof_2 E hE⟩

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
