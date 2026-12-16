module
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

theorem NameSpanChartKindData.mono {ω : TotalDegreeRegularCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : MixedSampleSpace → ZMod q} {x : w.A.M.F}
    {e e' τ τ' ε ε' : ℝ} (h : w.NameSpanChartKindData ω n a X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ) (hε : ε ≤ ε') :
    w.NameSpanChartKindData ω n a X x e' τ' ε' := by
  unfold NameSpanChartKindData TotalDegreeRegularCondition.EvalGtNcardCondition at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem NameSpanChartKindData.evalBoundInProof_4 {ω : TotalDegreeRegularCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : MixedSampleSpace → ZMod q} {x x' : w.A.M.F}
    {e τ ε r : ℝ} (h : w.NameSpanChartKindData ω n a X x e τ ε) (hx : dist x x' ≤ r) : w.NameSpanChartKindData ω n a X x' (e + r) τ ε := by
  unfold NameSpanChartKindData TotalDegreeRegularCondition.EvalGtNcardCondition at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.A.reduceFiltration P x') (w.coneImpl P n a E)
        ≤ dist (w.A.reduceFiltration P x') (w.A.reduceFiltration P x) + dist (w.A.reduceFiltration P x) (w.coneImpl P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (distBound_3 P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem NeZeroSubmoduleZModDigitsData.mono {ω : TotalDegreeRegularCondition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.NeZeroSubmoduleZModDigitsData ω q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.NeZeroSubmoduleZModDigitsData ω q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix, fun X hX => ?_, fun X hX => NameSpanChartKindData.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem NeZeroSubmoduleZModDigitsData.topInProof_2 {ω : TotalDegreeRegularCondition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.NeZeroSubmoduleZModDigitsData ω q n a R B e τ ε) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) : IsPolarToInvariants (ζ.Y X) := by
  exact matrixCondition_2 (ζ.mean X hX)

theorem NeZeroSubmoduleZModDigitsData.eqvRefl {ω : TotalDegreeRegularCondition} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.NeZeroSubmoduleZModDigitsData ω q n a R B e τ ε) : IsCenteredEquivariant ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.topInProof_2 w hE⟩

end PairMemDomUpperData

end ZeroFreeHalfPlane
