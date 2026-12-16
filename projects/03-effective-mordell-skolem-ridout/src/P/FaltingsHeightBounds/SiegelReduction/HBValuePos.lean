module
public import P.FaltingsHeightBounds.UniformThetaLevel.LcmCondition
public import P.FaltingsHeightBounds.SiegelReduction.MatrixSiegel
public import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard2
public import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard
public import P.FaltingsHeightBounds.SiegelReduction.IsPrimeGinj
public import P.FaltingsHeightBounds.SiegelReduction.HliftZeroLocus
public import P.FaltingsHeightBounds.SiegelReduction.HconnReplace
public import P.FaltingsHeightBounds.SiegelReduction.EvalMvPolynomial
public import P.FaltingsHeightBounds.SiegelReduction.HdiffHbound
public import P.FaltingsHeightBounds.SiegelReduction.HpresHdisc
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.SiegelReduction.PosDefPosDef

@[expose] public section

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

private lemma valuePos_207 {L B B' : ℕ → ℕ} {g : ℕ} (h : 0 < L g) :
    0 < maxInProof_50 L B B' g := by
  unfold maxInProof_50
  positivity

theorem hBValuePos : MaxConditionMaxCondition := by
  intro hZImpl hC hI argumentInProof_34 L B B' c hL hc hB hB' g
  refine ⟨valuePos_207 (hL g).1, fun M hM hdvd => ?_⟩
  have hL' : L g ∣ M :=
    ((dvd_mul_right (L g) (2 * max (B g) 1)).trans (dvd_mul_right _ _)).trans hdvd
  have h2 : 2 * max (B g) 1 ∣ M :=
    ((dvd_mul_left (2 * max (B g) 1) (L g)).trans (dvd_mul_right _ _)).trans hdvd
  have h4 : 4 * max (B' g) 1 ∣ M := (dvd_mul_left _ _).trans hdvd
  exact hI (matrixSiegel_5 sumBoundCard) argumentInProof_34
    sumBoundCard_2 sumBoundCard isPrimeGinj
    hliftZeroLocus
    (hconnReplace evalMvPolynomial_2 hdiffHbound)
    hpresHdisc g M hM ((hL g).2 M hM hL')
    (hZImpl castToBlocks_2 arithmeticAbelianHeights_17 sumBoundCard g
      (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM h2)
    (hC castToBlocks_2 arithmeticAbelianHeights_17 sumBoundCard
      posDefPosDef g (c g) (B' g) (hc g).1 (hc g).2 (hB' g) M hM h4)

end Arithmetic.AbelianHeights
