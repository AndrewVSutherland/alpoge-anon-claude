module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MetricSpaceDistTriangleTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

theorem matrixEqPow_32 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (a b : X) :
    conePairing a (a ⊞₂ b) + conePairing b (a ⊞₂ b) = radius (a ⊞₂ b) ^ 2 := by
  have h1 : dist a (a ⊞₂ b) = radius b := RadialMetricAction.distIdentity_4 a b
  have h2 : dist b (a ⊞₂ b) = radius a := by
    rw [RadialMetricAction.boxMidIdentityEq a b]
    exact RadialMetricAction.distIdentity_4 b a
  unfold RadialMetricAction.conePairing
  rw [h1, h2]
  ring

theorem matrixLeMul_19 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (a b c : X) (K ε : ℝ)
    (ha : radius a ≤ K) (hb : radius b ≤ K) (hc : radius c ≤ K) (hd : dist (a ⊞₂ b) c ≤ ε) :
    conePairing a a + conePairing b b + 2 * conePairing a b + conePairing c c - 2 * conePairing c a - 2 * conePairing c b ≤ 8 * K * ε := by
  have hidImpl := matrixEqPow_32 a b
  have hsq := RadialMetricAction.powEqMatrix a b
  have e1 := abs_le.mp (RadialMetricAction.matrixLeDist_2 a (a ⊞₂ b) c)
  have e2 := abs_le.mp (RadialMetricAction.matrixLeDist_2 b (a ⊞₂ b) c)
  have hca := RadialMetricAction.matrixIdentity c a
  have hcb := RadialMetricAction.matrixIdentity c b
  have hsa := RadialMetricAction.matrixEqPow a
  have hsbImpl := RadialMetricAction.matrixEqPow b
  have hscImpl := RadialMetricAction.matrixEqPow c
  have sumLeMul := RadialMetricAction.valueNonneg a
  have nb := RadialMetricAction.valueNonneg b
  have notBallCountable := RadialMetricAction.valueNonneg c
  have evalEqOne := RadialMetricAction.valueNonneg (a ⊞₂ b)
  have hε : 0 ≤ ε := le_trans dist_nonneg hd
  have hK : 0 ≤ K := le_trans sumLeMul ha
  have hs : radius (a ⊞₂ b) ≤ radius a + radius b := by
    show dist (a ⊞₂ b) 0 ≤ dist a 0 + dist b 0
    have h := RadialMetricAction.distBound a b 0 0
    rw [RadialMetricAction.boxEqTop] at h
    exact h
  have hcs : radius c ≤ radius (a ⊞₂ b) + ε := by
    show dist c 0 ≤ dist (a ⊞₂ b) 0 + ε
    have h := dist_triangle c (a ⊞₂ b) 0
    rw [dist_comm c (a ⊞₂ b)] at h
    linarith
  have m1 : radius a * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul ha hd dist_nonneg hK
  have prodEqMul : radius b * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul hb hd dist_nonneg hK
  have p1 : 0 ≤ (ε - (radius c - radius (a ⊞₂ b))) * (radius c + radius (a ⊞₂ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ε * (3 * K - (radius c + radius (a ⊞₂ b))) := mul_nonneg hε (by linarith)
  have p3Impl : 0 ≤ K * ε := mul_nonneg hK hε
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distLeCard_22 (w : QuantitativeImpl.PairMemDomUpperData L) {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type}
    [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)] (X : ∀ i, MixedSampleSpace → Γ i) (hX : IsUniformLocal (fun o i => X i o))
    (a b c : ν → w.W.M.F) (K ε : ℝ) (ha : ∀ i, IsPolarToInvariants (a i)) (hb : ∀ i, IsPolarToInvariants (b i)) (hc : ∀ i, IsPolarToInvariants (c i))
    (hfaImpl : ∀ i, IsFixedByStabilizer (X i) (a i)) (hfb : ∀ i, IsFixedByStabilizer (X i) (b i)) (hfc : ∀ i, IsFixedByStabilizer (X i) (c i))
    (hna : ∀ i, radius (a i) ≤ K) (hnb : ∀ i, radius (b i) ≤ K) (hnc : ∀ i, radius (c i) ≤ K)
    (hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ ε) :
    dist (boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c) ^ 2 ≤
      8 * Fintype.card ν * K * ε := by
  have hIntegrableGtMul_2 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX a a ha ha hfaImpl hfaImpl
  have htargetInProof := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX b b hb hb hfb hfb
  have hIntegrableGtMul := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX c c hc hc hfc hfc
  have hAB := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX a b ha hb hfaImpl hfb
  have hCA := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX c a hc ha hfc hfaImpl
  have hCB := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX c b hc hb hfc hfb
  have prodMulDistribHprod := RadialMetricAction.matrixBound (boxSum Finset.univ c) (boxSum Finset.univ a) (boxSum Finset.univ b)
  have hsplit := RadialMetricAction.integrableOnEqIoi (boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c)
  have hn := RadialMetricAction.powEqMatrix (boxSum Finset.univ a) (boxSum Finset.univ b)
  have hsA := RadialMetricAction.matrixEqPow (boxSum Finset.univ a)
  have hsB := RadialMetricAction.matrixEqPow (boxSum Finset.univ b)
  have hsC := RadialMetricAction.matrixEqPow (boxSum Finset.univ c)
  have hcmImpl := RadialMetricAction.matrixIdentity (boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c)
  have htermImpl : ∑ i, (conePairing (a i) (a i) + conePairing (b i) (b i) + 2 * conePairing (a i) (b i) + conePairing (c i) (c i) -
      2 * conePairing (c i) (a i) - 2 * conePairing (c i) (b i)) ≤ ∑ _i : ν, 8 * K * ε :=
    Finset.sum_le_sum fun i _ => matrixLeMul_19 (a i) (b i) (c i) K ε (hna i) (hnb i) (hnc i) (hd i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at htermImpl
  rw [← hIntegrableGtMul_2, ← htargetInProof, ← hIntegrableGtMul, ← hAB, ← hCA, ← hCB] at htermImpl
  nlinarith

end ArtinLSeries.LocalResolutionData.MetricSpaceDistTriangleTheory

end
