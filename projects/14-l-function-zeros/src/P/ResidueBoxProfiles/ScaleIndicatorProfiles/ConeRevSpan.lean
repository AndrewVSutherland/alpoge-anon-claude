module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueConePoints.ProfileSpans.DistIdentitySubmoduleMatrixEq
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.IndepLeMatrix
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ToNNReal
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.PowLeCone
public import P.ResidueConePoints.PrimewiseSpans.ConeRevLeMatrix
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

def coneRevSpan (L : PolynomialAPosMeasurableCondition p n) (B : Set ℝ) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (s : SpecAlgebraicClosureCarrier) (u : ℕ → SpecAlgebraicClosureCarrier) :
    W.M.F :=
  coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s ⊞₂
    (boxSum (rangeFilter_14 L.a L.lo) fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) ⊞₂
    coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s

namespace hSpanIdentityEqConeRev

theorem matrixBound_230 (z : W.M.F) (l : List W.M.F) :
    (l.map (conePairing z)).sum ≤ conePairing z (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h := matrixBound z x (l.foldr (· ⊞₂ ·) 0)
    linarith

theorem matrixBound_30 {σ : Type} (z : W.M.F) (s : Finset σ) (u : σ → W.M.F) :
    ∑ i ∈ s, conePairing z (u i) ≤ conePairing z (boxSum s u) := by
  have h := matrixBound_230 z (s.toList.map u)
  rw [List.map_map, Finset.sum_map_toList] at h
  exact h

theorem foldrIdentity_20 {G : Set W.M.F} (l : List W.M.F) (hl : ∀ x ∈ l, x ∈ G) :
    l.foldr (· ⊞₂ ·) 0 = 0 ∨ BoxAPosCases G (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    have hx : x ∈ G := hl x (by simp)
    right
    rcases ih (fun y hy => hl y (by simp [hy])) with h | h
    · simp only [List.foldr_cons]
      rw [h, boxEqTop]
      exact BoxAPosCases.pt hx
    · exact BoxAPosCases.box (BoxAPosCases.pt hx) h

theorem spanIdentity_155 {σ : Type} {G : Set W.M.F} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ G) : boxSum s u = 0 ∨ BoxAPosCases G (boxSum s u) := by
  refine foldrIdentity_20 (s.toList.map u) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem artinLSeries_41 {I J : Set ℝ} (hIJ : I ⊆ J) {t : FinSignTypeAttributeData r} (ht : ArtinLSeriesCondition_9 I t) : ArtinLSeriesCondition_9 J t :=
  fun i j μ hμ => ht i j μ fun h => hμ (hIJ h)

theorem pairwiseDisjointGtDep (a : ℝ) (B : Set ℝ) (s : Finset ℕ) :
    Set.PairwiseDisjoint (s : Set ℕ) fun e => depInProof_20 a B e := by
  intro e _ e' _ hNeInProof
  show Disjoint (depInProof_20 a B e) (depInProof_20 a B e')
  refine Set.disjoint_left.2 fun μ h1 h2 => ?_
  have h1Impl : |a - e * μ| < μ / 3 := h1.2
  have h2' : |a - e' * μ| < μ / 3 := h2.2
  have hμ : 0 < μ := by
    have := abs_nonneg (a - e * μ)
    linarith
  rcases abs_lt.1 h1Impl with ⟨h1a, h1b⟩
  rcases abs_lt.1 h2' with ⟨h2aImpl, h2b⟩
  rcases Nat.lt_or_gt_of_ne hNeInProof with h | h
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right hc hμ.le
    nlinarith

end hSpanIdentityEqConeRev

theorem zModBound_22 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B)
    (s : SpecAlgebraicClosureCarrier) :
    ∃ u : ℕ → SpecAlgebraicClosureCarrier, ∀ Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal Z →
      dist (coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s)
        (coneRevSpan S L B Z s u ⊞₂ fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ^ 2 ≤ leTransPushNeg p r n := by
  classical
  have intermediateFieldInProof_131 := ValRevAeRestrictMemTheory.artinLSeries_23 (r := r) L
  have hSubmoduleLeH := fun e => ValRevAeRestrictMemTheory.depIndicatorPolynomial (r := r) L hB.1 e
  have isPreconnectedInProof_12 := ValRevAeRestrictMemTheory.nNRealCoeNonneg (r := r) L hB.1
  have elimNode : ∀ e : ℕ, ∃ v : SpecAlgebraicClosureCarrier, Odd e → ∀ Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal Z →
      radius (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z v) ^ 2 ≤
        conePairing (coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s) (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z v) := by
    intro e
    by_cases he : Odd e
    · have hfix : ∀ v ∈ N, IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ g _ => valueEqZero_4 g
      obtain ⟨v, hvImpl⟩ := indepLeMatrix S hW hn hp hrp L hN ℓ hℓ hB he s
      exact ⟨v, fun _ Z hZImpl => hvImpl Z hfix hZImpl (AbsSubLeExpectEqSumDivCardTheory.indepGt hZImpl.1)⟩
    · exact ⟨s, fun h => absurd h he⟩
  choose u hu' using elimNode
  refine ⟨u, fun Z hZImpl => ?_⟩
  have hu : ∀ e : ℕ, Odd e → radius (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) ^ 2 ≤
      conePairing (coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s) (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) :=
    fun e he => hu' e he Z hZImpl
  rw [coneRevSpan, OnePointMeasurableRealToNNRealTheory.valueEqZero_38 N (s.idealInclusion p), boxEqTop]
  have hIsIntegralIdentity_7 : MeasurableSet (artinLSeries_5 (L.a : ℝ)) := by
    unfold artinLSeries_5
    exact measurableSet_le measurable_const measurable_id
  have finrankLog_3 : ∀ e : ℕ, MeasurableSet (depInProof_20 (L.a : ℝ) B e) := fun e =>
    (hB.1.diff hIsIntegralIdentity_7).inter (measurableSet_lt
      ((by fun_prop : Continuous fun μ : ℝ => |(L.a : ℝ) - e * μ|).measurable)
      ((by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable))
  have hLogFactorial_2 : MeasurableSet (rangeFilterDep (L.a : ℝ) L.lo B) :=
    (hIsIntegralIdentity_7.union (Finset.measurableSet_biUnion _ fun e _ => finrankLog_3 e)).compl
  have hArtinLSeriesEqBy : ArtinLSeriesCondition_9 (artinLSeries_5 (L.a : ℝ)) (indicatorMatrixZMod r L.a L.b L.c) := by
    intro i j μ hμ
    simp [indicatorMatrixZMod, Set.indicator, hμ]
  have hDepEqBy_4 : ∀ e, ArtinLSeriesCondition_9 (depInProof_20 (L.a : ℝ) B e) (depIndicator r L.a L.c L.polynomialInProof_4 B e) := by
    intro e i j μ hμ
    simp [depIndicator, Set.indicator, hμ]
  have hByIdentity_573 : ArtinLSeriesCondition_9 (rangeFilterDep (L.a : ℝ) L.lo B) (indicatorToNNReal_2 r L.a L.lo L.b L.c B) := by
    intro i j μ hμ
    simp [indicatorToNNReal_2, Set.indicator, hμ]
  have hDepIdentity_13 : ∀ e, depInProof_20 (L.a : ℝ) B e ⊆ (artinLSeries_5 (L.a : ℝ))ᶜ := fun e μ hμ => hμ.1.2
  have hInlIdentity_46 : artinLSeries_5 (L.a : ℝ) ⊆ (rangeFilterDep (L.a : ℝ) L.lo B)ᶜ := fun μ hμ hr => hr (Or.inl hμ)
  have hDepIdentity_22 : ∀ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, depInProof_20 (L.a : ℝ) B e ⊆ (rangeFilterDep (L.a : ℝ) L.lo B)ᶜ :=
    fun e he μ hμ hr => hr (Or.inr (Set.mem_biUnion he hμ))
  have hsq : ∀ {t : FinSignTypeAttributeData r}, MeasurableConditionCondition n t → ∀ v : SpecAlgebraicClosureCarrier, radius (coneRev S n t Z v) ^ 2 = coneInProof_3 p n t t := by
    intro t ht v
    rw [← matrixEqPow]
    exact matrixIdentity_32 S ht ht hZImpl v
  have hnorm := ValRevAeRestrictMemTheory.powLeCone S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : MixedSampleSpace => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => valueEqZero_4 g) hZImpl (AbsSubLeExpectEqSumDivCardTheory.indepGt hZImpl.1) hB s
  have h0 : radius (fibZMod p N (fun _ => (0 : W.M.F)) (s.idealInclusion p)) ^ 2 = 0 := by
    rw [OnePointMeasurableRealToNNRealTheory.valueEqZero_38 N (s.idealInclusion p), valueEqZero_8]; norm_num
  rw [h0, add_zero] at hnorm
  rw [← hsq intermediateFieldInProof_131 s, ← hsq isPreconnectedInProof_12 s,
    Finset.sum_congr rfl fun e _ => (hsq (hSubmoduleLeH e) (u e)).symm] at hnorm
  have hMulLeMulOfNonnegLeftIdentity_23 := ValRevAeRestrictMemTheory.coneRevLeMatrix S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : MixedSampleSpace => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => valueEqZero_4 g) hZImpl (AbsSubLeExpectEqSumDivCardTheory.indepGt hZImpl.1) s
  have hMatrixIdentity_52 := ValRevAeRestrictMemTheory.coneRevLeMatrix_2 S hW hn hp hrp L hN ℓ hℓ (Z' := fun _ : MixedSampleSpace => ()) (y := fun _ => (0 : W.M.F)) (fun _ _ g _ => valueEqZero_4 g) hZImpl (AbsSubLeExpectEqSumDivCardTheory.indepGt hZImpl.1) hB s
  set h := coneRevIdealInclusion S L r N ℓ (fun _ => 0) Z s with hh
  set A := coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s with hA
  set X := boxSum (rangeFilter_14 L.a L.lo) fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e) with hX
  set C := coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s with hC
  have hInrMvPolynomial : X = 0 ∨ BoxAPosCases (coneRev_4 S n Z (artinLSeries_5 (L.a : ℝ))ᶜ) X :=
    hSpanIdentityEqConeRev.spanIdentity_155 _ _ fun e _ =>
      ⟨_, u e, hSubmoduleLeH e, hSpanIdentityEqConeRev.artinLSeries_41 (hDepIdentity_13 e) (hDepEqBy_4 e), rfl⟩
  have modInProof : conePairing A X ≤ 0 := by
    rcases hInrMvPolynomial with h0 | hw
    · rw [h0, matrixEqZero]
    · exact matrixNonpos_11 S hW hn hZImpl hIsIntegralIdentity_7 intermediateFieldInProof_131 hArtinLSeriesEqBy s hw
  have hConeRevEqBy : BoxAPosCases (coneRev_4 S n Z (rangeFilterDep (L.a : ℝ) L.lo B)ᶜ) (A ⊞₂ X) := by
    have hConeRevIdentity_2 : A ∈ coneRev_4 S n Z (rangeFilterDep (L.a : ℝ) L.lo B)ᶜ :=
      ⟨_, s, intermediateFieldInProof_131, hSpanIdentityEqConeRev.artinLSeries_41 hInlIdentity_46 hArtinLSeriesEqBy, rfl⟩
    rcases hSpanIdentityEqConeRev.spanIdentity_155 (G := coneRev_4 S n Z (rangeFilterDep (L.a : ℝ) L.lo B)ᶜ)
        (rangeFilter_14 L.a L.lo) (fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e))
        (fun e he => ⟨_, u e, hSubmoduleLeH e, hSpanIdentityEqConeRev.artinLSeries_41 (hDepIdentity_22 e he) (hDepEqBy_4 e), rfl⟩) with h0 | hw
    · rw [← hX] at h0
      rw [h0, boxEqTop]
      exact BoxAPosCases.pt hConeRevIdentity_2
    · exact BoxAPosCases.box (BoxAPosCases.pt hConeRevIdentity_2) hw
  have hMatrixEqBy_37 : conePairing (A ⊞₂ X) C ≤ 0 := by
    rw [matrixIdentity]
    exact matrixNonpos_11 S hW hn hZImpl hLogFactorial_2 isPreconnectedInProof_12 hByIdentity_573 s hConeRevEqBy
  have hValuePos_32 : radius X ^ 2 = ∑ e ∈ rangeFilter_14 L.a L.lo, radius (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) ^ 2 :=
    spanEqConeRev S hW hn hZImpl (rangeFilter_14 L.a L.lo) (fun e => depInProof_20 (L.a : ℝ) B e) finrankLog_3
      (hSpanIdentityEqConeRev.pairwiseDisjointGtDep _ _ _) (fun e => depIndicator r L.a L.c L.polynomialInProof_4 B e) hSubmoduleLeH hDepEqBy_4 u
  have hTn : radius (A ⊞₂ X ⊞₂ C) ^ 2 ≤ radius A ^ 2 +
      ∑ e ∈ rangeFilter_14 L.a L.lo, radius (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) ^ 2 + radius C ^ 2 := by
    rw [powEqMatrix (A ⊞₂ X) C, powEqMatrix A X, hValuePos_32]
    linarith
  have hRangeFilterEqBy : ∑ e ∈ rangeFilter_14 L.a L.lo, radius (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) ^ 2 ≤ conePairing h X := by
    refine le_trans (Finset.sum_le_sum fun e he => hu e (Finset.mem_filter.1 he).2) ?_
    exact hSpanIdentityEqConeRev.matrixBound_30 h _ _
  have hCoeNatCast : conePairing h A + conePairing h X + conePairing h C ≤ conePairing h (A ⊞₂ X ⊞₂ C) := by
    have h1 := matrixBound h (A ⊞₂ X) C
    have h2 := matrixBound h A X
    linarith
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = radius x ^ 2 + radius x' ^ 2 - 2 * conePairing x x' := by
    intro x x'
    unfold conePairing
    ring
  rw [hd]
  linarith

end ArtinLSeries.IndicatorProfiles
