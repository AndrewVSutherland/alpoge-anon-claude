module
public import P.ResidueConePoints.ProfileSpans.ConeRevIdentity
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ConeRevSpan
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.FoldrConsFoldrTheory_2

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem matrixConditionGtConeRev (hW : IooCondition) (hZImpl : IsUniformLocal Z) (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSet B)
    (u : ℕ → SpecAlgebraicClosureCarrier) (l : List ℕ) (hl : l.Nodup) :
    IsPolarToInvariants ((l.map fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons k l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    refine matrixCondition_34 S hW hZImpl (measurableSetDep _ hB k)
      ⟨_, u k, ValRevAeRestrictMemTheory.depIndicatorPolynomial L hB k, depDepIndicator _ _ _ _ k, rfl⟩ ?_ (ih hnd.2)
    refine coneRevIdentity S _ (fun e => ValRevAeRestrictMemTheory.depIndicatorPolynomial L hB e) u _ l fun j hj => ?_
    have hjk : j ≠ k := fun h => hnd.1 (h ▸ hj)
    exact artinLSeries_41 (disjointDep _ B hjk).subset_compl_right (depDepIndicator _ _ _ _ j)

theorem matrixConditionSubmoduleMatrix_6 (hW : IooCondition) (hZImpl : IsUniformLocal Z) (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSet B)
    (s : SpecAlgebraicClosureCarrier) (u : ℕ → SpecAlgebraicClosureCarrier) : IsPolarToInvariants (coneRevSpan S L B Z s u) ∧ IsFixedByStabilizer Z (coneRevSpan S L B Z s u) := by
  have hMatrixConditionIdentity_50 : IsPolarToInvariants (boxSum (rangeFilter_14 L.a L.lo) fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) :=
    matrixConditionGtConeRev S hW hZImpl L hB u (rangeFilter_14 (L.a : ℝ) L.lo).toList (Finset.nodup_toList _)
  have injectiveWord : ∀ J : Set ℝ, (∀ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, depInProof_20 L.a B e ⊆ J) →
      (boxSum (rangeFilter_14 L.a L.lo) fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) = 0 ∨
        BoxAPosCases (coneRev_4 S n Z J) (boxSum (rangeFilter_14 L.a L.lo) fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) :=
    fun J hJImpl => coneRevIdentity S _ (fun e => ValRevAeRestrictMemTheory.depIndicatorPolynomial L hB e) u J (rangeFilter_14 (L.a : ℝ) L.lo).toList fun e he =>
      artinLSeries_41 (hJImpl e (Finset.mem_toList.1 he)) (depDepIndicator _ _ _ _ e)
  have houseCoeff : ∀ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, depInProof_20 L.a B e ⊆ (rangeFilterDep L.a L.lo B)ᶜ := fun e he μ hμ => by
    simp only [rangeFilterDep, compl_compl]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hμ⟩)
  have computableInProof_142 : artinLSeries_5 (L.a : ℝ) ⊆ (rangeFilterDep L.a L.lo B)ᶜ := fun μ hμ => by
    simp only [rangeFilterDep, compl_compl]
    exact Set.mem_union_left _ hμ
  have hhi : coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s ∈ coneRev_4 S n Z (artinLSeries_5 L.a) :=
    ⟨_, s, ValRevAeRestrictMemTheory.artinLSeries_23 L, indicatorInProof_11 _ _ _, rfl⟩
  have hcst : coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s ∈ coneRev_4 S n Z (rangeFilterDep L.a L.lo B) :=
    ⟨_, s, ValRevAeRestrictMemTheory.nNRealCoeNonneg L hB, indicatorInProof_17 _ _ _ _ _, rfl⟩
  have h1 := matrixCondition_34 S hW hZImpl (measurableSetInProof_7 _) hhi
    (injectiveWord _ fun e _ μ hμ => hμ.1.2) hMatrixConditionIdentity_50
  have hy : BoxAPosCases (coneRev_4 S n Z (rangeFilterDep L.a L.lo B)ᶜ) (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s ⊞₂
      boxSum (rangeFilter_14 L.a L.lo) fun e => coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z (u e)) := by
    have hComplCompl := coneRevInclusion S computableInProof_142 hhi
    rcases injectiveWord _ houseCoeff with h | h
    · rw [h, boxEqTop]
      exact BoxAPosCases.pt hComplCompl
    · exact BoxAPosCases.box (BoxAPosCases.pt hComplCompl) h
  have h2 := matrixCondition_34 S hW hZImpl (measurableSetInProof_6 _ _ hB) hcst (Or.inr hy) h1
  refine ⟨?_, ?_⟩
  · unfold coneRevSpan
    rw [boxMidIdentityEq _ (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s)]
    exact h2
  · exact submoduleMatrix_61 (submoduleMatrix_95 S hZImpl hy) (submoduleMatrix_22 S (ValRevAeRestrictMemTheory.nNRealCoeNonneg L hB) hZImpl s)

theorem coneRevIdentity_4 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (g : mixedRenamingGroup) {E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hE : IsUniformLocal E) (v : SpecAlgebraicClosureCarrier) : g • coneRev S n a E v = coneRev S n a (moveVar g E) v := by
  cases v with
  | none => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S (fun i => ha _)).eqv g E hE
  | some w => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).eqv g _ (PrimeCharPCondition_5.aevalIdentityGt hE _)

theorem zModGt_103 (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSet B) (s : SpecAlgebraicClosureCarrier) (u : ℕ → SpecAlgebraicClosureCarrier) :
    Eqv fun Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n) => coneRevSpan S L B Z s u := by
  intro g E hE
  show g • coneRevSpan S L B E s u = coneRevSpan S L B (moveVar g E) s u
  have hk : ∀ e v, g • coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) E v = coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) (moveVar g E) v :=
    fun e v => coneRevIdentity_4 S (ValRevAeRestrictMemTheory.depIndicatorPolynomial L hB e) g hE v
  simp only [coneRevSpan, isometrySmulLipschitzWithEq, spanIdentity_2, hk, coneRevIdentity_4 S (ValRevAeRestrictMemTheory.artinLSeries_23 L) g hE,
    coneRevIdentity_4 S (ValRevAeRestrictMemTheory.nNRealCoeNonneg L hB) g hE]

end ArtinLSeries.IndicatorProfiles.FoldrConsFoldrTheory_2

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

theorem zModGt_69 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) (s : SpecAlgebraicClosureCarrier) (u : ℕ → SpecAlgebraicClosureCarrier) :
    (∀ Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal Z → IsPolarToInvariants (coneRevSpan S L B Z s u) ∧ IsFixedByStabilizer Z (coneRevSpan S L B Z s u)) ∧
      Eqv fun Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n) => coneRevSpan S L B Z s u :=
  ⟨fun _ hZImpl => FoldrConsFoldrTheory_2.matrixConditionSubmoduleMatrix_6 S hW hZImpl L hB.1 s u, FoldrConsFoldrTheory_2.zModGt_103 S L hB.1 s u⟩

end ArtinLSeries.IndicatorProfiles
