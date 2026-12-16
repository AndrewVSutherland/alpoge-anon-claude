module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueConePoints.ProfileSpans.ConeRevIdentity
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory IsCompleteCAT0 ArtinLSeries.IndicatorProfiles.FoldrConsFoldrTheory_2

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem submoduleMatrixFoldr_4 {κ : Type} {Γ : Type} {V : MixedSampleSpace → Γ} (x : κ → W.M.F) (hx : ∀ k, IsFixedByStabilizer V (x k))
    (l : List κ) : IsFixedByStabilizer V ((l.map x).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (submoduleMatrixIsClosed V).1.zero
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact submoduleMatrix_61 (hx k) ih

theorem spanIdentity_114 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) {Z₁ : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hGt_19 : IsUniformLocal fun ω => (Z ω, Z₁ ω)) {κ : Type} (s : Finset κ) (I : κ → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I) (t m : κ → FinSignTypeAttributeData r)
    (ht : ∀ k, MeasurableConditionCondition n (t k)) (hm : ∀ k, MeasurableConditionCondition n (m k)) (indicatorInProof_20 : ∀ k, ArtinLSeriesCondition_9 (I k) (t k))
    (hmI : ∀ k, ArtinLSeriesCondition_9 (I k) (m k)) (u : κ → SpecAlgebraicClosureCarrier) :
    boxSum s (fun k => coneRev S n (t k) Z (u k)) ⊞₂ boxSum s (fun k => coneRev S n (m k) Z₁ (u k)) =
      boxSum s fun k => coneRev S n (t k) Z (u k) ⊞₂ coneRev S n (m k) Z₁ (u k) := by
  classical
  obtain ⟨hZImpl, dependsOnInProof_15, hind⟩ := indepIff.1 hGt_19
  have hoff : ∀ (l : List κ) (k : κ), k ∉ l → k ∈ s → (∀ j ∈ l, j ∈ s) → ∀ j ∈ l, ArtinLSeriesCondition_9 (I k)ᶜ (t j) := by
    intro l k existsDenCast mulIdentity_8 hs j hj i a μ hμ
    have hjk : j ≠ k := fun h => existsDenCast (h ▸ hj)
    have hd : Disjoint (I j) (I k) := hdis (Finset.mem_coe.2 (hs j hj)) (Finset.mem_coe.2 mulIdentity_8) hjk
    exact indicatorInProof_20 j i a μ fun hFinsuppIdentity => Set.disjoint_left.1 hd hFinsuppIdentity (by simpa using hμ)
  have hN : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      IsPolarToInvariants ((l.map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ _ q _; simp
    | cons k l ih =>
      intro hnd hs
      have hToListEqSublist := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      simp only [List.map_cons, List.foldr_cons]
      exact matrixCondition_34 S hW hZImpl (hI k) ⟨t k, u k, ht k, indicatorInProof_20 k, rfl⟩
        (coneRevIdentity S t ht u (I k)ᶜ l (hoff l k hToListEqSublist.1 (hs k (by simp)) hs')) (ih hToListEqSublist.2 hs')
  have hmainImpl : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      (l.map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 ⊞₂
          (l.map fun k => coneRev S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 =
        (l.map fun k => coneRev S n (t k) Z (u k) ⊞₂ coneRev S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons k l ih =>
      intro hnd hs
      have hToListEqSublist := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      have integerInProof_15 : IsPolarToInvariants (((k :: l).map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := hN _ hnd hs
      simp only [List.map_cons, List.foldr_cons] at integerInProof_15 ⊢
      rw [← ih hToListEqSublist.2 hs']
      exact (distIdentity_2 hind (matrixCondition_10 S (ht k) hZImpl (u k)) (hN l hToListEqSublist.2 hs') integerInProof_15 (submoduleMatrix_22 S (ht k) hZImpl (u k))
        (submoduleMatrixFoldr_4 _ (fun j => submoduleMatrix_22 S (ht j) hZImpl (u j)) l) (submoduleMatrix_22 S (hm k) dependsOnInProof_15 (u k))
        (submoduleMatrixFoldr_4 _ (fun j => submoduleMatrix_22 S (hm j) dependsOnInProof_15 (u j)) l)).2.2.symm
  simp only [boxSum]
  exact hmainImpl s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk

end ArtinLSeries.IndicatorProfiles.MeasurableSetNNRealTheory
