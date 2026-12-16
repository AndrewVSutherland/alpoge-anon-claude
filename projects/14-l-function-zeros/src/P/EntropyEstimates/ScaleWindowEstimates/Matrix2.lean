module

public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.KerMkEqMkTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem locGt_4 {Γ Δ : Type} {X : MixedSampleSpace → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

private theorem submoduleMatrix_178 {Γ Δ : Type} {X : MixedSampleSpace → Γ} (hX : Loc X) (f : Γ → Δ) :
    IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry (f ∘ X)) := by
  intro g hg
  refine submoduleMatrix_3 (locGt_4 hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

private theorem foldrEqMatrix_2 {n n' : w.A.M.F} (h : L2Filtration.IsOpposite n n') (u : ℕ → w.A.M.F) (l : List ℕ)
    (hu : ∀ i ∈ l, L2Filtration.PairingsCancelOnSteps n n' (u i)) :
    L2Filtration.PairingsCancelOnSteps n n' (List.foldr (fun a b => box a b) 0 (l.map u)) ∧
      conePairing n (List.foldr (fun a b => box a b) 0 (l.map u)) = (l.map fun i => conePairing n (u i)).sum := by
  induction l with
  | nil => exact ⟨h.constInProof_4 0, by simp [matrixEqZero]⟩
  | cons a l ih =>
    obtain ⟨hk, hs⟩ := ih fun i hi => hu i (by simp [hi])
    have ha := hu a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.stepInProof ha hk, by rw [h.matrixIdentity_15 ha hk, hs]⟩

theorem valueEqZero_523 (B : FamElimInrDepNilData) : (FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B).firstMoment = 0 := by
  have hIs : B.Is (Quotient.mk'' : MixedSampleSpace → Quotient B.existsArithmeticAbelianHeights) := Setoid.ker_mk_eq B.existsArithmeticAbelianHeights
  rw [(FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) B).eNNRealLeBall, hIs.top, neg_eq_zero]
  exact (w.A.toGaussianGeometry.normIdentity (setoidKer hIs.detLog)).1

theorem matrixInProof_565 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (B : FamElimInrDepNilData) (hB : B.Is X) :
    conePairing ((famInProof (w := w) m v T).Y X) (FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B) =
      -∑ i ∈ Finset.range m, H (fun o => artinLSeriesFilter_3 v i (T (X o))) := by
  have hExpLeMul_4 : Loc X := hX.1
  have hRev := FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) B
  have hKeyIdentity : L2Filtration.PairingsCancelOnSteps (FamElimInrDepNilData.top w.A.toGaussianGeometry B) (FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B)
      ((famInProof (w := w) m v T).Y X) :=
    FamElimInrDepNilData.topInProof_3 (LevelLift.subringInProof_29 hB (submoduleMatrixSpanRange_3 v T X hX))
  rw [hRev.matrixIdentity_61 hKeyIdentity, matrixIdentity]
  congr 1
  have hk : ∀ i ∈ (Finset.range m).toList, L2Filtration.PairingsCancelOnSteps (FamElimInrDepNilData.top w.A.toGaussianGeometry B)
      (FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B) (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))) :=
    fun i _ => FamElimInrDepNilData.topInProof_3 (LevelLift.subringInProof_29 hB (submoduleMatrix_178 hExpLeMul_4 (fun x => artinLSeriesFilter_3 v i (T x))))
  change conePairing _ (boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))) = _
  unfold boxSum
  rw [(foldrEqMatrix_2 hRev _ _ hk).2, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.top]
  exact conePairing_eq_entropy_of_isDeterminedBy hExpLeMul_4 (LevelLift.dependsOnGt X (fun x => artinLSeriesFilter_3 v i (T x)))

end ArtinLSeries.Filter.KerMkEqMkTheory
