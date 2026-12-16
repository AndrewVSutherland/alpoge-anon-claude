module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.GramEqDet
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem oneBound_71 (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := by
  unfold artinLSeriesCutOutInWeight_4 artinLSeriesCutOutInWeight_2
  rcases Nat.eq_zero_or_pos (artinLSeriesCutOutInWeight β r + 2 * r) with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (show artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight β r + 2 * r by omega)

theorem valuationSubringInProof_78 {Q : ℕ} [NeZero Q] (F : Φ × Fin (r + 1) → FamImpl w (ZMod Q))
    (X : MixedSampleSpace → SubringOrderExponentTestData Φ β r → ZMod Q) (hX : IsUniformLocal X) :
    (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules F)).Y X =
      (FamImpl.productSubmodules fun x : SubringOrderExponentTestData Φ β r => FamImpl.smul (artinLSeriesCutOutInWeight_4 β r x.2) (F x.1)).Y X := by
  classical
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun x o => X o x)).1 hX
  obtain ⟨ℒ, coneInProof_45, hsub, -, -⟩ := matrixIdentity_183 hI
    (𝒦 := fun x => {y | ∃ a b : ℝ≥0, y = a • (F x.1).Y (fun o => X o x) ⊞₂ b • (0 : w.A.M.F)})
    (fun x => smulBoxIdentityGe _ _) (by
      rintro x y ⟨a, b, rfl⟩
      rw [RadialMetricAction.valueEqZero_10, boxEqTop]
      exact ⟨IsPolarToInvariants.smul (matrixCondition_2 ((F x.1).mean _ (hU x))) a,
        (submoduleMatrixIsClosed _).1.smul a _ ((F x.1).fix _ (hU x))⟩)
  have hu : ∀ x : SubringOrderExponentTestData Φ β r, artinLSeriesCutOutInWeight_4 β r x.2 • (F x.1).Y (fun o => X o x) ∈ ℒ := fun x =>
    hsub x ⟨artinLSeriesCutOutInWeight_4 β r x.2, 0, by rw [RadialMetricAction.valueEqZero_10, boxEqTop]⟩
  show boxSum Finset.univ (fun l => artinLSeriesCutOutInWeight_4 β r l • boxSum Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
    boxSum Finset.univ fun x : SubringOrderExponentTestData Φ β r => artinLSeriesCutOutInWeight_4 β r x.2 • (F x.1).Y fun o => X o x
  rw [spanIdentity_35 coneInProof_45 _ hu]
  exact spanIdentity fun l _ => ZeroFreeHalfPlane.spanIdentity_3 _ _ _

end ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory
