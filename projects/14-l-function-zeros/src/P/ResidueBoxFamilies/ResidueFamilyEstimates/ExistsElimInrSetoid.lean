module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.OfApplyElimInr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem existsElimInrSetoid {Γ : Type} [Fintype Γ] {Θ : Type} (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) (g : ℕ → Γ → Θ)
    (hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b) :
    ∃ 𝒦 : Set w.A.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i, entropyFiltration w.A.toGaussianGeometry (fun o => g i (X o)) ∈ 𝒦 := by
  obtain ⟨I, hI⟩ := hX.1
  set Y : ℕ → SamplePartition MixedAlphabetIndex := fun i => Setoid.ker fun o => g i (X o) with hY
  have hon : ∀ i, (Y i).IsSupportedOn I := by
    intro i
    rw [SamplePartition.IsSupportedOn, Setoid.le_def]
    intro ω ω' h
    show g i (X ω) = g i (X ω')
    congr 1
    exact hI fun m hm => congrFun h ⟨m, hm⟩
  have anti : Antitone Y := by
    intro i j hij
    rw [Setoid.le_def]
    intro ω ω' h
    exact hg i j hij _ _ h
  have : Finite (Setoid Γ) :=
    Finite.of_injective (fun s : Setoid Γ => s.r) fun a b h => by cases a; cases b; cases h; rfl
  have hfin : (Set.range Y).Finite := by
    refine (Set.finite_range fun s : Setoid Γ => Setoid.comap X s).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Setoid.ker (g i), Setoid.ext fun a b => Iff.rfl⟩
  obtain ⟨m, hm⟩ := hfin.exists_minimal (Set.range_nonempty Y)
  obtain ⟨n, hn⟩ := hm.prop
  have adjoinLeSubmodule : ∀ i, n ≤ i → Y i = Y n := fun i hi =>
    le_antisymm (anti hi) (hn ▸ hm.2 ⟨i, rfl⟩ (hn ▸ anti hi))
  obtain ⟨𝒦, spanInProof_19, hmem⟩ := existsAddNonnegMatrixIdentity w.A.toGaussianGeometry hon anti adjoinLeSubmodule
  exact ⟨𝒦, spanInProof_19, fun i => hmem i⟩

end ArtinLSeries.ShiftedCoefficientFamilies.IsChainSetIntegralCongrFunTheory
