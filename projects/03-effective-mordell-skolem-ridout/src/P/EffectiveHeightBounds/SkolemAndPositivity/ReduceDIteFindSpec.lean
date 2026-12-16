module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

private theorem univIccLe (N M : ℕ) :
    {p : (Fin N → ℤ) × (Fin N → ℤ) | (∀ i, |p.1 i| ≤ M) ∧ ∀ i, |p.2 i| ≤ M}.Finite := by
  have hI : (Set.pi Set.univ fun _ : Fin N => Set.Icc (-(M : ℤ)) M).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro ⟨c, u⟩ ⟨hc, hu⟩
  exact ⟨fun i _ => abs_le.mp (hc i), fun i _ => abs_le.mp (hu i)⟩

open Classical in
private def recSeqFind (N : ℕ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℕ :=
  if h : ∃ k, recSeq N p.1 p.2 k = 0 then Nat.find h else 0

private def imageBddAbove (N M : ℕ) : ℕ :=
  Classical.choose ((univIccLe N M).image (recSeqFind N)).bddAbove

private theorem imageBddAboveLe (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u0 i| ≤ M) :
    recSeqFind N (c, u0) ≤ imageBddAbove N M :=
  Classical.choose_spec ((univIccLe N M).image (recSeqFind N)).bddAbove
    ⟨(c, u0), ⟨hc, hu⟩, rfl⟩

theorem reduceDIteFindSpec : SkolemBoundCondition := by
  refine ⟨imageBddAbove, fun N M c u0 hc hu h => ⟨recSeqFind N (c, u0), ?_, ?_⟩⟩
  · exact imageBddAboveLe N M c u0 hc hu
  · simp only [recSeqFind, h, ↓reduceDIte]
    exact Nat.find_spec h

end Arithmetic.Roth.Subspace
