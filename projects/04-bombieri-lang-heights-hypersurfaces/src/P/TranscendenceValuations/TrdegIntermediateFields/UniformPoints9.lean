import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.SeparableDerivations.OptionEquivSumPUnitPowMemPow
import P.TranscendenceValuations.SeparableDerivations.PowMemO
set_option autoImplicit false

namespace UniformPoints.EssFiniteTypeIffFgTopIffTheory_2.C
open Set UniformPoints.C
theorem uniformPoints_17 : UniformPoints.C.ValuationSubringOverCondition_6 := by
  intro F K _ _ _ _ fg σ _ _ y D isHomogeneousIdentity ι κ _ Θ b f m h
  obtain ⟨Z₀, hZImpl⟩ := id fg
  obtain ⟨M, x, q, X, u, h1, h2, h3⟩ := UniformBounds.ExistsFinsetProdUnivAddTheory.insertLeSpan (F := F) (α := {S : Set K // S.Finite}) (fun O _ _ _ s => UniformBounds.RegSpanRangeEqISupTheory.valuationBound_42 O s) (fun u => ∀ A, u.1 ⊆ A → Cc D Θ b m f A)
    (fun u => u.1) (fun u => u.2) (fun O o => by
      rcases h O o with a | ⟨ε, l, g, B, a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩
      · exact ⟨⟨_, finite_range f⟩, fun _ => .inl, a⟩
      refine ⟨⟨_, (((finite_range fun i => l ^ B * g i).union (finite_range fun i => l ^ B / g i)).union
        (((finite_range f).insert 1).image (· / (ε * valuationEqMatrix D g / Θ) ^ m))).insert l⟩, fun A s => .inr ⟨ε, l, g, B, a1, a2, s (.inl rfl), a4Impl,
          fun i => ⟨s (.inr (.inl (.inl ⟨i, rfl⟩))), s (.inr (.inl (.inr ⟨i, rfl⟩)))⟩, fun a v => s (.inr (.inr ⟨a, v, rfl⟩))⟩, ?_⟩
      exact insert_subset a3 (union_subset (union_subset (range_subset_iff.2 fun i => (ackBound_2 i).1) (range_subset_iff.2 fun i => (ackBound_2 i).2)) (image_subset_iff.2 ackBound_3))) Z₀.finite_toSet
  refine ⟨M, x, h1 (.inl rfl), top_le_iff.1 (hZImpl.ge.trans (IntermediateField.adjoin.mono _ _ _ ((subset_insert _ _).trans h1))), q, X, fun i => ?_, h3⟩
  obtain ⟨c, x0, t⟩ := h2 i
  exact ⟨x0, mul_one (X i) ▸ t 1 (.inl rfl), c _ fun a v => ⟨_, t a (.inr v), mul_div_cancel_left₀ a x0⟩⟩
end UniformPoints.EssFiniteTypeIffFgTopIffTheory_2.C
