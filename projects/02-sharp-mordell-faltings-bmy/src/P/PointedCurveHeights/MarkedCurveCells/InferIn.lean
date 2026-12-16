import P.PointedCurveHeights.MarkedCurveCells.TableLinear

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable

open scoped LaurentSeries

private theorem finsuppMemSpanRangeIffExists {F E : Type} [Field F] [Field E] [Algebra F E] {g n : ℕ}
    {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ) : IsDisc g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, ho, hl, hvImpl, -⟩ := h.2.2 k hk
  exact ⟨f, hf ▸ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩), ho, hl, hvImpl⟩

theorem inferIn : CellDataCondition_2 := by
  intro g r ε B h F _ _ hr A S hA hred
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ :=
    h F hr A Fin.elim0 S hA (fun i => i.elim0) fun w hw => by
      obtain ⟨ι, μ, O, B', hd, hO, hB, hs, hsmImpl⟩ := hred w hw
      exact ⟨ι, μ, O, B', hd, hO, hB, hs, hsmImpl, fun i => i.elim0⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν,
    fun v => (hμ v).imp fun _ => finsuppMemSpanRangeIffExists,
    fun v => (hν v).imp fun _ => finsuppMemSpanRangeIffExists, hfin, hsum⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
