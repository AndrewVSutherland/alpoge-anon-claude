import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.RepBasisMonomials

noncomputable section

open Submodule Set

namespace ProjectiveVarieties.K

theorem countInProof_14 : SmoothHypersurfacesProjectiveData → TrdegFinrankCondition → CountImpl := by
  intro o hH k E _ _ _ _ n r z D η hF _ hclImpl hJImpl f
  obtain ⟨C, hC⟩ := hJImpl
  obtain ⟨A, hA, -, hz, δ, hδ⟩ := o.intermediateFieldAlgebraicNumbers k E (Fin r) (range z) η hF.fg (finite_range z)
  obtain ⟨l, c, x, h1, h2⟩ := CountLeLengthPermIffCountTheory.isDedekindDomainNeIsIntegral z η A hA (fun i => hz ⟨i, rfl⟩) fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  obtain ⟨H, hHImpl⟩ := hH k E n l x (by simpa using hF.tb.cardinalMk_eq_trdeg.symm)
  have hW : (1 : E) ∈ span k (range (SmoothHypersurfaces.ackMembership x)) := subset_span ⟨0, rfl⟩
  refine CountLeLengthPermIffCountTheory.sMemEval z hF.tb.1 η hclImpl (span k (range (SmoothHypersurfaces.ackMembership z))) (span k (range (SmoothHypersurfaces.ackMembership x))) (subset_span ⟨0, rfl⟩)
    (fun i => subset_span ⟨i.succ, rfl⟩) (z ∘ f) (fun i => subset_span ⟨(f i).succ, rfl⟩) hW
    (fg_span (finite_range _)) c H C (span_le.2 ?_) h2 hHImpl hC
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => h1 i) i
  exact CountLeLengthPermIffCountTheory.monotoneInProof hW (Nat.zero_le c) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)

end ProjectiveVarieties.K
