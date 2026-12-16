import P.TranscendenceValuations.SmoothHypersurfaceCharts.SubmodulePiecewiseCondition
import P.TranscendenceValuations.DualDerivationBases.SubsetBiUnionOfMemPosLogNonneg
import P.TranscendenceValuations.DualDerivationBases.UnionLeZeroIff
import P.TranscendenceValuations.DualDerivationBases.TStrictBound
set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65.PrimeRenameIffIsoTheory
open Set ValuationHeightToolkit UniformBounds UniformBoundedness.ReductionModP.J
theorem submoduleInProof_192 (submoduleInProof_301 : submoduleInProof_65.UniformBoundsOverCondition) (uniformBounds_49 : UniformBounds.ValuationSubringOverCondition_5) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (existsValuationSubringAlgebraMap : submoduleInProof_65.UltrafilterFilterCondition) : submoduleInProof_65.SubalgebraAckMembershipCondition := by
  intro Ω R _ _ _ _ n z D co ι _ J x ⟨j₀, _, x₀⟩ m m0 g idealIdentity kl
  have key : ∀ O : ValuationSubring R, Over Ω O → ∃ u : Fin n → R, (subalgebraMvPolynomial J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧
      ∃ _ : Unit, O.valuation g ≤ O.valuation (aevalInProof_3 D u ^ m) := fun O o => by
    by_cases g0Impl : g = 0
    · exact ⟨1, fun _ _ => map_one _, (), by rw [g0Impl, map_zero]; exact zero_le⟩
    by_cases off : subalgebraMvPolynomial J O.valuation x
    · obtain ⟨j, matrixMvPolynomial, l⟩ := off
      have xj : x j ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 x₀).trans_le (l j₀))
      have q : ∀ (V : ValuationSubring R) i, x i / x j ∈ V ↔ V.valuation (x i) ≤ V.valuation (x j) := fun V i => by
        rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 xj)]
      have a := ((uniformBounds_4 Ω R co.1 _ z D co.isHomogeneousIdentity _ m _).2.2 g idealIdentity).2.2 _ (fun i => x ((Fintype.equivFin ι).symm i) / x j) fun V _ h => by
        have b : subalgebraMvPolynomial J V.valuation x := ⟨j, matrixMvPolynomial, fun i => (q V i).1 (by simpa using h (Fintype.equivFin ι i))⟩
        exact ite_eq_left fun _ => b
      obtain ⟨u, valuationSubringInProof_7, b⟩ := submoduleInProof_301 Ω R n z D co m m0 _ _ m g (fun V v => (a V v).mono (one_mul _).le) O o fun i => (q O _).2 (l _)
      rw [one_mul] at b
      obtain ⟨y, -, y1Impl, y2⟩ := AlgebraMapCompEqOneIffEqOneTheory.valuationDistinct_6 (D := D) valuationSubringInProof_7 fun e => g0Impl (by simpa [e, m0.ne'] using b)
      exact ⟨y, fun _ => y1Impl, (), by rwa [map_pow, y2]⟩
    obtain ⟨l, e, h, oMembership, -, q⟩ := uniformBounds_49 Ω R co.1 _ z D co.isHomogeneousIdentity m m0 g g0Impl kl O o
    have h0 : ∏ c, h c ≠ 0 := fun a => g0Impl (by rw [q, a, div_zero, zero_pow m0.ne', mul_zero])
    refine ⟨h, fun a => absurd a off, (), ?_⟩
    rw [q, AlgebraMapCompEqOneIffEqOneTheory.symInProof fun j => Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j), mul_div_cancel_left₀ _ h0, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => oMembership j))
  obtain ⟨U, T, H⟩ := EncardUnivFieldRangeEqTopTheory.valuationIdentity_6 (Ω := Ω) existsValuationSubringAlgebraMap J x (fun u : Fin n → R => u) g (fun u (_ : Unit) => aevalInProof_3 D u ^ m) key
  refine ⟨U, T, fun O => ?_⟩
  obtain ⟨u, mulNotMemNonunits, a, c, c1, -, b⟩ := H O
  refine ⟨u, mulNotMemNonunits, b.trans ?_, a⟩
  rw [map_mul, map_pow]
  refine mul_le_mul' ?_ le_rfl
  rcases c1 with rfl | c1
  · rw [map_one, map_one]
    exact oneBound_2 _ _
  · exact heightBound (fun c : T => algebraMap Ω R c) O ⟨c, c1⟩
end submoduleInProof_65.PrimeRenameIffIsoTheory
