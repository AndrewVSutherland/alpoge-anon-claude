import P.ShafarevichVarieties.GeneralTypeCase.ProjectiveVarietiesMap
import P.ShafarevichVarieties.GeneralTypeCase.IsAlgebraicAlgebraMapCardinalMkEq

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.G

theorem rangeIdentityOverMap : EffectiveChartAtData → ValuationSubringOverCondition_2 → CharZeroIdealCondition := by
  intro o instNoIndexOfNat N n d K _ _ I h
  refine ⟨h.1, h.2.1, fun R _ _ x rangeIdentity_3 => ?_⟩
  obtain ⟨r, ψ, ⟨z, D, m, tb, du, m0, coeffIffRange, ge⟩, smImpl⟩ := h.2.2 R x rangeIdentity_3
  have fg := ContainsSpecialLinearCardCondition_9.intermediateFieldEqTop_2 rangeIdentity_3.2
  have f := MvPolynomialHasSumCondition.isHomogeneousIdentity fg tb du
  have pMemIdeal : Over K (⊤ : ValuationSubring R) := fun _ => trivial
  have al : x ≠ 0 → ∀ a, a ∈ Local K x ⊤ := fun x0 a => by
    obtain ⟨B, e, zilberPinkConjectureEqToL, -, k⟩ := instNoIndexOfNat N K R x ⊤ x0 pMemIdeal
    rw [← e]
    exact CardinalMkEqIsTranscendenceBasisTheory.all rangeIdentity_3.2 B (fun a m => (zilberPinkConjectureEqToL a m).2) (fun l analyticAtInProof => (k l analyticAtInProof).1 fun _ => trivial) a
  obtain ⟨i, hi⟩ := ge ⊤ pMemIdeal
  have i0 : ψ i ≠ 0 := by
    have := hi z fun j => al (CardinalMkEqIsTranscendenceBasisTheory.evalIffFilter rangeIdentity_3.2 (tb.1.transcendental j)) _
    rw [du, Matrix.det_one, map_one, one_pow] at this
    exact (Valuation.pos_iff _).1 (zero_lt_one.trans_le this)
  obtain ⟨B, e, -, -, k⟩ := instNoIndexOfNat r K R ψ ⊤ (Function.ne_iff.2 ⟨i, i0⟩) pMemIdeal
  have x0 : x ≠ 0 := MvPolynomialHasSumCondition.evalIffFilter (K := K) (O := ⊤) (a := 1) (by rw [smImpl ⊤ pMemIdeal, ← e]; exact B.one_mem)
  obtain ⟨z', isTranscendenceBasisInProof_33, hz⟩ := CardinalMkEqIsTranscendenceBasisTheory.linearIndependentMemSubmodule tb (s := Set.range fun j => ψ j / ψ i) fun a => by
    have m := al x0 a
    rw [smImpl ⊤ pMemIdeal, ← e] at m
    exact (k i i0).2 (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).toSubalgebra
      (fun a m => ⟨trivial, fun _ => (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).inv_mem m⟩)
      (fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) m
  obtain ⟨⟨D', f', -⟩, q⟩ := o.vEqZero K R fg (Fin n) z' isTranscendenceBasisInProof_33
  obtain ⟨j0Impl, e'⟩ := q z D f
  have hMulIdentity_17 : ∀ j, GT.Regular D' m (ψ j / evalInProof D z' ^ m) := fun j O a b => by
    obtain ⟨c, u, s⟩ := coeffIffRange j O a b
    exact ⟨c, u, CardinalMkEqIsTranscendenceBasisTheory.differentiableAtEqToP j0Impl (s.trans (congrArg (fun t => (c : R) * t ^ m) (e' D' f' fun j => u j)))⟩
  refine ⟨fg, n, z', D', m, ψ i / evalInProof D z' ^ m, isTranscendenceBasisInProof_33, Matrix.ext fun a b => (f'.dual a b).trans Matrix.one_apply.symm, m0,
    div_ne_zero i0 (pow_ne_zero _ j0Impl), hMulIdentity_17 i, fun a => ?_⟩
  obtain ⟨j, s⟩ := hz a
  have s' : ψ i / evalInProof D z' ^ m * z' a = ψ j / evalInProof D z' ^ m := by
    rw [← show ψ j / ψ i = z' a from s, div_mul_eq_mul_div, mul_div_cancel₀ _ i0]
  rw [s']
  exact hMulIdentity_17 j

end ProjectiveVarieties.G
