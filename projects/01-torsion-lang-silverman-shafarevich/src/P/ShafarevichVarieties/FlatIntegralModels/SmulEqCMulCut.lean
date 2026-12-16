import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.FlatIntegralModels.TlMove
import P.ShafarevichVarieties.FlatIntegralModels.Lift

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.B ProjectiveVarieties.B.hDataConditionGt_2

namespace ProjectiveVarieties.D

theorem idealMvPowerSeries_3.up {N D : ℕ} {K J : Type} [Field K] [Fintype J] {O : ValuationSubring K} {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} {G : J → AddSubmonoidSubmoduleCarrier N O}
    (h : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous D) : SubmoduleSpanCondition_36 D I (toAffinePoint O.subtype G) := fun f => by
  have a := fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨fun m => (Submodule.span_le (p := I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K D)).2
    (Set.range_subset_iff.2 fun j => ⟨(a j).1, (a j).2.map _⟩) m, fun m => ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O) f.coeffs
  obtain ⟨f₀, e⟩ := ProjectiveVarieties.E.CardFinsuppAntidiagNatEqChooseTheory.lift O.subtype (p := C (b.1 : K) * f) fun α => by
    rw [coeff_C_mul]
    by_cases z : f.coeff α = 0
    · exact ⟨0, by rw [z, mul_zero, map_zero]⟩
    · exact hb _ (coeff_mem_coeffs α z)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 ((h f₀).2 ⟨by rw [e]; exact I.mul_mem_left _ m.1,
    .of_map O.subtype_injective (by rw [e]; exact m.2.C_mul _)⟩)
  rw [← Submodule.smul_mem_iff _ (show (b.1 : K) ≠ 0 from fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)), smul_eq_C_mul, ← e, ← hc, map_sum]
  refine sum_mem fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem injectiveIdentityLogDetMap : IdealIdentitySummandData → ValuationSubringIdealCondition_3 → SubmoduleSpanCondition_23 → CharZeroIdealCondition_7 := by
  intro o injectiveIdentity ⟨logDet, _, fractionRingAlgebraMap⟩ N n d
  have k := o.toCramerGeneratesSolutionsGlobalData.toInrGtFlowData.toSmoothHypersurfacesSatGenFlowData
  obtain ⟨derivationInProof_6, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap (N + d)
  generalize logDet (N + d) = D at derivationInProof_6 fractionRingAlgebraMap
  refine ⟨D, (finsuppAntidiagUniv N D).card, fun K _ _ T I ⟨smImpl, cut, gt, red⟩ => ?_⟩
  have m₀ : IdealMvPolynomialCutMoveData n d 0 0 I := ⟨cut, smImpl.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (smImpl.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.bGt N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans derivationInProof_6)
  refine ⟨fun g G h => ?_, fun O t => ?_⟩
  · obtain ⟨e, -, f, pr⟩ := inrBoundIdentity_7 k o.adjoinEqTop_2 ((k.smoothHypersurfaces_4 N n 0 0 K I g).2 D m₁) (G := G) (fun j => (h _).1 (Submodule.subset_span ⟨j, rfl⟩))
      fun f p => aevalEqSpan ((h f).2 p)
    obtain ⟨R, _, _, x, integrableGt, aevalLeMul, ge⟩ := o.effectiveInProof_2 N n D K _ _ f (pr _)
    exact ⟨e, f, R, _, _, x, integrableGt, aevalLeMul, ge, gt R _ (rangeIdentity_3 k e integrableGt)⟩
  · obtain ⟨g, h⟩ := red O t
    obtain ⟨G, e⟩ := (injectiveIdentity N D K O (move g I)).1
    exact ⟨g, _, idealMvPowerSeries_3.up e, G, rfl, (fractionRingAlgebraMap N n d 0 0 K O _ le_rfl ((k.smoothHypersurfaces_4 N n 0 0 K I g).2 d m₀) h _ G e).1⟩

end ProjectiveVarieties.D
