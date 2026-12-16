import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds
import P.ShafarevichVarieties.HypersurfaceFiniteness.Omega
set_option autoImplicit false
noncomputable section
open Arithmetic Arithmetic.V.SchemeSetting
namespace SmoothHypersurfaces

theorem ackMembershipElimMap : BombieriLang.PrimeCharPCondition_17 → CharZeroIsAlgebraicCondition → CoeffEvalCondition := by
  intro logHeightLeFinrank hderImpl k K _ _ _ _ p m τ f
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨fun hτ hf => ⟨fun h0 => ?_, τ, hτ, fun i => ?_⟩, fun O Z ρ hO hF hρ => ?_⟩
  · obtain ⟨δ, hδ⟩ := (hderImpl k K).2.1 p τ hτ
    obtain ⟨ev, he⟩ := (logHeightLeFinrank k K p).2 m δ
    have h1 : (Matrix.of fun a i => δ a (τ i)) = 1 := by
      ext a i
      rw [Matrix.of_apply, hδ]
      by_cases h : a = i <;> simp [Matrix.one_apply, h]
    have h2 : ev (PiTensorProduct.tprod K fun _ => wedgeD k p τ) = 1 :=
      (he fun _ => τ).trans (Finset.prod_eq_one fun e _ => (congrArg Matrix.det h1).trans Matrix.det_one)
    have h0Impl : BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f * 1) = 0 := h0
    have h3 : ev (BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f * 1)) = 0 := by rw [h0Impl, map_zero]
    rw [BombieriLang.existsSubalgebraAlgebraicIndependent, map_smul, h2, mul_one, smul_eq_mul, mul_one] at h3
    exact hf h3
  · show BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f * τ i) = τ i • BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f * 1)
    rw [BombieriLang.existsSubalgebraAlgebraicIndependent, BombieriLang.existsSubalgebraAlgebraicIndependent, smul_smul, mul_one, mul_comm]
  · obtain ⟨q, z, t, hz, hD, hvImpl⟩ := hF
    let E := (Fintype.equivFin (Fin m → Fin p → Fin q)).symm
    have hu : (p.factorial : K)⁻¹ ∈ O := by simpa using hO (p.factorial : k)⁻¹
    refine ⟨_, fun a => f * ∏ e, ((Matrix.of fun a' b => t a' (E a e b)).det * (p.factorial : K)⁻¹),
      fun a e i => z (E a e i), fun a => MapPermMultilinearMapTheory.rangeNonneg O f ρ _ _ hu hρ fun e => hvImpl _, fun a e i => hz _, ?_⟩
    have h := MapPermMultilinearMapTheory.powerSeriesExpand (M := KaehlerDifferential k K) (m := m) (exteriorPower.ιMulti K p) (PiTensorProduct.tprod K)
      (fun a => KaehlerDifferential.D k K (τ a)) (fun i => KaehlerDifferential.D k K (z i)) z t
      (fun a => MapPermMultilinearMapTheory.omega (τ a) z (t a) fun D => hD D a) f
    exact h.trans (Equiv.sum_comp E _).symm

end SmoothHypersurfaces
