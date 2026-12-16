import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.SmoothVarietyCounts.Clear
set_option autoImplicit false

open MvPolynomial
namespace ProjectiveVarieties.F
theorem InlHomIsUnitIffIsUnitFstTheory.degreeOfEqMinpoly {N n : ℕ} {K : Type} [Field K] {I : Ideal (AddSubmonoidSubmoduleCarrier N K)} (h : SmoothCase.IsSmooth n I) (s : inrBound I = I) : I.IsPrime ∧ ∀ l, X l ∉ I := by
  obtain ⟨P, p, m, z⟩ := h.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (AddSubmonoidSubmoduleCarrier N K) from RingHom.ext map_id, Ideal.map_id] at m
  obtain rfl : P = I := (Ideal.ext m).trans s
  exact ⟨p, fun l u => X_ne_zero l (z _ u (isHomogeneous_X K l))⟩
theorem heightTransfer_3 : BGtProperSummandNaturalData → HeightTransferImpl := by
  intro o N n K _ _ O π I _ _ smImpl st _ hInrIdentity_4 g singleMembership k _ φ x x0 hx
  choose e f hf h using singleMembership.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin N) (Fin N) O, γ.map O.subtype = g.val := ⟨fun i j => ⟨_, singleMembership.1 i j⟩, rfl⟩
  obtain ⟨-, m, -, s, -⟩ := o.move N K I g
  have _i := (InlHomIsUnitIffIsUnitFstTheory.degreeOfEqMinpoly (((o.bGt N n K I).2 smImpl).1 g) (s.trans (congrArg (move g) st))).1
  have c : ∀ p, map O.subtype (SmoothHypersurfaces.subst γ p) = SmoothHypersurfaces.subst g.val (map O.subtype p) := fun p => by rw [← hγ]; exact ((o.subst N O p).2.2.2.2.2.1 K O.subtype).1 γ
  refine InlHomIsUnitIffIsUnitFstTheory.rangeEqIdeal (J := I.comap (map O.subtype)) γ e f hf (fun p => by rw [Ideal.mem_comap, Ideal.mem_comap, c, m]) (fun i l => ?_)
    (fun l u => (InlHomIsUnitIffIsUnitFstTheory.degreeOfEqMinpoly smImpl st).2 l (by rwa [Ideal.mem_comap, map_X] at u)) φ x0 hx (hInrIdentity_4 k φ _)
  have q := (m _).2 (h i l)
  have u : SmoothHypersurfaces.subst g.val (∑ j, C ((g⁻¹).val i j) * X j) = X i := by
    rw [show (∑ j, C ((g⁻¹).val i j) * X j : AddSubmonoidSubmoduleCarrier N K) = SmoothHypersurfaces.subst (g⁻¹).val (X i) by rw [SmoothHypersurfaces.subst, aeval_X], (o.subst N K _).2.1, Units.inv_mul, (o.subst N K _).1]
  rw [SmoothHypersurfaces.subst, map_sub, map_mul, map_pow, show aeval _ (∑ j, C ((g⁻¹).val i j) * X j) = X i from u] at q
  rw [Ideal.mem_comap, map_sub, map_mul, map_pow, c, c, map_X, map_X]
  exact q
end ProjectiveVarieties.F
