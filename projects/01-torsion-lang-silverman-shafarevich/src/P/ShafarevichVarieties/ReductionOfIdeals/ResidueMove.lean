import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial IsLocalRing
theorem EtaleCoordinatesDifferentiableOn.on {N : ℕ} {A B k : Type} [CommRing A] [CommRing B] [Field k] (ψ : A →+* B) (J : Ideal (AddSubmonoidSubmoduleCarrier N A)) (φ : B →+* k) (x : Fin N → k) : subringInProof_3 (J.map (map ψ)) φ x ↔ subringInProof_3 J (φ.comp ψ) x :=
  and_congr_right fun _ => (Ideal.map_le_iff_le_comap (f := map ψ) (I := J) (K := RingHom.ker (eval₂Hom φ x))).trans (forall₂_congr fun f _ => Eq.congr_left (eval₂_map ψ x φ f))
theorem injectiveIdentityCutMap : SmoothHypersurfacesBGtSummandData → ValuationSubringIdealCondition_3 → SubmoduleSpanCondition_23 → IdealIsSmoothCondition → IsHomogeneousInrBoundCondition_2 → IsHomogeneousInrBoundCondition → CharZeroIdealCondition_6 := by
  rintro o injectiveIdentity ⟨c, -, hc⟩ traceEqZero cut ge N d
  replace hc := hc (N + d)
  generalize c (N + d) = D at hc
  have derivationInProof_6 : d ≤ D := (Nat.le_add_left d N).trans hc.1
  refine ⟨D, fun n a b K _ _ I m => ⟨((o.bGt N n K I).1 d a b m).2.2 _ derivationInProof_6, fun O ⟨g, smImpl⟩ => ⟨g, ?_⟩⟩⟩
  have m' : IdealMvPolynomialCutMoveData n d a b (move g I) := (o.smoothHypersurfaces_4 N n a b K I g).2 d m
  obtain ⟨G, e⟩ := (injectiveIdentity N D K O (move g I)).1
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ (move g I).comap (map O.subtype) ∧ f.IsHomogeneous D} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  obtain ⟨rk, on⟩ := hc.2 N n d a b K O _ le_rfl m' smImpl _ G e
  obtain ⟨b1Impl, -, b2Impl, -⟩ := (o.gen N O _ G).2.2.2 _ (residue O)
  have st := cut N n d a b K O _ m' smImpl _ D G g1 (traceEqZero N n _ _ _ (toAffinePoint (residue O) G) (((o.bGt N n O _).2 smImpl).2.1 _ (residue O)) (fun j => Ideal.mem_map_of_mem _ (g1 j).1) ((b2Impl _).1 rk)
    fun k _ φ x h => (EtaleCoordinatesDifferentiableOn.on _ _ φ x).2 (on k φ x ((EtaleCoordinatesDifferentiableOn.on _ _ φ x).1 (b1Impl ▸ h)))).2
  refine ⟨fun f => ?_, smImpl.integral, ge N n D a b K O _ (((o.bGt N n K _).1 d a b m').2.2 _ derivationInProof_6) smImpl _ G (fun j => (g1 j).2) rk st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm
end ProjectiveVarieties.D
