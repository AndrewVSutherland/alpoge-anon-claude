import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.FlatIntegralModels.Clear
set_option autoImplicit false

namespace ProjectiveVarieties.F
open MvPolynomial ProjectiveVarieties.W.OverIndepCondition
theorem isSaturatedInrBoundMap : BGtProperSummandNaturalData → GenCondition_2 := fun o N n K _ _ O _ I natDegreeBound _ smImpl st _ hInrIdentity_4 q G e k _ φ x hx => by
  have p2 : ∀ f, IsSaturated I f → f ∈ I := fun f m => st.le (show f ∈ inrBound I from m)
  have p1 : I.IsPrime := by
    obtain ⟨P, h2, h3, -⟩ := smImpl.integral K (RingHom.id K)
    rw [show (map (RingHom.id K) : AddSubmonoidSubmoduleCarrier N K →+* AddSubmonoidSubmoduleCarrier N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
    exact (Ideal.ext fun f => (h3 f).trans ⟨p2 f, fun hf => submoduleMatrix_10.iLeInrBound I hf⟩ : P = I) ▸ h2
  obtain ⟨L, _, ψ, ξ, hξ⟩ : ∃ (L : Type) (_ : Field L) (ψ : K →+* L) (ξ : Fin N → L), ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I :=
    ⟨FractionRing (AddSubmonoidSubmoduleCarrier N K ⧸ I), inferInstance, ((algebraMap (AddSubmonoidSubmoduleCarrier N K ⧸ I) _).comp (Ideal.Quotient.mk I)).comp C, (algebraMap (AddSubmonoidSubmoduleCarrier N K ⧸ I) _).comp (Ideal.Quotient.mk I) ∘ X, fun f => by
      rw [← eval₂_comp_left, eval₂_eta, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨H, h, h1, h2, h3⟩ : ∃ (H : Fin (N - (n + 1)) → AddSubmonoidSubmoduleCarrier N K) (h : AddSubmonoidSubmoduleCarrier N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
    have on : subringInProof_3 I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l => ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
    obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain rfl : gen H = I := e
    have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, subringInProof_3 (gen H) φ x → (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (adjugateEqPerm H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (adjugateEqPerm H ι κ) = 0 := fun k _ φ x hx => by
      obtain ⟨w, h1, h2⟩ := smImpl.smooth k φ x hx.1 hx.2
      exact ((((o.gen N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
    obtain ⟨ι, κ, h, h1, h2⟩ := o.adjoinEqTop_2 N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1) (fun ι κ => submoduleMatrix_10.iLeInrBound _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
    exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)), fun f hf => CardBallCondition.mulMemI h1 hf⟩
  have p3Impl : (gen G).IsPrime := e ▸ Ideal.comap_isPrime _ _
  have mG : ∀ f, f ∈ gen G ↔ map (algebraMap O K) f ∈ I := fun f => e ▸ Iff.rfl
  have hProdMemIdentity : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  rw [← e] at hInrIdentity_4
  obtain ⟨w, w1Impl, w2Impl⟩ := hInrIdentity_4 k φ x hx.1 hx.2
  obtain ⟨ι, κ, h0⟩ := ((((o.gen N O _ G).1 k φ x).2 hx).2 n w ⟨w1Impl, w2Impl⟩).2.1
  obtain ⟨P, q1Impl, q2Impl, q3Impl⟩ := o.hMap_62 N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (hProdMemIdentity _)) h0
  obtain ⟨b1Impl, b2Impl, -⟩ := (o.gen N O _ (G ∘ ι)).2.2.2 K (algebraMap O K)
  obtain ⟨u, u1, primrecGtUnpair⟩ := swap ψ ξ H (toAffinePoint (algebraMap O K) (G ∘ ι)) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 ((mG _).1 (hProdMemIdentity _))) (fun e => h2 ((hξ _).1 e))
    (fun t => h3 _ ((mG _).1 (hProdMemIdentity _))) fun e => h0 (hx.2 (adjugateEqPerm (G ∘ ι) id κ) ((mG _).2 (b2Impl _ id κ ▸ (hξ _).1 e)))
  obtain ⟨h₀, v, v0, e'⟩ := clear (A := O) (u * h)
  have n0 : h₀ ∉ P := fun m => by
    obtain ⟨g, g0Impl, g1⟩ := (q3Impl _).1 m
    have := (hξ _).2 ((mG _).1 ((p3Impl.mem_or_mem (Ideal.span_mono (Set.range_comp_subset_range ι G) g1)).resolve_left fun z => g0Impl (hx.2 g z)))
    rw [e', eval₂_mul, eval₂_mul, eval₂_C] at this
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) this
  choose g g0Impl g1 using fun j => (q3Impl (G j)).1 (by
    obtain ⟨a, a0, a1⟩ := pNeNatDegree_2 (K := K) (gen (G ∘ ι)) (h₀ * G j) (by
      rw [← b1Impl, map_mul, e', mul_right_comm, mul_assoc u]
      exact Ideal.mul_mem_right _ _ (CardBallCondition.mulMemI primrecGtUnpair (h3 _ ((mG _).1 (hProdMemIdentity j)))))
    exact (q1Impl.mem_or_mem ((q1Impl.mem_or_mem ((q3Impl _).2 ⟨1, by simp, by rwa [one_mul]⟩)).resolve_left fun z => a0 (q2Impl a z))).resolve_left n0)
  refine ⟨ι, κ, ∏ j, g j, fun j => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _) (g1 j), ?_⟩
  rw [eval₂_mul, eval₂_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => g0Impl j) h0
end ProjectiveVarieties.F
