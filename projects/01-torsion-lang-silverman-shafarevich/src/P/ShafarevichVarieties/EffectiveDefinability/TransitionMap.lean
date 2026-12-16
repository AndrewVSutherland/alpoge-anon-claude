import P.ShafarevichVarieties.EffectiveDefinability.IsSaturated
set_option autoImplicit false
namespace EffectiveDefinability.SurjectiveRestrictDomainOfIsTheory
open MvPolynomial hiding funext
open Filter Cardinal

theorem supIdentity (k L : Type) [Field k] [Field L] [Algebra k L] [Algebra k ℂ] (h : #L ≤ ℵ₀) : Nonempty (L →ₐ[k] ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k ℂ
  have c := aleph0_lt_continuum.trans_eq mk_complex.symm
  obtain ⟨j⟩ := (Cardinal.le_def s t).1 (((mk_set_le s).trans h).trans (c.le.trans_eq
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht ((mk_le_of_injective (algebraMap k L).injective).trans h) c)))
  have := hs.isAlgebraic_field
  exact ⟨(IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E := L) ((IntermediateField.val _).comp
    (hs.1.aevalEquivField.symm.trans (ht.1.comp j j.injective).aevalEquivField).toAlgHom)).choose⟩
theorem aevalIdentity_611 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a b : ℕ → A) (P : MvPolynomial ℕ ℤ) : f (aeval (ilImpl a b) P) = aeval (ilImpl (f ∘ a) (f ∘ b)) P :=
  (comp_aeval_apply _ f.toIntAlgHom P).trans (congrArg (aeval · P) (funext fun _ => apply_ite f _ _ _))
theorem transitionMapImpl {Ω : Type} [Field Ω] (j : ℂ →+* Ω) (c : E) (x : ℕ → Ω) : ∃ e : E, ∀ P : MvPolynomial ℕ ℤ, aeval (ilImpl c e) P = 0 ↔ aeval (ilImpl (j ∘ c) x) P = 0 := by
  let _ := (j.comp (Subfield.closure (Set.range c)).subtype).toAlgebra
  have r : ∀ {α : Type} (y : ℕ → α), #(Set.range y) ≤ ℵ₀ := fun y => (Set.countable_range y).le_aleph0
  obtain ⟨φ⟩ := supIdentity (Subfield.closure (Set.range c)) (IntermediateField.adjoin (Subfield.closure (Set.range c)) (Set.range x))
    ((IntermediateField.cardinalMk_adjoin_le _ _).trans (sup_le (sup_le ((Subfield.cardinalMk_closure_le_max _).trans (max_le (r c) le_rfl)) (r x)) le_rfl))
  obtain ⟨a, b, p, q, u⟩ : ∃ a b : ℕ → IntermediateField.adjoin (Subfield.closure (Set.range c)) (Set.range x), φ.toRingHom ∘ a = c ∧
      algebraMap _ Ω ∘ a = j ∘ c ∧ algebraMap _ Ω ∘ b = x :=
    ⟨fun i => algebraMap (Subfield.closure (Set.range c)) _ ⟨c i, Subfield.subset_closure ⟨i, rfl⟩⟩, fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
      funext fun _ => φ.commutes _, rfl, rfl⟩
  refine ⟨φ.toRingHom ∘ b, fun P => ?_⟩
  have v := aevalIdentity_611 φ.toRingHom a b P
  have w := aevalIdentity_611 (algebraMap _ Ω) a b P
  rw [p] at v
  rw [q, u] at w
  rw [← v, ← w]
  exact (map_eq_zero φ.toRingHom).trans (map_eq_zero (algebraMap _ Ω)).symm

theorem existsValuationSubringAlgebraMap (ofRealIdentity_5 : MvPolynomialIsAlgClosedCondition) : UltrafilterFilterCondition := by
  intro φ n c h
  by_contra! z
  choose x hx using z
  obtain ⟨e, he⟩ := transitionMapImpl ((Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)) c 
    (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) ∘ fun i W => x W i)
  replace he : ∀ P : MvPolynomial ℕ ℤ, aeval (ilImpl c e) P = 0 ↔ ∀ᶠ W in hyperfilter ℕ, aeval (ilImpl c (x W)) P = 0 := fun P => by
    have u := aevalIdentity_611 (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (Pi.constRingHom ℕ ℂ ∘ c) (fun i W => x W i) P
    have v : ∀ W, aeval (ilImpl (Pi.constRingHom ℕ ℂ ∘ c) fun i W => x W i) P W = aeval (ilImpl c (x W)) P := fun W =>
      aevalIdentity_611 (Pi.evalRingHom (fun _ : ℕ => ℂ) W) (Pi.constRingHom ℕ ℂ ∘ c) (fun i W => x W i) P
    simp only [← v]
    exact ((he P).trans (Eq.congr_left u.symm)).trans (Germ.coe_eq (f := aeval (ilImpl (Pi.constRingHom ℕ ℂ ∘ c) fun i W => x W i) P) (g := 0))
  obtain ⟨w, s⟩ := h e
  obtain ⟨T, hT⟩ := ofRealIdentity_5 φ (n w)
  obtain ⟨t, m, a, b⟩ := (hT ℂ _).1 s
  obtain ⟨W, ⟨p, q⟩, l⟩ := ((((eventually_all_finset _).2 fun p m => (he p).1 (a p m)).and (Ultrafilter.eventually_not.2 (mt (he _).2 b))).and
    (Nat.hyperfilter_le_atTop (eventually_ge_atTop w))).exists
  exact hx W w l ((hT ℂ _).2 ⟨t, m, p, q⟩)

end EffectiveDefinability.SurjectiveRestrictDomainOfIsTheory
