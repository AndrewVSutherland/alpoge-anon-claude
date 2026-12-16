import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces
open Matrix hiding vec
namespace ProjectiveVarieties.Hodge.hMap_72
variable {n N N' k r : ℕ} {J : Type}

theorem mvPolynomialEqAeval {G : E k → J → addSubmonoidInProof N'} {O : Set (E k)} {Z : E k → submonoidInProof_2 n} {ε : ∀ t, (Z t).M → FlipCondition N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {A c₀ c φ Q} (m : AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ A c₀ c φ Q) (t : O) {x : (Z s).M}
    (hx : x ∈ c₀.source) (h : (c₀ x, t.1) ∈ A) :
    Q (φ (c₀ x, t), t) ∈ coneImpl (G t) ∧ ε t (Φ t x) = continuousLinearMapProj (Q (φ (c₀ x, t), t)) := by
  obtain ⟨e, p, -⟩ := m.eq t _ h
  rw [c₀.left_inv hx] at e p
  obtain ⟨-, a, b, -⟩ := p.2.self_of_nhds
  rw [(c t).left_inv p.1, e] at b
  rw [e] at a
  exact ⟨a, b.symm⟩

theorem centerInvariant {G : E k → J → addSubmonoidInProof N'} {O : Set (E k)} {Z : E k → submonoidInProof_2 n} {ε : ∀ t, (Z t).M → FlipCondition N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} (hs : s ∈ O) (hΦ : Φ ⟨s, hs⟩ = Homeomorph.refl _)
    (mv : ∀ x, ∃ A c₀ c φ Q, AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ A)
    (e : ∀ t, Fin r → (Z t).M → FlipCondition N) (tr : ∀ a b : E N, matrixInProof a b ≠ 0 → trace (continuousLinearMapProj a * continuousLinearMapProj b) ≠ 0)
    (H : ∀ x ∈ coneImpl (G s), ∃ T : Fin r → E N' × E k → E N,
      (∀ i, ContinuousAt (T i) (x, s) ∧ matrixInProof (T i (x, s)) (T i (x, s)) ≠ 0) ∧ ∀ᶠ q in 𝓝 (x, s), q.2 ∈ O →
        q.1 ∈ coneImpl (G q.2) → ∀ z i, ε q.2 z = continuousLinearMapProj q.1 → e q.2 i z = continuousLinearMapProj (T i q)) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0 := by
  refine ((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => ∀ (ht : t ∈ O) i, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0) fun x _ => ?_).mono
      fun t h ht i x => h x trivial ht i
  obtain ⟨A, c₀, c, φ, Q, m, hx, hA⟩ := mv x
  obtain ⟨T, hT, ev⟩ := H _ (mvPolynomialEqAeval m ⟨s, hs⟩ hx hA).1
  have twoInProof_2 : ContinuousAt φ (c₀ x, s) := m.smooth.continuousOn.continuousAt (m.isOpen.mem_nhds hA)
  have countableAlgebraicNumbers : ContinuousAt Q (φ (c₀ x, s), s) := (m.eq ⟨s, hs⟩ _ hA).2.2.2.1.continuousAt
  have matrixInProof_11 : Tendsto (fun q : E n × E k => (Q (φ q, q.2), q.2)) (𝓝 (c₀ x, s)) (𝓝 (Q (φ (c₀ x, s), s), s)) :=
    (countableAlgebraicNumbers.tendsto.comp (twoInProof_2.tendsto.prodMk_nhds continuousAt_snd.tendsto)).prodMk_nhds continuousAt_snd.tendsto
  have mvPolynomialInProof : Tendsto (fun z : E k × (Z s).M => c₀ z.2) (𝓝 (s, x)) (𝓝 (c₀ x)) :=
    (c₀.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  have k1Impl : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    mvPolynomialInProof.prodMk_nhds continuousAt_fst.tendsto
  have k2Impl : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, s)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    mvPolynomialInProof.prodMk_nhds tendsto_const_nhds
  have ci : Continuous fun q : E N × E N => matrixInProof q.1 q.2 := by
    unfold matrixInProof
    fun_prop
  have k3 : ∀ᶠ z : E k × (Z s).M in 𝓝 (s, x), ∀ i,
      matrixInProof (T i (Q (φ (c₀ z.2, s), s), s)) (T i (Q (φ (c₀ z.2, z.1), z.1), z.1)) ≠ 0 :=
    eventually_all.2 fun i => ((ci.tendsto _).comp (((hT i).1.tendsto.comp (matrixInProof_11.comp k2Impl)).prodMk_nhds
      ((hT i).1.tendsto.comp (matrixInProof_11.comp k1Impl)))).eventually_ne (hT i).2
  filter_upwards [k3, (matrixInProof_11.comp k1Impl).eventually ev, (matrixInProof_11.comp k2Impl).eventually ev, k1Impl.eventually (m.isOpen.mem_nhds hA),
    k2Impl.eventually (m.isOpen.mem_nhds hA), continuousAt_snd.tendsto.eventually (c₀.open_source.mem_nhds hx)]
    with z a b1Impl b2Impl d1 d2 hz ht i
  obtain ⟨p1, q1Impl⟩ := mvPolynomialEqAeval m ⟨z.1, ht⟩ hz d1
  obtain ⟨p2, q2Impl⟩ := mvPolynomialEqAeval m ⟨s, hs⟩ hz d2
  rw [hΦ] at q2Impl
  have f1 : e z.1 i (Φ ⟨z.1, ht⟩ z.2) = _ := b1Impl ht p1 _ i q1Impl
  have f2 : e s i z.2 = _ := b2Impl hs p2 _ i q2Impl
  rw [f1, f2]
  exact tr _ _ (a i)

end ProjectiveVarieties.Hodge.hMap_72
