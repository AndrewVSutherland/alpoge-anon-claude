import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces
namespace ProjectiveVarieties.Hodge.hMap_73
variable {n N k : ℕ} {J : Type}

theorem aevalNeIdeal {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (t v : F) : HasDerivAt (fun s : ℂ => t + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t

theorem aevalEqAlgebraMap {G : E k → J → addSubmonoidInProof N} {Ω D O l L} {P : E n × E k → E N} (g : InrInlCondition_4 G Ω D O l L P) {z : E n} {y : E k}
    (hz : z ∈ D) (hy : y ∈ O) (u : E n) (v : E k) :
    HasDerivAt (fun s : ℂ => P (z + s • u, y + s • v)) (fderiv ℂ P (z, y) (u, v)) 0 ∧
      ∀ᶠ s : ℂ in 𝓝 0, y + s • v ∈ O ∧ P (z + s • u, y + s • v) ∈ coneImpl (G (y + s • v)) := by
  refine ⟨(g.analyticAtGtPolynomial (z, y) ⟨hz, hy⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((aevalNeIdeal z u).prodMk (aevalNeIdeal y v))
    (by simp), ?_⟩
  filter_upwards [(aevalNeIdeal z u).continuousAt.eventually_mem (g.opensImpl.2.1.mem_nhds (by simpa using hz)),
    (aevalNeIdeal y v).continuousAt.eventually_mem (g.opensImpl.2.2.mem_nhds (by simpa using hy))] with s a b
  exact ⟨b, (g.mem _ a _ b).1.1⟩

theorem left {P : E n × E k → E N} {z : E n} {y : E k} (h : DifferentiableAt ℂ P (z, y)) (u : E n) :
    fderiv ℂ (fun z' => P (z', y)) z u = fderiv ℂ P (z, y) (u, 0) :=
  DFunLike.congr_fun (HasFDerivAt.comp (g := P) (f := fun z' => (z', y)) z h.hasFDerivAt (hasFDerivAt_prodMk_left z y)).fderiv u

theorem evalIdentity_35 {G : E k → J → addSubmonoidInProof N} {Ω D O l L} {P : E n × E k → E N} (g : InrInlCondition_4 G Ω D O l L P) {x : E N} {y : E k}
    (hx : x ∈ coneImpl (G y)) (mvPowerSeriesPderiv : x ∈ Ω) (hl : matrixInProof l x = 1) (hy : y ∈ O) {v : E k} {c : J → ℂ}
    (sc : ∀ t ∈ O, ∀ z ∈ coneImpl (G t), ∀ a : ℂ, a ≠ 0 → a • z ∈ coneImpl (G t))
    (bkImpl : ∀ (γ : ℂ → E N) ν, HasDerivAt γ ν 0 → γ 0 = x → (∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ coneImpl (G (y + t • v))) →
      ∀ j, instLogDetMax (G y) x ν j + c j = 0) {ν : E N} (h : ∀ j, instLogDetMax (G y) x ν j + c j = 0) :
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ coneImpl (G (y + t • v)) := by
  obtain ⟨hz, e⟩ := g.gEqInl y hy x ⟨hx, mvPowerSeriesPderiv⟩ hl
  obtain ⟨d0, c0⟩ := aevalEqAlgebraMap g hz hy 0 v
  have h0 := bkImpl _ _ d0 (by simpa using e) (c0.mono fun _ a => a.2)
  have h1 : instLogDetMax (G y) (P (L x, y)) (ν - fderiv ℂ P (L x, y) (0, v)) = 0 := by
    rw [e]
    funext j
    have a := h j
    have b := h0 j
    simp only [instLogDetMax, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at a b ⊢
    linear_combination a - b
  obtain ⟨a, u, e1⟩ := ((g.mem _ hz _ hy).2.2.2 _).1 h1
  rw [left (g.analyticAtGtPolynomial _ ⟨hz, hy⟩).differentiableAt] at e1
  obtain ⟨d1, c1⟩ := aevalEqAlgebraMap g hz hy u v
  have d2 := aevalNeIdeal (1 : ℂ) a
  refine ⟨fun s => (1 + s • a) • P (L x + s • u, y + s • v), ?_, by simpa using e, ?_⟩
  · convert d2.fun_smul d1 using 1
    have e2 : ((u, v) : E n × E k) = (u, 0) + (0, v) := by simp
    rw [e2, map_add, eq_add_of_sub_eq e1]
    simp only [zero_smul, add_zero, one_smul]
    abel
  · filter_upwards [c1, d2.continuousAt.eventually_ne (y := 0) (by simp)] with s p q
    exact sc _ p.1 _ p.2 _ q

end ProjectiveVarieties.Hodge.hMap_73
