import P.MixedShimuraVarieties.LieAlgebraLifts.TraceEndInlInjective

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.hMap_35
open SiegelModularVarieties OptimalSubvarieties.C Filter Topology MvPolynomial Matrix
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (f : MvPolynomialSubringCondition_2) {𝒯 : Finset (Finset (toLexInProof g M))} (b : OffMonoBaseVarTData g r M 𝒯) {𝔩 : Lie (g + r)} {T : Pt (g + r)}
include f in
theorem prodLeNorm {D Φ Ξ} (h : LieMinpolyIdentityIsOpenData 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w u =>
  analyticAtGtMatrix f.hB1 (fun i j => h.analyticAtGtPolynomial i j w u) (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1 M
include f b in
theorem imm {D Φ Ξ} (h : LieMinpolyIdentityIsOpenData 𝔩 T D Φ Ξ) : ∀ w ∈ D, ∀ c, co M (Φ w) c ≠ 0 →
    Function.Injective (fderiv ℂ (fun w => totalDegreeEqAeval (co M) c (Φ w)) w) := fun w z c h0 => by
  have mem : ∀ w ∈ D, Φ w ∈ detEqUniv g r := fun w u => (h.op.2.2.2.2.le ⟨w, u, rfl⟩).1
  have analyticAtGtPolynomial := prodLeNorm (M := M) f h w z
  refine (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan w z).1 y ?_
  have L : HasDerivAt (fun t : ℂ => w + t • y) y 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add w
  have e0 : w = w + (0 : ℂ) • y := by simp
  have ev := (show Tendsto (fun t : ℂ => w + t • y) (𝓝 0) (𝓝 w) by simpa using L.continuousAt.tendsto).eventually
    (Eventually.and (h.op.1.mem_nhds z) ((analyticAtGtPolynomial c).continuousAt.eventually_ne h0))
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.analyticAtGtPolynomial i j w z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  have d2 := (differentiableAt_pi.2 fun i => ((analyticAtGtPolynomial i).div (analyticAtGtPolynomial c) h0).differentiableAt :
    DifferentiableAt ℂ (fun w => totalDegreeEqAeval (co M) c (Φ w)) w).hasFDerivAt.comp_hasDerivAt_of_eq 0 L e0
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) w y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (w + t • y)) i) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) i) 0) 0 := fun i => by
    have u : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm (Φ w)) :=
      (((f.hB1 g r).1 _ (mem w z)).2.2.1 _).differentiableAt
    have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm (Φ w) + t • Δ) Δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm (Φ w))
    exact (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, ← e0]; rfl)).congr_deriv
      (u.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine b.imm _ (mem w z) (Matrix.of Δ) (deriv (fun t : ℂ => co M (Φ w + t • Matrix.of Δ) c) 0 / co M (Φ w) c) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t u => (mem _ u.1).1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c)).congr_of_eventuallyEq (ev.mono fun t u => (div_mul_cancel₀ _ u.2).symm))]
    simp only [Function.comp, ← e0, totalDegreeEqAeval, Pi.zero_apply]
    ring
include G l b in
theorem existsValuationSubringAlgebraMap (n : SubSubmoduleCondition 𝔩 T) (submoduleInProof_37 : ∀ {K}, K ⊆ detEqUniv g r → IsCompact K → {Z | (∃ γ, baseVarInProof γ ∧ Z = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite)
    {x c} (m : x ∈ detEqUniv g r) (h0 : co M x c ≠ 0) : ∃ K ⊆ detEqUniv g r ∩ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔩 T), IsCompact K ∧
    ∀ᶠ u in 𝓝 (totalDegreeEqAeval (co M) c x), ∀ z ∈ submoduleSubmodule 𝔩 T, co M z c ≠ 0 → totalDegreeEqAeval (co M) c z = u → ∃ p ∈ K, IdealIndRenameBindData (co M p) (co M z) := by
  obtain ⟨⟨U, hU, xU⟩, sigInProof⟩ := b.off x m
  choose cc hc using sigInProof
  have o : ∀ i, co M x i ≠ 0 → ∀ᶠ u in 𝓝 (totalDegreeEqAeval (co M) c x), u i ≠ 0 := fun i h =>
    (continuous_apply i).continuousAt.eventually_ne (div_ne_zero h h0)
  obtain ⟨K, K1, K2, subgroupInProof_7⟩ := local_compact_nhds (((eventually_all_finset U).2 fun i h => o _ (Finset.prod_ne_zero_iff.1 xU i h)).and
    (eventually_all.2 fun i => o _ (hc i)))
  obtain ⟨K', s1, s2, s3Impl⟩ := b.proper K subgroupInProof_7 fun y h => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 (K2 h).1⟩, fun o => ⟨_, (K2 h).2 o⟩⟩
  refine ⟨⋃ Z ∈ {Z | (∃ γ ∈ subgroupInProof_5 g r M, Z = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 T) ∧ (Z ∩ K').Nonempty}, K' ∩ closure Z, Set.iUnion₂_subset ?_,
    Set.Finite.isCompact_biUnion ((submoduleInProof_37 s1 s2).subset fun _ h => ⟨h.1.imp fun _ u => ⟨baseVarInProof_2 l u.1, u.2⟩, h.2⟩) fun _ _ =>
      s2.inter_right isClosed_closure, Eventually.mono K1 ?_⟩
  · rintro _ ⟨⟨γ, u, rfl⟩, -⟩ y ⟨y1Impl, y2⟩
    obtain ⟨𝔪, e⟩ := existsDerivation G γ 𝔩
    have t := (traceDivisibility G l (baseVarInProof_2 l u) e).2.2 T n.1
    obtain ⟨z, z1Impl, z2Impl⟩ := t.2.2.1.ge ((l.extInProof_12 g r _ _ (t.1 n)).2.2.1 y (s1 y1Impl) (t.2.2.1 ▸ y2))
    exact ⟨s1 y1Impl, γ, u, z, z1Impl, z2Impl.symm⟩
  rintro _ h z hz - rfl
  obtain ⟨γ, u, p, hp, rfl⟩ := s3Impl z hz.1 (co M z c)⁻¹ (Set.mem_of_eq_of_mem (funext fun i => (div_eq_inv_mul _ _).symm) h)
  have : p ∈ arithmeticActionImpl γ⁻¹.1 '' submoduleSubmodule 𝔩 T := ⟨_, hz, arithmeticActionIdentity_2 G l (baseVarInProof_2 l u) (s1 hp)⟩
  exact ⟨p, Set.mem_biUnion ⟨⟨_, inv_mem u, rfl⟩, p, this, hp⟩ ⟨hp, subset_closure this⟩, ((b.mem γ).1 u).2 p (s1 hp)⟩
theorem ringHomBound {A κ : Type} (θ : A → κ → ℂ) (x : κ → ℂ) {P : MvPolynomial (κ × κ) ℂ} {k} (h : P.IsHomogeneous k) :
    (fun y => eval (fun k => θ y k.1 * x k.2) P) ∈ isHomogeneousIdentity θ :=
  ⟨_, _, h.aeval (fun k => X k.1 * C (x k.2)) fun k => (isHomogeneous_X ℂ k.1).mul (isHomogeneous_C _ _), fun _ => trivial,
    funext fun y => RingHom.congr_fun (g := (eval (θ y)).comp (aeval fun k : κ × κ => X k.1 * C (x k.2) : _ →ₐ[ℂ] _).toRingHom)
      (ringHom_ext (by simp) (by simp)) P⟩
include l f in
theorem evalEqFderiv (g : ℕ) : PrimesPminLogPminData fun M => ∀ r (𝔩 : Lie (g + r)) T, SubSubmoduleCondition 𝔩 T → ∃ s, ∀ z ∈ detEqUniv g r,
    (∀ f ∈ isHomogeneousIdentity (co M), (∀ y ∈ submoduleSubmodule 𝔩 T, f y = 0) → f z = 0) → ∃ δ : submoduleAddSubmonoid (g + r), (SubSubmoduleCondition 𝔩 (arithmeticActionImpl δ.1 s) ∧ minpolyIdentity 𝔩 (arithmeticActionImpl δ.1 s) = minpolyIdentity 𝔩 T) ∧
      ∃ γ ∈ subgroupInProof_5 g r M, arithmeticActionImpl γ.1 z ∈ submoduleSubmodule 𝔩 (arithmeticActionImpl δ.1 s) := PrimesPminLogPminData.mono (f.conjInProof_33 g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.extInProof_3 g r).2.1
  have m := (q T n.1).1.normalizerInProof l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : detNeAlgebraMap g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.hSLImpl g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, q1Impl, q2Impl⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, c3Impl⟩ := (q2Impl z hz s s2.1).1 fun P hP => (q1Impl P hP).2.elim fun k hk =>
    h _ (ringHomBound (co M) (co M s) hk) fun y hy => (q2Impl y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [arithmeticActionEqEval, arithmeticActionEqEval]
      exact ⟨m.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le T hy), s2, ((l.extInProof_12 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.extInProof_12 g r 𝔩 _ ((((l.extInProof_3 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.subDepLeU l).trans inf_le_right))).2.1 _ c3Impl
  have e := (l.conjInProof_7 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 c3Impl c2).2.1
  rw [s2.minpolyIdentityIdentity l c2, m.minpolyIdentityIdentity l c1, ← (l.conjInProof_7 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (yMemSubmoduleSubmodule 𝔩 c1.1)⟩
end OptimalSubvarieties.hMap_35
