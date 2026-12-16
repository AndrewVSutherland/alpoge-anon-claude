import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExpCondition
import P.ExplicitAbelianVarieties.ThetaFunctions.MvPolynomialLeFinrank

section

open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldAlgebraicClosure_2}
  {e : algebraicClosureInProof →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (FinInProof (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g))}

theorem submoduleIdentity_227 {j : FinInProof (Fin g) →+ A}
    {φ : subgroupRingAut_3 (e '' M) →* Module.End ℤ A} (h : MatrixEndKerQuotientAddGroupData Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset algebraicClosureInProof, ∀ σ : subgroupRingAut_3 (e '' M),
      (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : ExplicitBoundsCarrier (Fin g), n • a ∈ submoduleInProof_55 _ →
        φ σ (j (explicitBounds_6 a)) = j (explicitBounds_6 a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A :=
    AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • explicitBounds_2 l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [explicitBounds_2]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (addSubgroupIff_4.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := addSubgroupIff_4.1 (addSubgroupIffSubmodule_3.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (explicitBounds_6 a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem MatrixEndKerQuotientAddGroupData.algebraicClosureDistinct [NumberField M] {j : FinInProof (Fin g) →+ A}
    {φ : subgroupRingAut_3 (e '' M) →* Module.End ℤ A}
    (h : MatrixEndKerQuotientAddGroupData Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : intermediateFieldAlgebraicClosure_2) (_ : NumberField M')
      (Φ : algebraicClosureInProof_2 M' →* AddMonoid.End (ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g))), M ≤ M' ∧
        c ≠ 0 ∧ AlgebraicClosureMatrixExpConstrData e Ω c E θ ∧
      AddMonoidEndSubmoduleQuotientAddData E θ Φ ∧ ∀ (γ : algebraicClosureInProof_2 M') (σ : subgroupRingAut_3 (e '' M)),
        (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : ExplicitBoundsCarrier (Fin g), φ σ (j (explicitBounds_6 a)) = j (explicitBounds_6 a') →
          Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.nNeAddSubgroup_3
  have k₁ := h.ker.1
  let π : ExplicitBoundsCarrier (Fin g) →+ A := j.comp (addMonoidHomMk_2 g)
  have hπ : ∀ a, π a = j (explicitBounds_6 a) := fun _ => rfl
  have isSymmInProof_35 : ∀ a b : ExplicitBoundsCarrier (Fin g), (explicitBounds (explicitBounds_6 a) (explicitBounds_6 b) : ℂ) =
    (explicitBounds_7 a b : ℚ) := fun a b => by
    simp [explicitBounds, explicitBounds_7, explicitBounds_6, dotProduct]
  have key : ∀ σ : subgroupRingAut_3 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ submoduleInProof_55 _ → φ σ (π b) = π b) →
      ∃ (U : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)) (d : ℂ), (∀ l ∈ submoduleInProof_55 _,
        U l ∈ submoduleInProof_55 _) ∧
        (∀ a, K • a ∈ submoduleInProof_55 _ → σ.1 (expInProof_6 Ω (explicitBounds_6 a)) = d * expInProof_6 Ω
          (explicitBounds_6 a)) ∧ ∀ a, n • a ∈ submoduleInProof_55 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (expInProof_6 Ω (explicitBounds_6 a)) = d * expInProof_6 Ω
            (explicitBounds_6 (U a)) ∧
            ∀ b, n • b ∈ submoduleInProof_55 _ →
              σ.1 (expInProof_3 (explicitBounds_7 a b)) = expInProof_3 (explicitBounds_7 (U a) (U b)) :=
              fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, lamSubmodule⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := submoduleMembership_43 u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ submoduleInProof_55 _ → φ σ (π a) = π (U' a) :=
      fun a ha => by
      rw [hπ, hπ, v₁, (lamSubmodule _ (addSubgroupIffSubmodule_3.2 ha)).1]
    have up : ∀ {c : ℕ} {a : ExplicitBoundsCarrier (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ submoduleInProof_55 _ →
        (n * (2 * K ^ 2)) • a ∈ submoduleInProof_55 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (lamSubmodule _ (addSubgroupIffSubmodule_3.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(lamSubmodule _ (addSubgroupIffSubmodule_3.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        castSmulEqNsmulSmulInvSmulEq h.sg K0 (fun b hb => ?_) ha]
      refine addSubgroupIffSubmodule_4.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← isSymmInProof_35, ← isSymmInProof_35, v₁, v₁]
      exact (lamSubmodule _ (addSubgroupIffSubmodule_3.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (addSubgroupIffSubmodule_3.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : subgroupRingAut_3 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := mNeSubmodule a
      obtain ⟨S, hS⟩ := submoduleIdentity_227 h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, x2Impl⟩ :=
    denseInProof_9.exists_mem_open
    (isOpen_ne_fun h.sg.isOpenUnivDifferentiableOnConst.continuousInProof
    continuous_const) (Function.ne_iff.1 h.sg.valueNeZero_35)
  obtain ⟨a₀, rfl⟩ := xIdentity_11 x1
  replace x2Impl : expInProof_6 Ω (explicitBounds_6 a₀) ≠ 0 := x2Impl
  obtain ⟨n₀, n0, hn⟩ := mNeSubmodule a₀
  choose θ hθ using fun a : ExplicitBoundsCarrier (Fin g) =>
    xMemRange_4 e (x := expInProof_6 Ω (explicitBounds_6 a) / expInProof_6 Ω
      (explicitBounds_6 a₀)) fun σ hσ => by
    obtain ⟨k, mvPolynomialInProof, hk⟩ := mNeSubmodule a
    let σ' : subgroupRingAut_3 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero mvPolynomialInProof n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have k1Impl : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have k2Impl : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 x2Impl (by rw [k2Impl, c, zero_mul])
    rw [map_div₀, k1Impl, k2Impl, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => affineMembership e (x := expInProof_3 t)
    (let _ := e.toAlgebra; (isAlgebraicExp t).tower_top algebraicClosureInProof)
  obtain ⟨S, hS⟩ := submoduleIdentity_227 h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
    ((S₀ ∪ S : Finset algebraicClosureInProof) : Set algebraicClosureInProof)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : intermediateFieldAlgebraicClosure_2) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S,
    z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset algebraicClosureInProof) : Set algebraicClosureInProof), ⟨⟩,
      le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : algebraicClosureInProof_2 M' => show ∃ σ : subgroupRingAut_3 (e '' M), ∀ z,
    σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := existsRingAut_3 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : subgroupRingAut_3 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : algebraicClosureInProof_2 M') (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_35 E θ γ.1 N U ∧
      ∀ a : ExplicitBoundsCarrier (Fin g), N • a ∈ submoduleInProof_55 _ → φ (s γ) (π a) = π (U a) :=
        fun γ N inlInr_2 => by
    obtain ⟨U, d, u₁, lamSubmodule, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 inlInr_2
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 x2Impl (by rw [lamSubmodule a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, lamSubmodule a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : algebraicClosureInProof_2 M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ submoduleInProof_55 _ →
    a' ∈ submoduleInProof_55 _) := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := mNeSubmodule a
    obtain ⟨U, u1, primrecGtUnpair⟩ := lw γ N inlInr_2
    exact ⟨U a, primrecGtUnpair a hN, u1.1 a⟩
  let α : algebraicClosureInProof_2 M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd_3 (L := submoduleInProof_55 (Fin g)) π.rangeRestrict
    (fun a ha => addSubgroupIffSubmodule_4.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : ExplicitBoundsCarrier (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, x2Impl, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ x2Impl]⟩, ⟨fun γ N inlInr_2 => (lw γ N inlInr_2).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N inlInr_2 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, hZImpl⟩ := submoduleIdentity_227 h inlInr_2
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (hZImpl _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

end

section

section
open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.MvPolynomialIdealCondition_2
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem topGt_7 {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ}
    {y : FactorialCarrier (Fin g) r → k} (h : ToNatCondition_2 ζ D ⊤ y) :
    ToNatCondition_2 (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → FactorialCarrier (Fin g) r) M,
    piFinsetIcc_3 m (e ζ) M = e (piFinsetIcc_3 m ζ M) := fun m M => by
    simp only [piFinsetIcc_3, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → FactorialCarrier (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem evalEqZero_159 (z : r ≠ 0) {D : ℕ} {y : FactorialCarrier (Fin g) r →
    ℂ} (h : ToNatCondition_2 (expInProof_3 (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (FactorialCarrier (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ siegel_2 g r,
      eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ :=
    (sumIdentity_230 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (sumIff_8 z x).1 (fun Ω s =>
      (hx (expExplicitBounds r Ω)).symm.trans (evalEqZero_72 (fun c =>
        ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ =>
    eval (c • expExplicitBounds r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem yMemSiegel (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (IsIntegralAdjoinCondition g) + 1) → FactorialCarrier (Fin g) r → ℂ,
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ siegel_2 g r,
        eval (fun j => L j ⬝ᵥ v) Q = 0) {y : FactorialCarrier (Fin g) r → ℂ}
    (p : SubmoduleCondition_32 (y · ≠ 0)) (h : ToNatCondition_2 (expInProof_3 (1 / r ^ 2)) D ⊤ y) :
      y ∈ siegel_2 g r := by
  obtain ⟨o, c, u₀, s₀⟩ := isOpenMatrix_4 (g := g)
  have im := fun u (s : u ∈ {u : IsIntegralAdjoinCondition g | IsSymmPosDefCondition (matrixInProof_394 u)}) =>
    injectiveFderiv_5 ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : IsIntegralAdjoinCondition g | IsSymmPosDefCondition (matrixInProof_394 u)},
    frameInProof_15 r u ∈ siegel_2 g r := fun u s => frameEqSiegel ▸ ⟨u, s, rfl⟩
  obtain ⟨I, idealValuationSubring, hI⟩ :=
    isPrimeIffEval_2 o c ⟨u₀, s₀⟩ (analyticOnNhdFrame (r := r))
  obtain ⟨w, hw⟩ :=
    nhdsEqZero (analyticOnNhdFrame u₀ s₀) (im u₀ s₀)
  have a := evalEqZero_73 idealValuationSubring D₁ (X ∘ w) (fun Q q =>
    hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [evalIdentity_99]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k =>
        evalEqZero_159 z h k (by
        rw [← frameEqSiegel]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using submoduleConditionDistinct ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine pMemCone d z ?_ p
  rw [← frameEqSiegel]
  refine vMemClosure o c analyticOnNhdFrame im (fun t => ?_) (x := ∏ i,
    X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, frameInProof_15] using b₂
  · rw [frameEqSiegel] at k ⊢
    refine pMemCone d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem submoduleConditionNeZero {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (s : IsSymmPosDefCondition Ω) :
    SubmoduleCondition_32 fun b : FactorialCarrier (Fin g) r =>
      expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 b)) ≠ 0 :=
        submoduleConditionDistinct ((by norm_num : 2 ∣ 8).trans d) z s

theorem existsComputableExp_2 :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = expInProof_3 (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : FactorialCarrier (Fin g) r → k,
      SubmoduleCondition_32 (y · ≠ 0) →
      ToNatCondition_2 ζ (D (g + r)) ⊤ y → MatrixCondition_58 e y := by
  obtain ⟨A, isAdicCompleteIdeal_2, hA⟩ := mvPolynomialLeFinrank_2
  obtain ⟨B, cBImpl, hB⟩ := NumberFieldFinrankCondition_5.existsRecMonotone_2 isAdicCompleteIdeal_2
  have q := NumberFieldFinrankCondition_5.nGt.mul NumberFieldFinrankCondition_5.nGt
  refine ⟨_, ((q.add (NumberFieldFinrankCondition_5.kGt_2 2)).mul
    (((cBImpl.computableInProof_45.mul (q.add (NumberFieldFinrankCondition_5.kGt_2 3))).pow
    (q.add (NumberFieldFinrankCondition_5.kGt_2 1))).add
    (NumberFieldFinrankCondition_5.kGt_2 1))).1, fun g r k _ e ζ commuteInProof_58 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ :=
    yMemSiegel d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ :=
      qNeTotalDegree_3 (fun u : siegel_2 g r => u.1) (hA g r ((by
        norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (IsIntegralAdjoinCondition g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod,
        Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (commuteInProof_58 ▸ topGt_7 e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, expExplicitBounds]

end ExplicitBounds.ThetaFunctions.CompletionCondition.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
section

theorem sumEqZero_9 {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I →
    k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end

theorem existsComputableExp :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = expInProof_3 (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : FactorialCarrier (Fin g) r → k,
      SubmoduleCondition_32 (y · ≠ 0) →
      ToNatCondition_2 ζ (D (g + r)) ⊤ y → MatrixCondition_58 e y :=
        Cone.existsComputableExp_2

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

end
