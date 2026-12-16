import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Set

namespace Arithmetic.MilnorWood.CoversAndRothBounds

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma valuationEqExp_3 [Algebra k ℂ] {A : Subalgebra k K} (φ : MvPolynomialAevalCondition A) {s : K} (hs : s ∈ A) :
    φ.val s = (show A →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [MvPolynomialAevalCondition.val, hs]

private lemma valueEqZero_860 [Algebra k ℂ] {A : Subalgebra k K} (φ : MvPolynomialAevalCondition A) {s : K} (hs : s ∉ A) :
    φ.val s = 0 := by
  simp [MvPolynomialAevalCondition.val, hs]

private def mvPolynomialAdjoin (x : ι → K) : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) :=
  MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma mvPolynomialIdentity_508 (x : ι → K) (h : MvPolynomial ι k) :
    (mvPolynomialAdjoin x h : K) = MvPolynomial.aeval x h := by
  rw [mvPolynomialAdjoin, ← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma surjectiveInProof_42 (x : ι → K) : Function.Surjective (mvPolynomialAdjoin (k := k) x) := by
  intro y
  have hy : (y : K) ∈ (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, Subtype.ext ((mvPolynomialIdentity_508 x h).trans hh)⟩

private lemma mvPolynomialIdentity_3 [Algebra k ℂ] (x : ι → K) (φ : MvPolynomialAevalCondition (Algebra.adjoin k (range x))) (h : MvPolynomial ι k) :
    φ.val (MvPolynomial.aeval x h) = MvPolynomial.aeval (MvPolynomialAevalCondition.inlIdentity x φ) h := by
  have hm : MvPolynomial.aeval x h ∈ Algebra.adjoin k (range x) := by
    rw [← mvPolynomialIdentity_508]; exact (mvPolynomialAdjoin x h).2
  rw [valuationEqExp_3 φ hm]
  have : (⟨MvPolynomial.aeval x h, hm⟩ : Algebra.adjoin k (range x)) = mvPolynomialAdjoin x h :=
    Subtype.ext (mvPolynomialIdentity_508 x h).symm
  rw [this, mvPolynomialAdjoin, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f h) (funext fun i => (valuationEqExp_3 φ _).symm)

private lemma mvPolynomialGt_35 [Algebra k ℂ] (h : MvPolynomial ι k) :
    Continuous fun v : ι → ℂ => MvPolynomial.aeval v h := by
  have : (fun v : ι → ℂ => MvPolynomial.aeval v h) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) h) := by
    funext v; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem preMvPolynomial : SubalgebraAdjoinCondition := by
  intro k K ι _ _ _ _ A x hA
  subst hA
  classical
  let pre : K → MvPolynomial ι k := fun s =>
    if hs : s ∈ Algebra.adjoin k (range x) then (surjectiveInProof_42 (k := k) x ⟨s, hs⟩).choose else 0
  let G : (ι → ℂ) → K → ℂ := fun v s =>
    if s ∈ Algebra.adjoin k (range x) then MvPolynomial.aeval v (pre s) else 0
  have hG : Continuous G := by
    refine continuous_pi fun s => ?_
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]; exact mvPolynomialGt_35 _
    · simp only [G, hs, ite_false]; exact continuous_const
  have hEqInProof_36 : ∀ φ : MvPolynomialAevalCondition (Algebra.adjoin k (range x)), G (MvPolynomialAevalCondition.inlIdentity x φ) = fun s => φ.val s := by
    intro φ; funext s
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]
      rw [← mvPolynomialIdentity_3]
      congr 1
      have := (surjectiveInProof_42 (k := k) x ⟨s, hs⟩).choose_spec
      simp only [pre, hs, ↓reduceDIte]
      rw [← mvPolynomialIdentity_508, this]
    · simp only [G, hs, ite_false]; exact (valueEqZero_860 φ hs).symm
  have hind : Topology.IsInducing (fun φ : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) => fun s => φ.val s) :=
    ⟨rfl⟩
  have hcont : Continuous (MvPolynomialAevalCondition.inlIdentity x : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) → ι → ℂ) :=
    continuous_pi fun i => (continuous_apply (x i)).comp hind.continuous
  have hinj : Function.Injective (MvPolynomialAevalCondition.inlIdentity x : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) → ι → ℂ) := by
    intro φ ψ e
    have hvImpl := congrArg G e
    rw [hEqInProof_36, hEqInProof_36] at hvImpl
    refine AlgHom.ext fun y => ?_
    have := congrFun hvImpl y
    rwa [valuationEqExp_3 φ y.2, valuationEqExp_3 ψ y.2] at this
  have hrange : range (MvPolynomialAevalCondition.inlIdentity x : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) → ι → ℂ) =
      {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩ h hh
      rw [← mvPolynomialIdentity_3, hh, valuationEqExp_3 φ (Subalgebra.zero_mem _)]
      exact map_zero (show Algebra.adjoin k (range x) →ₐ[k] ℂ from φ)
    · intro hvImpl
      have hkerImpl : ∀ h ∈ RingHom.ker (mvPolynomialAdjoin (k := k) x), MvPolynomial.aeval v h = 0 := by
        intro h hh
        apply hvImpl
        rw [← mvPolynomialIdentity_508, RingHom.mem_ker.mp hh]; rfl
      let φ : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) :=
        (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) hkerImpl).comp
          (Ideal.quotientKerAlgEquivOfSurjective (surjectiveInProof_42 (k := k) x)).symm.toAlgHom
      refine ⟨φ, funext fun i => ?_⟩
      have hx : (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range x)) =
          mvPolynomialAdjoin x (MvPolynomial.X i) := by
        rw [mvPolynomialAdjoin, MvPolynomial.aeval_X]
      simp only [MvPolynomialAevalCondition.inlIdentity]
      rw [valuationEqExp_3 φ (Algebra.subset_adjoin ⟨i, rfl⟩), hx]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.liftₐ_apply]
      exact MvPolynomial.aeval_X v i
  have hclosed : IsClosed (range (MvPolynomialAevalCondition.inlIdentity x : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) → ι → ℂ)) := by
    rw [hrange]
    have : {v : ι → ℂ | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} =
        ⋂ h : MvPolynomial ι k, ⋂ _ : MvPolynomial.aeval x h = 0, {v | MvPolynomial.aeval v h = 0} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (mvPolynomialGt_35 h) continuous_const
  have hTopologyIsInducing : Topology.IsInducing (MvPolynomialAevalCondition.inlIdentity x : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) → ι → ℂ) :=
    Topology.IsInducing.of_comp hcont hG (by
      have : G ∘ MvPolynomialAevalCondition.inlIdentity x = fun φ : MvPolynomialAevalCondition (Algebra.adjoin k (range x)) => fun s => φ.val s :=
        funext hEqInProof_36
      rw [this]; exact hind)
  exact ⟨⟨⟨hTopologyIsInducing, hinj⟩, hclosed⟩, hrange⟩

end Arithmetic.MilnorWood.CoversAndRothBounds
