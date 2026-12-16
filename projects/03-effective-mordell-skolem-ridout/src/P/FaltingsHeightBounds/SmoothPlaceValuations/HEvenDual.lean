module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Filter Dual

variable {F E Ω Ω' : Type} [Field F] [Field E] [Field Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E]
  [Algebra AlgebraicClosureCarrier Ω] [Algebra AlgebraicClosureCarrier Ω']

private theorem valueEqZero_1269 {a : F →ₐ[AlgebraicClosureCarrier] Ω} {b : E →ₐ[AlgebraicClosureCarrier] Ω} : LetIToAlgebraCondition a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent AlgebraicClosureCarrier x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

private theorem mapToLinearMap {F' E' : Type} [Field F'] [Field E'] [Algebra AlgebraicClosureCarrier F'] [Algebra AlgebraicClosureCarrier E']
    {a : F →ₐ[AlgebraicClosureCarrier] Ω} {b : E →ₐ[AlgebraicClosureCarrier] Ω} (h : LetIToAlgebraCondition a b) (k : F' →ₐ[AlgebraicClosureCarrier] F) (k' : E' →ₐ[AlgebraicClosureCarrier] E) :
    LetIToAlgebraCondition (a.comp k) (b.comp k') := by
  refine valueEqZero_1269.2 fun n x hx y e i => ?_
  have := valueEqZero_1269.1 h n (k ∘ x) (hx.map' k.toLinearMap (LinearMap.ker_eq_bot.2 k.injective)) (k' ∘ y)
    (by simpa using e) i
  simpa using this

private theorem arithmeticAbelianHeights_236 {a : F →ₐ[AlgebraicClosureCarrier] Ω} {b : E →ₐ[AlgebraicClosureCarrier] Ω} (l : Ω →ₐ[AlgebraicClosureCarrier] Ω')
    (h : LetIToAlgebraCondition (l.comp a) (l.comp b)) : LetIToAlgebraCondition a b :=
  valueEqZero_1269.2 fun n x hx y e => valueEqZero_1269.1 h n x hx y (by simpa using congrArg l e)

private theorem functionFieldDim [Algebra AlgebraicClosureCarrier ℂ] {ev : Bool → E →ₐ[AlgebraicClosureCarrier] ℂ}
    (h : LinearIndependentAdjoinCondition (E := fun _ => E) ev) : LetIToAlgebraCondition (ev false) (ev true) := by
  refine valueEqZero_1269.2 fun n x hx y e i => ?_
  have mem : ∀ c, ev true c ∈ IntermediateField.adjoin AlgebraicClosureCarrier (⋃ (j' : Bool) (_ : j' ≠ false), Set.range (ev j')) :=
    fun c => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨true, by decide, c, rfl⟩)
  have h0 := Fintype.linearIndependent_iff.1 (h false n x hx) (fun i => ⟨ev true (y i), mem _⟩)
    (by simpa [Algebra.smul_def] using e) i
  have h1 : ev true (y i) = 0 := congrArg Subtype.val h0
  simpa using h1

private theorem bEqC_4 {K L : Type} [Field K] [Field L] [Algebra K L] {a : K →+* AlgebraicClosureCarrier} {ψ : L →+* F}
    (h : IsCompositumAlgebraMapCondition a ψ) {b c : F →ₐ[AlgebraicClosureCarrier] Ω} (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

private theorem topIdentity_76 [Algebra AlgebraicClosureCarrier ℂ] (S : Set ℂ) :
    IntermediateField.adjoin AlgebraicClosureCarrier (((↑) : IntermediateField.adjoin AlgebraicClosureCarrier S → ℂ) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin AlgebraicClosureCarrier S)
  have himgImpl : ((↑) : IntermediateField.adjoin AlgebraicClosureCarrier S → ℂ) '' (((↑) : IntermediateField.adjoin AlgebraicClosureCarrier S → ℂ) ⁻¹' S) =
      S := by
    ext c
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hc
      exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, himgImpl]

private def mvPolynomialDvdAeval (g : ℕ) : (Bool → Fin g → ℂ) ≃ₜ (Bool → Fin g → ℂ) where
  toFun v b := bif b then v true else v false + v true
  invFun v b := bif b then v true else v false - v true
  left_inv v := funext fun b => by cases b <;> simp
  right_inv v := funext fun b => by cases b <;> simp
  continuous_toFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).add (continuous_apply true)
    · exact continuous_apply true
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).sub (continuous_apply true)
    · exact continuous_apply true

attribute [local irreducible] AdditiveToMulCondition AbelianVariety.pointsInProof in
public theorem hEvenDual_2 : FilterConditionFreeRingCondition_5 := by
  intro hF primeInProof_32 hPL hSqImpl _ g M hM τ hEven hAlg E _ _ x hx K F _ _ _ _ A a u ψ j hg hB
  have schemeInProof_20 := hF.dualInProof_31
  obtain ⟨hEcImpl, logSc⟩ := hF.specIdentity g M hM τ hEven hAlg E x hx
  haveI : Countable E := hEcImpl
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have hclImpl := hB.closure
  have up : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (b : F →ₐ[AlgebraicClosureCarrier] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap AlgebraicClosureCarrier Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, hclImpl.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (l : Ω →ₐ[AlgebraicClosureCarrier] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap AlgebraicClosureCarrier Ω).comp a) = (algebraMap AlgebraicClosureCarrier Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt hptImpl uniq using fun (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (b : F →ₐ[AlgebraicClosureCarrier] Ω) => (hPL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (l : Ω →ₐ[AlgebraicClosureCarrier] Ω')
      (b : F →ₐ[AlgebraicClosureCarrier] Ω), A.pointsInProof (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hPL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (hptImpl _ b))
  have inj : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (l : Ω →ₐ[AlgebraicClosureCarrier] Ω'),
      Function.Injective (A.pointsInProof (l : Ω →+* Ω') (base l)) := fun l => ((hPL K _ A _).2.2.2 _ _ _ (base l)).1
  have hBIdentity : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (b c : F →ₐ[AlgebraicClosureCarrier] Ω), pt Ω b = pt Ω c → b = c :=
    fun b c e => bEqC_4 hclImpl (((hPL K _ A _).2.1 _ _ (hptImpl _ c)).2 _ (by have := hptImpl _ b; rwa [e] at this))
  have val : ∀ z (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → u z = pt ℂ (ev.comp j) := fun z ev hvImpl =>
    uniq _ _ _ (hB.point z ev hvImpl)
  have hRenaming : ∀ (σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ) (b : F →ₐ[AlgebraicClosureCarrier] ℂ), (∀ y, σ (b y) = b y) →
      A.pointsInProof ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ)) (pt ℂ b) = pt ℂ b := fun σ b h => by
    rw [map, show (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp b = b from AlgHom.ext h]
  have hResidualMapEq : ∀ (σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ) (b : F →ₐ[AlgebraicClosureCarrier] ℂ),
      A.pointsInProof ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ)) (pt ℂ b) = pt ℂ b →
        ∀ y, σ (b y) = b y := fun σ b h y => by
    rw [map] at h
    exact DFunLike.congr_fun (hBIdentity _ _ h) y
  have hValuationBound : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[AlgebraicClosureCarrier] ℂ, ExpCondition_5 τ x z ev := by
    rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
    exact Filter.eventually_map.2 ((logSc Unit).mono fun z ⟨ev, hvImpl, _⟩ => ⟨ev (), hvImpl ()⟩)
  refine ⟨?_, ?_⟩
  ·
    have hsizeInProof_3 : ∀ᶠ z in residual (Bool → Fin g → ℂ), ∃ ev : Bool → E →ₐ[AlgebraicClosureCarrier] ℂ,
        (∀ b, ExpCondition_5 τ x (mvPolynomialDvdAeval g z b) (ev b)) ∧ LinearIndependentAdjoinCondition (E := fun _ => E) ev := by
      have h := logSc Bool
      rw [← (mvPolynomialDvdAeval g).residual_map_eq] at h
      exact Filter.eventually_map.1 h
    obtain ⟨z, ⟨ev, hvImpl, hi⟩, ⟨evalEqZero_5, hv', hi'⟩⟩ := (dense_of_mem_residual ((logSc Bool).and hsizeInProof_3)).nonempty
    have logHeightLeFinrank : evalEqZero_5 true = ev true :=
      (hF.dualInProof_4 g M hM τ hEven hAlg E x hx (z true) (ev true) (hvImpl true)).1 _ (hv' true)
    set e₁ : F →ₐ[AlgebraicClosureCarrier] ℂ := (ev false).comp j
    set e₂ : F →ₐ[AlgebraicClosureCarrier] ℂ := (ev true).comp j
    set e₃ : F →ₐ[AlgebraicClosureCarrier] ℂ := (evalEqZero_5 false).comp j
    have d₁₂ : LetIToAlgebraCondition e₁ e₂ := mapToLinearMap (functionFieldDim hi) j j
    have d₃₂ : LetIToAlgebraCondition e₃ e₂ := by
      have := mapToLinearMap (functionFieldDim hi') j j
      rwa [logHeightLeFinrank] at this
    have u₁ : u (z false) = pt ℂ e₁ := val _ _ (hvImpl false)
    have lamSubmodule : u (z true) = pt ℂ e₂ := val _ _ (hvImpl true)
    have u₃ : u (z false + z true) = pt ℂ e₃ := val _ _ (hv' false)
    set S : Set ℂ := Set.range e₁ ∪ Set.range e₂
    set Φ : IntermediateField AlgebraicClosureCarrier ℂ := IntermediateField.adjoin AlgebraicClosureCarrier S
    have m₁ : ∀ y, e₁ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
    have m₂ : ∀ y, e₂ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩)
    haveI : Countable Φ := by
      haveI : Countable AlgebraicClosureCarrier := Cardinal.mk_le_aleph0_iff.1
        ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicClosureCarrier).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
      haveI : Countable S := ((Set.countable_range e₁).union (Set.countable_range e₂)).to_subtype
      exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le AlgebraicClosureCarrier S).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have m₃ : ∀ y, e₃ y ∈ Φ := fun y => by
      obtain ⟨φ, hφ⟩ := (schemeInProof_20 Φ Φ.val).1 (e₃ y) fun σ hσ => by
        have f₁ := hRenaming σ e₁ fun y => hσ ⟨_, m₁ y⟩
        have f₂ := hRenaming σ e₂ fun y => hσ ⟨_, m₂ y⟩
        rw [← u₁] at f₁
        rw [← lamSubmodule] at f₂
        have f₃ : A.pointsInProof ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ)) (pt ℂ e₃) = pt ℂ e₃ := by
          rw [← u₃, map_add, map_add, f₁, f₂]
        exact hResidualMapEq σ e₃ f₃ y
      rw [← hφ]
      exact φ.2
    let i₁ : F →ₐ[AlgebraicClosureCarrier] Φ := e₁.codRestrict Φ.toSubalgebra m₁
    let i₂ : F →ₐ[AlgebraicClosureCarrier] Φ := e₂.codRestrict Φ.toSubalgebra m₂
    let μ : F →ₐ[AlgebraicClosureCarrier] Φ := e₃.codRestrict Φ.toSubalgebra m₃
    have c₁ : Φ.val.comp i₁ = e₁ := AlgHom.ext fun _ => rfl
    have c₂ : Φ.val.comp i₂ = e₂ := AlgHom.ext fun _ => rfl
    have c₃ : Φ.val.comp μ = e₃ := AlgHom.ext fun _ => rfl
    have top : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range i₁ ∪ Set.range i₂) = ⊤ := by
      refine eq_top_iff.2 ((topIdentity_76 S).symm.le.trans (IntermediateField.adjoin.mono _ _ _ ?_))
      rintro φ (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨y, Subtype.ext hy⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    have fderivInProof_4 : LetIToAlgebraCondition i₁ i₂ := arithmeticAbelianHeights_236 Φ.val (by rw [c₁, c₂]; exact d₁₂)
    have hprodImpl : IsCompositumAlgebraMapCondition_2 i₁ i₂ := (((primeInProof_32 F F).2 Φ i₁ i₂).2.1).2 ⟨fderivInProof_4, top⟩
    have hExpEqBy_16 : LetIToAlgebraCondition μ i₂ := arithmeticAbelianHeights_236 Φ.val (by rw [c₃, c₂]; exact d₃₂)
    have hsum : pt Φ i₁ + pt Φ i₂ = pt Φ μ := inj Φ.val (by
      rw [map_add, map, map, map, c₁, c₂, c₃, ← u₁, ← lamSubmodule, ← u₃, map_add])
    obtain ⟨Ψ, _, _, k₁, k₂, φ', x', hk, hsr⟩ := hSqImpl g M hM τ hEven hAlg E x hx hg
    obtain ⟨b⟩ := hB.back
    have derivationMvPolynomial : LetIToAlgebraCondition k₁ k₂ := ((((primeInProof_32 E E).2 Ψ k₁ k₂).2.1).1 hk).1
    obtain ⟨l, -, -⟩ := ((primeInProof_32 E E).2 Φ (i₁.comp b) (i₂.comp b)).2.2 Ψ k₁ k₂ hk (mapToLinearMap fderivInProof_4 b b)
    obtain ⟨l', -, -⟩ := ((primeInProof_32 F F).2 Ψ (k₁.comp j) (k₂.comp j)).2.2 Φ i₁ i₂ hprodImpl (mapToLinearMap derivationMvPolynomial j j)
    refine ⟨Φ, inferInstance, inferInstance, i₁, i₂, μ, pt Φ i₁, pt Φ i₂, l φ', l ∘ x', hprodImpl, hExpEqBy_16, hptImpl Φ i₁,
      hptImpl Φ i₂, ?_, hF.dualInProof_21 Ψ Φ l l' (g + g) φ' x' hsr⟩
    rw [hsum]
    exact hptImpl Φ μ
  ·
    have hByIdentity_431 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[AlgebraicClosureCarrier] ℂ, ExpCondition_5 τ x (-z) ev := by
      have h := hValuationBound
      rw [← (Homeomorph.neg (Fin g → ℂ)).residual_map_eq] at h
      exact (Filter.eventually_map.1 h).mono fun z hz => hz
    obtain ⟨z, ⟨hMap_296, hv₁⟩, ⟨hMap_303, hv₂⟩⟩ := (dense_of_mem_residual (hValuationBound.and hByIdentity_431)).nonempty
    set e : F →ₐ[AlgebraicClosureCarrier] ℂ := hMap_296.comp j
    set e' : F →ₐ[AlgebraicClosureCarrier] ℂ := hMap_303.comp j
    have hu₁ : u z = pt ℂ e := val _ _ hv₁
    have hu₂ : u (-z) = pt ℂ e' := val _ _ hv₂
    have hinj : Function.Injective e := (e : F →+* ℂ).injective
    have hrange : ∀ y, e' y ∈ e.range := fun y => (AlgHom.mem_range e).2 ((schemeInProof_20 F e).1 (e' y) fun σ hσ => by
      have h1 := hRenaming σ e hσ
      rw [← hu₁] at h1
      have h2 : A.pointsInProof ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ)) (pt ℂ e') = pt ℂ e' := by
        rw [← hu₂, map_neg, map_neg, h1]
      exact hResidualMapEq σ e' h2 y)
    let ι : F →ₐ[AlgebraicClosureCarrier] F := (AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp (e'.codRestrict e.range hrange)
    have hι : e.comp ι = e' := AlgHom.ext fun y => by
      rw [AlgHom.comp_apply, ← AlgEquiv.ofInjective_apply e hinj (ι y)]
      show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨e' y, hrange y⟩) : ℂ) = e' y
      rw [AlgEquiv.apply_symm_apply]
    have hneg : pt F ι = -pt F (AlgHom.id AlgebraicClosureCarrier F) := inj e (by
      rw [map, map_neg, map, hι, AlgHom.comp_id, ← hu₁, ← hu₂, map_neg])
    refine ⟨ι, pt F (AlgHom.id AlgebraicClosureCarrier F), hptImpl F (AlgHom.id AlgebraicClosureCarrier F), ?_⟩
    rw [← hneg]
    exact hptImpl F ι

end Arithmetic.AbelianHeights.SmoothPlaces
