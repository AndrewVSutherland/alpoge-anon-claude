import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds.CompEquivPosIffTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set MvPowerSeries
variable {k K σ σ' ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  {z : σ → K} {D : σ → Derivation k K K} {z' : σ' → K} {D' : σ' → Derivation k K K} {m : ℕ} {g : K}

theorem iffRelativeInequalityAt : g ∈ ratFuncSubmodule D m ↔ ∀ O, KillKillData k O → BoundedByJacobianPower D O m g 1 := submoduleIff_5
theorem evalIdentity_287 (D : σ → Derivation k K K) (e : σ' ≃ σ) (u : σ → K) : evalInProof (D ∘ e) (u ∘ e) = evalInProof D u :=
  Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))
theorem relativeInequalityAtIff (D : σ → Derivation k K K) (e : σ' ≃ σ) {O : ValuationSubring K} {γ : O.ValueGroup} :
    BoundedByJacobianPower (D ∘ e) O m g γ ↔ BoundedByJacobianPower D O m g γ :=
  ⟨fun ⟨u, p, q⟩ => ⟨u ∘ e.symm, fun _ => p _, by
      have : (u ∘ e.symm) ∘ e = u := funext fun i => congrArg u (e.symm_apply_apply i)
      rwa [← evalIdentity_287 D e, this]⟩,
    fun ⟨u, p, q⟩ => ⟨u ∘ e, fun _ => p _, by rwa [evalIdentity_287]⟩⟩
theorem subringInProof_97 (h : subringInProof_4 z D) (e : σ' ≃ σ) : subringInProof_4 (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun a b => (h.dual (e a) (e b)).trans (by simp)⟩
theorem cardinalCardinalMkEqTrdegEquiv {α β : Type} {x : α → K} {y : β → K} (a : IsTranscendenceBasis k x) (b : IsTranscendenceBasis k y) :
    Nonempty (α ≃ β) := Cardinal.eq.1 (a.cardinalMk_eq_trdeg.trans b.cardinalMk_eq_trdeg.symm)
theorem isAlgebraicInProof_55 {S T : IntermediateField k K} (h : S ≤ T) (a : Algebra.IsAlgebraic S K) : Algebra.IsAlgebraic T K := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower S T K := .of_algebraMap_eq' rfl
  exact Algebra.IsAlgebraic.tower_top (K := S) T
theorem mulIff_42 {x : ι → K} : TwoFamGenSymData D m (fun O => (ht x O)⁻¹) g ↔ g ∈ ratFuncSubmodule D m ∧ ∀ i, x i * g ∈ ratFuncSubmodule D m := by
  simp only [iffRelativeInequalityAt]
  refine ⟨fun h => ⟨fun O o => (h O o).mono (inv_le_one_of_one_le₀ (oneBound_2 _ _)), fun i O o => (h O o).smul
    ((mul_inv_le_iff₀ (valuePos_14 _ _)).2 (by rw [one_mul]; exact heightBound x O i))⟩, fun h O o => ?_⟩
  obtain ⟨β, hβ, b0Impl, e⟩ := valuationDistinct x O
  have a : BoundedByJacobianPower D O m (β * g) 1 := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [one_mul]; exact h.1 O o
    · exact h.2 i O o
  have := a.smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [map_inv₀, e, mul_one])
  rwa [inv_mul_cancel_left₀ b0Impl] at this
theorem equivFinRangeSubsetIffMem {F : Type} [Field F] [Algebra k F] [Algebra F K] (τ : F →ₐ[k] MvPowerSeries σ F) {U : Set K} (u : ι → K)
    (c : ι → F) (h : range u ⊆ U) : freeAlgebraLePow τ u c ∈ mvPowerSeries_2 τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (range_comp_subset_range _ _).trans h,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem condEqMonomial (τ : K →ₐ[k] MvPowerSeries σ K) (y : σ → K) (h : ∀ i, τ (y i) = C (y i) + X i) (g : K) :
    freeAlgebraLePow τ (fun p : σ → Bool => ∏ i, cond (p i) g (-(y i * g))) (fun p => ∏ i, cond (p i) (y i) 1) =
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g) := by
  have e : ∀ i, ∑ t : Bool, C (cond t g (-(y i * g))) * MvPowerSeries.map (algebraMap K K) (τ (cond t (y i) 1)) =
      monomial (Finsupp.single i 1) g := fun i => by
    have : (monomial (Finsupp.single i 1) g : MvPowerSeries σ K) = C g * X i := by
      rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
    rw [this, Fintype.sum_bool, Bool.cond_true, Bool.cond_true, Bool.cond_false, Bool.cond_false, h, _root_.map_one, _root_.map_one,
      _root_.map_add, map_C, map_X, _root_.map_neg, _root_.map_mul]
    change C g * (C (y i) + X i) + _ = _
    ring
  rw [← prod_monomial, ← Finset.prod_congr rfl fun i _ => e i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [freeAlgebraLePow, _root_.map_prod, Finset.prod_mul_distrib]
variable [CharZero k]
theorem differentiableAtEqToP (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (h : subringInProof_4 z D) (h' : subringInProof_4 z' D') :
    ∃ c ≠ 0, ∀ (O : ValuationSubring K) m g γ, BoundedByJacobianPower D O m g γ ↔ BoundedByJacobianPower D' O m (c ^ m * g) γ := by
  obtain ⟨e⟩ := cardinalCardinalMkEqTrdegEquiv h.tb h'.tb
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ u, evalInProof (D' ∘ e) u = c * evalInProof D u :=
    have := (vEqZero k K h.fg σ z h.tb).2 _ _ (subringInProof_97 h' e)
    ⟨_, this.1, this.2 D h⟩
  refine ⟨c, c0, fun O m g γ => ?_⟩
  rw [← relativeInequalityAtIff D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc u, _root_.map_mul, _root_.map_mul, _root_.map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
theorem isTranscendenceBasisNeMul (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (f : subringInProof_4 z D) : subringInProof k K m ↔
    ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ ratFuncSubmodule D m ∧ ∀ i, y i * g ∈ ratFuncSubmodule D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, g0Impl, h⟩
    obtain ⟨c, c0, hc⟩ := differentiableAtEqToP vEqZero f' f
    obtain ⟨e⟩ := cardinalCardinalMkEqTrdegEquiv f.tb f'.tb
    have := mulIff_42.1 (show TwoFamGenSymData D m (fun O => (ht z' O)⁻¹) (c ^ m * g) from fun O o => (hc O m g _).1 (h O o))
    exact ⟨z' ∘ e, f'.tb.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) g0Impl, this.1, fun i => this.2 _⟩
  · rintro ⟨y, tb, g, g0Impl, h⟩
    obtain ⟨D', f', -⟩ := (vEqZero k K f.fg σ y tb).1
    obtain ⟨c, c0, hc⟩ := differentiableAtEqToP vEqZero f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) g0Impl, fun O o => (hc O m g _).1 (mulIff_42.2 h O o)⟩

theorem uniformBounds_3 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (fin : UniformBounds.MvPolynomialEvalCondition_4) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (aevalIdentity_6 : UniformBounds.AlgebrCondition) : UniformBounds.SubringIsAlgebraicCondition := by
  intro k K _ _ _ _ fg σ _ _ z D f m
  refine ⟨?_, fun m' => mul_le.2 fun a ha b hb => iffRelativeInequalityAt.2 fun O o => ?_, fun σ' _ _ z' D' f' => ?_, ⟨fun h => ?_, fun ⟨h, al⟩ => ?_⟩,
    fun h => ⟨fun j j0Impl => ?_, ?_⟩, fun gt => ?_⟩
  · obtain ⟨δ, d0, c, n, μ, h⟩ := fin k K fg σ z D f σ z
    have w : (span k {(δ ^ (m + 0 + 1))⁻¹} * (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * aevalIdentity_2 k μ)).FG :=
      (fg_span_singleton _).mul (((fg_span ((finite_range z).insert 1)).pow _).mul (aevalIdentity_58 μ))
    have := (fg_iff_finiteDimensional _).1 w
    refine (fg_iff_finiteDimensional _).2 (finiteDimensional_of_le (S₂ := span k {(δ ^ (m + 0 + 1))⁻¹} *
      (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * aevalIdentity_2 k μ)) fun g hg => ?_)
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := k) (δ ^ (m + 0 + 1))⁻¹)
      (h m 0 g fun O o => (iffRelativeInequalityAt.1 hg O o).mono (pow_zero _).ge)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero _ d0)] at this
  · exact ((iffRelativeInequalityAt.1 ha O o).mul (iffRelativeInequalityAt.1 hb O o)).mono (mul_one _).le
  · obtain ⟨c, c0, hc⟩ := differentiableAtEqToP vEqZero f f'
    exact ⟨c, c0, fun m g => by simp only [iffRelativeInequalityAt, hc]⟩
  · obtain ⟨y, tb, g, g0Impl, h1, h2⟩ := (isTranscendenceBasisNeMul vEqZero f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, g0Impl⟩, isAlgebraicInProof_55 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ g0Impl).symm⟩
  · obtain ⟨g, h1, g0Impl⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ ratFuncSubmodule D m, a / g ∈ adjoin k {a | a * g ∈ ratFuncSubmodule D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ ratFuncSubmodule D m by rwa [div_mul_cancel₀ _ g0Impl])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ ratFuncSubmodule D m}) K := isAlgebraicInProof_55 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ g0Impl]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ ratFuncSubmodule D m}
    obtain ⟨e⟩ := cardinalCardinalMkEqTrdegEquiv f.tb t2
    exact (isTranscendenceBasisNeMul vEqZero f).2 ⟨_, t2.comp_equiv e, g, g0Impl, h1, fun i => t1 (e i).2⟩
  · obtain ⟨σ', _, _, z', D', f', g, g0Impl, h⟩ := h
    exact ⟨σ', _, _, z', D', f', g ^ j, pow_ne_zero _ g0Impl, fun O o => ((h O o).pow j).mono
      (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (oneBound_2 _ _)) j0Impl.ne')⟩
  · obtain ⟨y, tb, g, g0Impl, h1, h2⟩ := (isTranscendenceBasisNeMul vEqZero f).1 h
    obtain ⟨D', f', -⟩ := (vEqZero k K f.fg σ y tb).1
    obtain ⟨⟨τ, T⟩, hτ⟩ := aevalIdentity_6.1 k K fg σ y D' f'
    refine ⟨σ, inferInstance, inferInstance, y, D', τ, fun _ => 1, ∑ i, Finsupp.single i 1, T, fun i => ⟨one_pos, ?_⟩,
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g), ?_, ?_, fun γ' n1 n2Impl => (n2Impl (coeff_monomial_ne n1 _)).elim⟩
    · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    · rw [← condEqMonomial τ y (hτ τ T) g]
      refine equivFinRangeSubsetIffMem τ _ _ ?_
      rintro _ ⟨p, rfl⟩
      refine iffRelativeInequalityAt.2 fun O o => ?_
      have := relativeInequalityAtMemProd (D := D) (O := O) Finset.univ (m := fun _ : σ => m) (g := fun i => cond (p i) g (-(y i * g)))
        (γ := fun _ => 1) fun i _ => by
          cases p i
          · exact iffRelativeInequalityAt.1 (neg_mem (h2 i)) O o
          · exact iffRelativeInequalityAt.1 h1 O o
      rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.prod_const_one] at this
    · rw [coeff_monomial_same]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => g0Impl
  · obtain ⟨S, hS⟩ := f.fg
    obtain ⟨m, m0, g, g0Impl, h⟩ := (factorialBound k K fg σ z D f S Subtype.val).1 gt
    obtain ⟨h1, h2⟩ := mulIff_42.1 h
    refine ⟨m, m0, (Submodule.ne_bot_iff _).2 ⟨g, h1, g0Impl⟩, top_le_iff.1 (hS.ge.trans (adjoin.mono k _ _ fun a ha => ?_))⟩
    exact ⟨_, h2 ⟨a, ha⟩, g, h1, (mul_div_cancel_right₀ _ g0Impl).symm⟩

end UniformBounds.CompEquivPosIffTheory
