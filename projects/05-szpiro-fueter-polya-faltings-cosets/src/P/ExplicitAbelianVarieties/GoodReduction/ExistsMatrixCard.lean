import P.ExplicitAbelianVarieties.GoodReduction.ExistsEtaleChart
import P.ExplicitAbelianVarieties.ThetaHeightBounds.MvPolynomialIsHomogeneousCondition
import P.ExplicitAbelianVarieties.GoodReduction.NumberFieldDimCondition

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem addSubgroupIff_15 {z : Fin g → ℂ} :
    z ∈ addSubgroupInProof_3 Ω ↔ ∃ l, explicitBounds_3 Ω (explicitBounds_2 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      explicitBounds_3 Ω (explicitBounds_2 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [explicitBounds_3, explicitBounds_2, explicitBounds_5, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hvImpl⟩ => ⟨_, (e v).symm.trans hvImpl⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiableInProof_6 (h : IsSymmPosDefCondition Ω) :
    Differentiable ℂ (expInProof_24 2 Ω) :=
  differentiableOn_univ.1 (analyticOnNhdGt_3 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem addSubgroupInProof_35 (h : IsSymmPosDefCondition Ω) :
    AddSubgroupDifferentiableData (expInProof_24 2 Ω) (addSubgroupInProof_3 Ω) := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  have e : ∀ a,
    expInProof_24 2 Ω (P a) = expInProof_3
    (-((2 : ℕ) ^ 2 * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a))) • subalgebraOpens_2 2 Ω a := fun a => by
    rw [h.subalgebraOpensEqExp, smul_smul, ← expIdentity_4, neg_add_cancel,
      expEqOne, one_smul, hP]
  refine ⟨differentiableInProof_6 h, fun z => ?_, fun _ _ _ =>
    h.tEqZero_2, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (expNeZero _) (h.subalgebraOpensNeZero even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [addSubgroupIff_15, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (expNeZero _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.aEqAdd_2 hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.subalgebraOpensEqExp_2 even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (expNeZero _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      addSubgroupIff_15.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [explicitBounds_2]

theorem cNeValuationIdentity_3 (h : IsSymmPosDefCondition Ω) (a : FinInProof (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ valuationIdentity_4 2 Ω ((2 : ℝ) • a) = c • expInProof_24 2 Ω (explicitBounds_3 Ω a) := by
  refine ⟨_, expNeZero _, Eq.trans (funext fun b =>
    ?_) (h.subalgebraOpensEqExp 2 a)⟩
  rw [valuationIdentityIdentity_8 h, subalgebraOpens_2, Nat.cast_ofNat]

private theorem valueEqZero_511 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hvImpl => by_contra fun v0 => hn v v0 hvImpl)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem fieldIdentityEqFderiv (h : IsSymmPosDefCondition Ω) (a : FinInProof (Fin g))
    (b : FactorialCarrier (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * fieldIdentity 2 Ω a b (some i) = expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)
      *
      (2 * Real.pi * Complex.I * a.1 i * expInProof_24 2 Ω ((2 : ℂ)⁻¹ • explicitBounds_3 Ω a) b +
        fderiv ℂ (expInProof_24 2 Ω) ((2 : ℂ)⁻¹ • explicitBounds_3 Ω a)
          (Pi.single i 2⁻¹) b) := by
  have d₁ := (addGt_20 h (a + explicitBounds_4 b) i).const_mul
    (expInProof_3 (explicitBounds (explicitBounds_4 b) a))
  have d₂ := (hasDerivAtGtExp
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (hasDerivAtGtFderiv (differentiableInProof_6 h)
        ((2 : ℂ)⁻¹ • explicitBounds_3 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [fieldIdentity, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • explicitBounds_3 Ω a + s • (Pi.single i 2⁻¹ : Fin g →
      ℂ) + 0) =
        explicitBounds_3 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := addIdentity_156 h.1 a (explicitBounds_4 b)
    simp only [expInProof_24, expInProof_21, id, mul_smul, e₁, ← tsum_mul_left, ← expIdentity_4]
    refine tsum_congr fun l => congrArg expInProof_3 ?_
    rw [szpiroConjectureEqRoot h.1 (a + explicitBounds_4 b) fun i => l i,
      dotProductCommEq_4 a (explicitBounds_4 b)]
    simp only [addIdentity_79, Prod.fst_add, explicitBoundsIdentity_6, two_smul, dotProduct_add,
      add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, explicitBounds_5]
    push_cast
    ring

theorem fieldIdentity_3 (g : ℕ) : MatrixTangentCondition g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, hvImpl⟩ := valueEqZero_511 (A := fieldIdentity 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • explicitBounds_3 Ω a with hz
  set E : ℂ := expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a) with hE
  have subalgebraInProof_4 : E ≠ 0 := expNeZero _
  have hn : ∀ b, fieldIdentity 2 Ω a b none = E * expInProof_24 2 Ω z b := fun b => by
    have e := congrFun (h.subalgebraOpensEqExp 2 ((2 : ℝ)⁻¹ • a)) b
    rw [subalgebraOpens_2, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← valuationIdentityIdentity_8 h,
      smulFstSmulSndEq_2, Prod.smul_fst,
      explicitBoundsIdentity_4] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * expInProof_24 2 Ω z b) + ∑ i,
    fieldIdentity 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun hvImpl b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.tEqZero_2 (z := z)
      (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ subalgebraInProof_4 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (expInProof_24 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, fieldIdentity 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * expInProof_24 2 Ω z b) * ∑ i,
            v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * fieldIdentityEqFderiv h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, b0Impl⟩ := Function.ne_iff.1 ((addSubgroupInProof_35 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, subalgebraInProof_4, show expInProof_24 2 Ω z b ≠ 0 from b0Impl] using hb b
  · exact h2 i

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem valuationIdentityIdentity_36 {N : ℕ} (h : IsSymmPosDefCondition Ω) (h' : IsSymmPosDefCondition Ω')
    (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : intermediateFieldInProof_3 M Ω = κ • intermediateFieldInProof_3 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    valuationIdentity_4 N Ω (nNeValuation M l) = κ • valuationIdentity_4 N Ω' (nNeValuation M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : subalgebraOpens_2 M W 0 = intermediateFieldInProof_3 M W :=
    funext fun b => by simp [subalgebraOpens_2, expDifferentiable, explicitBounds, expEqOne, intermediateFieldInProof_3]
  have key := (h.subalgebraOpensIffMul h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, explicitBounds_4 b = (M : ℝ)⁻¹ • explicitBounds_2 u :=
    ⟨(j : ℤ) • valuationInteger b, by
    rw [valuationIntegerIdentity, explicitBoundsEq, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : nNeValuation M l + explicitBounds_4 b = (M : ℝ)⁻¹ • explicitBounds_2 (l + u) := by
    rw [nNeValuation, hu, ← smul_add, ← addIdentity_14]
  rw [Pi.smul_apply, valuationIdentityIdentity_8 h, valuationIdentityIdentity_8 h', expDifferentiable,
    expDifferentiable, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem evalNeZero_3 {N n : ℕ} (h : IsSymmPosDefCondition Ω) (hN : Even N) (M₀ : M ≠ 0)
    (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (FactorialCarrier (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (valuationIdentity_4 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (valuationIdentity_4 N Ω (nNeValuation M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ :=
    keyEval g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ =>
      Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem evalEqZero_133 (h : IsSymmPosDefCondition Ω) {n : ℕ}
    {Q : MvPolynomial (FactorialCarrier (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (valuationIdentity_4 2 Ω a) Q = 0) (w : Fin g → ℂ) :
      eval (expInProof_24 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := cNeValuationIdentity_3 h a
  simpa [hc, mvPolynomialIdentity_5 hQ, c₀] using k ((2 : ℝ) • a)

theorem addSubgroupIdentity {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0)
    (hM : factorialInProof_6 g ∣ M)
    (h : IsSymmPosDefCondition Ω') {κ : ℂ} (k : intermediateFieldInProof_3 M z.Ω = κ • intermediateFieldInProof_3 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ addSubgroupInProof_3 Ω' ↔ v ∈ addSubgroupInProof_3 z.Ω) ∧
      ∀ w, ∃ a : ℂ, expInProof_24 2 z.Ω w = a • expInProof_24 2 Ω' (T w) := by
  have mvPowerSeriesPderiv := z.pNeEval
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * denseInProof_4 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have statement_eq_proof_type := valuationIdentityIdentity_36 mvPowerSeriesPderiv h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have infinitePlaceInProof : κ ≠ 0 := fun q => valuationIdentityNeZero mvPowerSeriesPderiv even_two two_ne_zero _ (by rw [statement_eq_proof_type 0, q, zero_smul])
  have mulMemOfReal (l) :
    ∃ a, (2 : ℝ) • a = nNeValuation M l ∧ ∃ c : ℂ,
    expInProof_24 2 z.Ω (explicitBounds_3 z.Ω a) = c • expInProof_24 2 Ω'
    (explicitBounds_3 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := cNeValuationIdentity_3 mvPowerSeriesPderiv ((2 : ℝ)⁻¹ • nNeValuation M l)
    obtain ⟨c', -, hc'⟩ := cNeValuationIdentity_3 h ((2 : ℝ)⁻¹ • nNeValuation M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by
      simp [q, nNeValuation, valueEqZero_64]⟩
    rw [mul_smul, mul_smul, ← hc', ← statement_eq_proof_type, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ :=
    leAddLeftFree leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval g 2 M L z even_two
    (fieldIdentity_3 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : FactorialCarrier (Fin g) 2) : MvPolynomial (FactorialCarrier (Fin g) 2) ℂ :=
    ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := evalNeZero_3 (n := d - 1) mvPowerSeriesPderiv even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by
      simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := mulMemOfReal l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := mulMemOfReal 0
  have isOpenMemTarget := (addSubgroupInProof_35 mvPowerSeriesPderiv).neZeroExistsEtaleChartEq
    (addSubgroupInProof_35 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, evalEqZero_133 mvPowerSeriesPderiv (hom b) (hρ b hb).1,
      evalEqZero_133 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := ModelTranscendentalCondition.valuationIdentityEqZero_4 keyEval h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o =>
          o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (nNeValuation M l)
          rw [statement_eq_proof_type, mvPolynomialIdentity_5 (hom b),
            mul_eq_zero_iff_left (pow_ne_zero _ infinitePlaceInProof)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := cNeValuationIdentity_3 mvPowerSeriesPderiv a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, mvPolynomialIdentity_5 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (addSubgroupInProof_35 mvPowerSeriesPderiv).coverIdentity (addSubgroupInProof_35 h)
    ((addSubgroupInProof_35 mvPowerSeriesPderiv).isIntegralGtPow_2 (addSubgroupInProof_35 h) isOpenMemTarget) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : explicitBounds_3 W 0 = 0 := by
        funext i
        simp [explicitBounds_3, explicitBounds_5, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem inlIdentityIdentity {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0)
    (hM : factorialInProof_6 g ∣ M)
    (h : IsSymmPosDefCondition Ω') {κ : ℂ} (k : intermediateFieldInProof_3 M z.Ω = κ • intermediateFieldInProof_3 M Ω') :
      AddSubgroupCondition_2 (addSubgroupInProof_3 z.Ω) (addSubgroupInProof_3 Ω') :=
  (addSubgroupIdentity z M₀ hM h k).imp fun _ hT => hT.1

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.NatRecIntEquivNatTheory ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' addSubgroupMatrix_4 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem xMemZ (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x =>
        List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q =>
      o (z q a h)).2 ((e x).trans r)))

theorem existsMatrixCard (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) (level : factorialInProof_6 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ),
      S.card ≤ ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : MatrixRootIntermediateFieldData g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        AddSubgroupCondition_2 (addSubgroupInProof_3 z.Ω) (addSubgroupInProof_3 Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := xMemZ (flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // IsSymmPosDefCondition Ω})
    (b : FactorialCarrier (Fin g) M × FactorialCarrier (Fin g) M) :=
    intermediateFieldInProof_3 M Ω.1 b.1 / intermediateFieldInProof_3 M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω,
    code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.pNeEval⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dite_eq_left h⟩,
    ?_⟩
  · obtain ⟨κ, infinitePlaceInProof, e⟩ := z.addSubgroupInProof_4
    obtain ⟨l, a, o, r⟩ := foldrEqZero z.i hd ((mulHeightBoundInProof z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinitePlaceInProof,
      Function.comp_apply] using r
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (valuationIdentityNeZero z.pNeEval (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) M₀ 0)
  replace hb : intermediateFieldInProof_3 M z.Ω b ≠ 0 := fun q => hb (by
    rw [valuationIdentityIdentity_8 z.pNeEval, expDifferentiable, zero_add, show expInProof_6 _ _ = 0 from q,
      mul_zero, Pi.zero_apply])
  refine inlIdentityIdentity z M₀ level h.choose.2 (κ := intermediateFieldInProof_3 M z.Ω b / intermediateFieldInProof_3 M h.choose.1 b) (funext fun a =>
    ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a,
    b),
    div_mul_cancel₀ _ hb]

end ExplicitAbelianVarieties

end
