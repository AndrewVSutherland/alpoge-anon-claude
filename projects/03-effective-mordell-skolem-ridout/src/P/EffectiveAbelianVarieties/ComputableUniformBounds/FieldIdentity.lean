import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableAddSubgroupCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.RootInfinitePlace
import P.EffectiveAbelianVarieties.ComputableUniformBounds.KeyEval

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem latticeIff {z : Fin g → ℂ} : z ∈ addSubgroupInProof_3 Ω ↔ ∃ l, mapsToIdentity Ω (weierstrassPIdentity l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      mapsToIdentity Ω (weierstrassPIdentity (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [mapsToIdentity, weierstrassPIdentity, ofRealIdentity, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hvImpl⟩ => ⟨_, (e v).symm.trans hvImpl⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiableInProof_5 (h : subringMvPolynomial Ω) : Differentiable ℂ (periodPair 2 Ω) :=
  differentiableOn_univ.1 (analyticOnNhdGt (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem inlIdentitySmulSmul (h : subringMvPolynomial Ω) : AddSubgroupDifferentiableData (periodPair 2 Ω) (addSubgroupInProof_3 Ω) := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have e : ∀ a, periodPair 2 Ω (P a) = ex (-((2 : ℕ) ^ 2 * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a))) • inlIdentity 2 Ω a := fun a => by
    rw [h.inlIdentityEqPow, smul_smul, ← addEqMul_2, neg_add_cancel, oneIdentity_14, one_smul, hP]
  refine ⟨differentiableInProof_5 h, fun z => ?_, fun _ _ _ => h.tEqZero, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (valueNeZero_7 _) (h.valueNeZero_10 even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [latticeIff, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (valueNeZero_7 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.injectiveInlIdentity hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.inlIdentityEqSym even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (valueNeZero_7 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      latticeIff.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [weierstrassPIdentity]

theorem cNeValuationIdentity (h : subringMvPolynomial Ω) (a : V (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ valuationIdentity_4 2 Ω ((2 : ℝ) • a) = c • periodPair 2 Ω (mapsToIdentity Ω a) := by
  refine ⟨_, valueNeZero_7 _, Eq.trans (funext fun b => ?_) (h.inlIdentityEqPow 2 a)⟩
  rw [valuationIdentityEqIntermediate h, ThetaCharacteristics.K.inlIdentity, Nat.cast_ofNat]

private theorem valueEqZero_511 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β ℂ}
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

private theorem fieldIdentityEqFderiv (h : subringMvPolynomial Ω) (a : V (Fin g)) (b : toLexInProof (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * fieldIdentity 2 Ω a b (some i) = ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) *
      (2 * Real.pi * Complex.I * a.1 i * periodPair 2 Ω ((2 : ℂ)⁻¹ • mapsToIdentity Ω a) b +
        fderiv ℂ (periodPair 2 Ω) ((2 : ℂ)⁻¹ • mapsToIdentity Ω a) (Pi.single i 2⁻¹) b) := by
  have d₁ := (addGt_20 h (a + mvPolynomialEqAeval b) i).const_mul (ex (sym (mvPolynomialEqAeval b) a))
  have d₂ := (CompOfRealCompContinuousTheory.hasDerivAtGtMul_2 ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)))).fun_mul
      (hasDerivAt_pi.1 (hasDerivAtGtFderiv_2 (differentiableInProof_5 h) ((2 : ℂ)⁻¹ • mapsToIdentity Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [fieldIdentity, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • mapsToIdentity Ω a + s • (Pi.single i 2⁻¹ : Fin g → ℂ) + 0) =
        mapsToIdentity Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := symIdentity_19 h.1 a (mvPolynomialEqAeval b)
    simp only [periodPair, aevalIdentity_4, id, mul_smul, e₁, ← tsum_mul_left, ← addEqMul_2]
    refine tsum_congr fun l => congrArg ex ?_
    rw [szpiroConjectureEqRoot h.1 (a + mvPolynomialEqAeval b) fun i => l i, symIdentity_17 a (mvPolynomialEqAeval b)]
    simp only [addIdentity_23, Prod.fst_add, addIdentity_68, two_smul, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, ofRealIdentity]
    push_cast
    ring

theorem fieldIdentity_3 (g : ℕ) : MatrixTangentCondition g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, hvImpl⟩ := valueEqZero_511 (A := fieldIdentity 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • mapsToIdentity Ω a with hz
  set E : ℂ := ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) with hE
  have subalgebraInProof_4 : E ≠ 0 := valueNeZero_7 _
  have hn : ∀ b, fieldIdentity 2 Ω a b none = E * periodPair 2 Ω z b := fun b => by
    have e := congrFun (h.inlIdentityEqPow 2 ((2 : ℝ)⁻¹ • a)) b
    rw [ThetaCharacteristics.K.inlIdentity, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← valuationIdentityEqIntermediate h, smulFstSmulSndEq, Prod.smul_fst,
      symEq_2] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * periodPair 2 Ω z b) + ∑ i, fieldIdentity 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun hvImpl b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.tEqZero (z := z) (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ subalgebraInProof_4 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (periodPair 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, fieldIdentity 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * periodPair 2 Ω z b) * ∑ i, v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * fieldIdentityEqFderiv h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, b0Impl⟩ := Function.ne_iff.1 ((inlIdentitySmulSmul h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, subalgebraInProof_4, show periodPair 2 Ω z b ≠ 0 from b0Impl] using hb b
  · exact h2 i

end ExplicitAbelianVarieties
