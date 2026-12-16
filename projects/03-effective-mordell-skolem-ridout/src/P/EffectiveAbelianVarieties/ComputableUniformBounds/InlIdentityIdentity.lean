import P.EffectiveAbelianVarieties.ComputableUniformBounds.CoverIdentity
import P.EffectiveAbelianVarieties.ComputableUniformBounds.NeZeroExistsEtaleChartEq
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FieldIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open ThetaCharacteristics.K.SpanBoundArithmeticActionCondition in
private theorem valuationIdentityIdentity_36 {N : ℕ} (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : intermediateFieldInProof_3 M Ω = κ • intermediateFieldInProof_3 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    valuationIdentity_4 N Ω (nNeValuation M l) = κ • valuationIdentity_4 N Ω' (nNeValuation M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : ThetaCharacteristics.K.inlIdentity M W 0 = intermediateFieldInProof_3 M W :=
    funext fun b => by simp [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, sym, oneIdentity, intermediateFieldInProof_3]
  have key := (h.inlIdentityIffIntermediateField h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, mvPolynomialEqAeval b = (M : ℝ)⁻¹ • weierstrassPIdentity u := ⟨(j : ℤ) • up b, by
    rw [wittVectorIdentity, symEq, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : nNeValuation M l + mvPolynomialEqAeval b = (M : ℝ)⁻¹ • weierstrassPIdentity (l + u) := by rw [nNeValuation, hu, ← smul_add, ← addIdentity_8]
  rw [Pi.smul_apply, valuationIdentityEqIntermediate h, valuationIdentityEqIntermediate h', algebraicIndependentEqZero, algebraicIndependentEqZero, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem evalNeZero_3 {N n : ℕ} (h : subringMvPolynomial Ω) (hN : Even N) (M₀ : M ≠ 0) (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (toLexInProof (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (valuationIdentity_4 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (valuationIdentity_4 N Ω (nNeValuation M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := keyEval g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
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

private theorem evalEqZero_121 (h : subringMvPolynomial Ω) {n : ℕ} {Q : MvPolynomial (toLexInProof (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (valuationIdentity_4 2 Ω a) Q = 0) (w : Fin g → ℂ) : eval (periodPair 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := cNeValuationIdentity h a
  simpa [hc, mvPolynomialIdentity_5 hQ, c₀] using k ((2 : ℝ) • a)

theorem addSubgroupIdentity {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0) (hM : factorialInProof_6 g ∣ M)
    (h : subringMvPolynomial Ω') {κ : ℂ} (k : intermediateFieldInProof_3 M z.Ω = κ • intermediateFieldInProof_3 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ addSubgroupInProof_3 Ω' ↔ v ∈ addSubgroupInProof_3 z.Ω) ∧
      ∀ w, ∃ a : ℂ, periodPair 2 z.Ω w = a • periodPair 2 Ω' (T w) := by
  have mvPowerSeriesPderiv := z.pNeEval
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * denseInProof_4 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have statement_eq_proof_type := valuationIdentityIdentity_36 mvPowerSeriesPderiv h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have infinitePlaceInProof : κ ≠ 0 := fun q => valuationIdentityNeZero mvPowerSeriesPderiv even_two two_ne_zero _ (by rw [statement_eq_proof_type 0, q, zero_smul])
  have mulMemOfReal (l) : ∃ a, (2 : ℝ) • a = nNeValuation M l ∧ ∃ c : ℂ, periodPair 2 z.Ω (mapsToIdentity z.Ω a) = c • periodPair 2 Ω' (mapsToIdentity Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := cNeValuationIdentity mvPowerSeriesPderiv ((2 : ℝ)⁻¹ • nNeValuation M l)
    obtain ⟨c', -, hc'⟩ := cNeValuationIdentity h ((2 : ℝ)⁻¹ • nNeValuation M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by simp [q, nNeValuation, SpanBoundArithmeticActionCondition.valueEqZero_40]⟩
    rw [mul_smul, mul_smul, ← hc', ← statement_eq_proof_type, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ := leAddLeftFree leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval g 2 M L z even_two
    (fieldIdentity_3 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : toLexInProof (Fin g) 2) : MvPolynomial (toLexInProof (Fin g) 2) ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := evalNeZero_3 (n := d - 1) mvPowerSeriesPderiv even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := mulMemOfReal l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := mulMemOfReal 0
  have isOpenMemTarget := (inlIdentitySmulSmul mvPowerSeriesPderiv).neZeroExistsEtaleChartEq (inlIdentitySmulSmul h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, evalEqZero_121 mvPowerSeriesPderiv (hom b) (hρ b hb).1, evalEqZero_121 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := ModelTranscendentalCondition.valuationIdentityEqZero_4 keyEval h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o => o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (nNeValuation M l)
          rw [statement_eq_proof_type, mvPolynomialIdentity_5 (hom b), mul_eq_zero_iff_left (pow_ne_zero _ infinitePlaceInProof)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := cNeValuationIdentity mvPowerSeriesPderiv a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, mvPolynomialIdentity_5 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (inlIdentitySmulSmul mvPowerSeriesPderiv).coverIdentity (inlIdentitySmulSmul h)
    ((inlIdentitySmulSmul mvPowerSeriesPderiv).isIntegralGtPow_2 (inlIdentitySmulSmul h) isOpenMemTarget) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : mapsToIdentity W 0 = 0 := by
        funext i
        simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem inlIdentityIdentity {L : Type} [Field L] [NumberField L] (z : MatrixRootIntermediateFieldData g M L) (M₀ : M ≠ 0) (hM : factorialInProof_6 g ∣ M)
    (h : subringMvPolynomial Ω') {κ : ℂ} (k : intermediateFieldInProof_3 M z.Ω = κ • intermediateFieldInProof_3 M Ω') : AddSubgroupCondition_2 (addSubgroupInProof_3 z.Ω) (addSubgroupInProof_3 Ω') :=
  (addSubgroupIdentity z M₀ hM h k).imp fun _ hT => hT.1

end ExplicitAbelianVarieties
