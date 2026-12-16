import P.ExplicitAbelianVarieties.ThetaConstants.JacobiThetaSingleDotProduct

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : FinInProof (Fin g)}
  {χ : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) M} {γ : PhaseMapZeroEvenPhaseData (Fin g)}

private theorem addIdentity_317 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    nNeValuation n (l + l') = nNeValuation n l + nNeValuation n l' := by
  rw [nNeValuation, addIdentity_14, smul_add, nNeValuation, nNeValuation]

private theorem normExpOfRealMulIEq (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    nNeValuation n (-l) = -nNeValuation n l := by
  ext <;> simp [nNeValuation, explicitBounds_2]

private theorem addIdentity_1029 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : FactorialCarrier (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)),
      l = valuationInteger b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := valuationIntegerIdentity_2 (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by
    rw [zero_add] at hl; rw [← hl, show valuationInteger (0 : FactorialCarrier (Fin g) N) = 0 by
      ext <;> simp [valuationInteger], zero_add]⟩

theorem ArithmeticActionToGrpCondition.symm (h : ArithmeticActionToGrpCondition N a a') : ArithmeticActionToGrpCondition N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [normExpOfRealMulIEq, ← hl, neg_sub]⟩

theorem ArithmeticActionToGrpCondition.actionInProof (hM : M ≠ 0) (hN : N ∣ M) (h : ArithmeticActionToGrpCondition N a a') : ArithmeticActionToGrpCondition M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, nNeValuation, nNeValuation, explicitBoundsEq, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ hk]

theorem addSubCancelLeft_2 (a : FinInProof (Fin g)) (b : FactorialCarrier (Fin g) N) :
    ArithmeticActionToGrpCondition N (a + explicitBounds_4 b) a := by
  exact ⟨valuationInteger b, by
    rw [add_sub_cancel_left, valuationIntegerIdentity, nNeValuation]⟩

theorem iffSubZero : ArithmeticActionToGrpCondition N a 0 ↔ ∃ l, a = nNeValuation N l := by
  simp only [ArithmeticActionToGrpCondition, sub_zero]

theorem ArithmeticActionToGrpCondition.existsAddIdentitySubSub (hN : N ≠ 0) (h : ArithmeticActionToGrpCondition N a' a) :
    ∃ b : FactorialCarrier (Fin g) N, ArithmeticActionToGrpCondition 1 a' (a + explicitBounds_4 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := addIdentity_1029 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, valuationIntegerIdentity, nNeValuation, nNeValuation, addIdentity_14,
    explicitBoundsEq, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem PhaseMapZeroEvenPhaseData.existsAddIdentitySubSub (γ : PhaseMapZeroEvenPhaseData (Fin g)) (a : FinInProof (Fin g)) (hN : N ≠ 0)
    (b : FactorialCarrier (Fin g) N) :
    ∃ b' : FactorialCarrier (Fin g) N, ArithmeticActionToGrpCondition 1 (γ.map (a + explicitBounds_4 b'))
      (γ.map a + explicitBounds_4 b) := by
  have h : ArithmeticActionToGrpCondition N (γ.map (γ.map.symm (γ.map a + explicitBounds_4 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact addSubCancelLeft_2 _ _
  obtain ⟨b', hb⟩ := ((γ.hIff _ _ _).1 h).existsAddIdentitySubSub hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.hIff _ _ _).2 hb.symm⟩

theorem PhaseMapZeroEvenPhaseData.existsEquivApplySymmApply_2 (γ : PhaseMapZeroEvenPhaseData (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (h : ArithmeticActionToGrpCondition M a 0) :
    ∃ b : FactorialCarrier (Fin g) M, ArithmeticActionToGrpCondition 1 (γ.map (explicitBounds_4 b)) a := by
  have h' : ArithmeticActionToGrpCondition M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.actionInProof hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.hIff _ _ _).1 h').existsAddIdentitySubSub hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.hIff _ _ _).2 hb.symm⟩

theorem ArithmeticActionToGrpCondition.mulIdentity_791 (hP : MatrixIntermediateFieldCondition_5) (h : ArithmeticActionToGrpCondition 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, ArithmeticActionToGrpCondition M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, IsSymmPosDefCondition Ω → ∀ j,
      elimInProof_18 Ω a' j = η * elimInProof_18 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [nNeValuation, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω mvPowerSeriesPderiv j => hm ▸ (hP g Ω mvPowerSeriesPderiv a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, expInProof_3, mul_right_comm,
      ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := iffSubZero.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h0Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [expInProof_3, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), nNeValuation, explicitBoundsIdentity,
        subIdentity_5]
    congr 1
    push_cast
    field_simp

theorem detIdentity_17 (hP : MatrixIntermediateFieldCondition_5) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) {A A' : Option (Fin g) →
    FinInProof (Fin g)}
    (h : ∀ i, ArithmeticActionToGrpCondition 1 (A i) (A' i)) : ‖detInProof Ω A‖ = ‖detInProof Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).mulIdentity_791 hP
  have h3 : detInProof Ω A = (∏ i, η i) * detInProof Ω A' := by
    simp only [detInProof, h2 _ Ω mvPowerSeriesPderiv]
    exact det_mul_column η _
  simp [h3, h1]

theorem detIdentity_43 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) →
    ℂ) (A : Option (Fin g) → FinInProof (Fin g)) :
    (of fun i j => η i * elimInProof_18 Ω (A i) j).det = (∏ i, η i) * detInProof Ω A := by
  exact det_mul_column η _

theorem normEqOne_3 (t : ℝ) : ‖expInProof_3 t‖ = 1 := by
  rw [expInProof_3, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem MatrixReduceRelationPhaseData.detNeZero_8 (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (h : MatrixReduceRelationPhaseData N R F)
    (hN : N ≠ 0)
    (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (a : FinInProof (Fin g)) :
      ∃ I : Option (Fin g) → FactorialCarrier (Fin g) N, (detInProof Ω fun i =>
      a + explicitBounds_4 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω mvPowerSeriesPderiv
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' mvPowerSeriesPderiv hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.existsAddIdentitySubSub a hN (I i)
  rw [← detIdentity_17 hP (h.pNeEval Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + explicitBounds_4 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.phaseEqOne _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem MatrixReduceRelationPhaseData.mulNeZeroProdNeZeroIff (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (h : MatrixReduceRelationPhaseData N R F)
    (hN : N ≠ 0) :
    MatrixTangentCondition g N := by
  intro Ω mvPowerSeriesPderiv a h0
  obtain ⟨I, hI⟩ := h.detNeZero_8 hP hA hN mvPowerSeriesPderiv a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => expNeZero _) hI
    ((detIdentity_43 Ω (fun i => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a)) fun i =>
      a + explicitBounds_4 (I i)).symm.trans (congrFun h0 I))

theorem intermediateFieldNeZero (hP : MatrixIntermediateFieldCondition_5) (hC : MatrixIntermediateFieldCondition_8) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) :
    ∃ χ : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) M, PhaseCondition χ ∧ ∀ c,
      expInProof_6 Ω (explicitBounds_4 (χ c)) ≠ 0 := by
  have key (c : FactorialCarrier (Fin g) 2) :
    ∃ b : FactorialCarrier (Fin g) M, ArithmeticActionToGrpCondition 2 (explicitBounds_4 b) (nNeValuation 4 (valuationInteger c)) ∧
    expInProof_6 Ω (explicitBounds_4 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω mvPowerSeriesPderiv (nNeValuation 4 (valuationInteger c))
    obtain ⟨b, hb⟩ := ((ha.actionInProof hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((iffSubZero.2 ⟨_, rfl⟩).actionInProof hM h₄)).existsAddIdentitySubSub hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.mulIdentity_791 hP
    refine ⟨b, (hb.symm.actionInProof two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω mvPowerSeriesPderiv a).1, hη Ω mvPowerSeriesPderiv, (hP g Ω mvPowerSeriesPderiv _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := iffSubZero.1 hq
  obtain ⟨c, l', rfl⟩ := addIdentity_1029 two_ne_zero l
  refine ⟨c, (h1 c).trans (ArithmeticActionToGrpCondition.symm ⟨l', ?_⟩)⟩
  rw [addIdentity_317, add_sub_cancel_left, nNeValuation, nNeValuation, explicitBoundsEq, smul_smul]
  norm_num

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : FinInProof (Fin g)}
  {χ : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) M} {γ : PhaseMapZeroEvenPhaseData (Fin g)}

private theorem cardEqPow_11 (g M : ℕ) : Fintype.card (FactorialCarrier (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

private theorem cardEqPow_12 (g : ℕ) : Fintype.card (FactorialCarrier (Fin g) 2) = 4 ^ g := by
  rw [cardEqPow_11, pow_mul]; norm_num

theorem actionInProof_8 (hM : M ≠ 0) (hN : N ∣ M) (b : FactorialCarrier (Fin g) N) :
    ArithmeticActionToGrpCondition M (explicitBounds_4 b) 0 := by
  simpa using (addSubCancelLeft_2 0 b).actionInProof hM hN

theorem finsuppMembershipIdentity_2 {ρ ρ' : FinInProof (Fin g) → Option (Fin g) →
    ℂ} (h : ∀ b : FactorialCarrier (Fin g) M, ρ (explicitBounds_4 b) = ρ' (explicitBounds_4 b))
    (h' : ∀ b : FactorialCarrier (Fin g) N,
      ρ (a + explicitBounds_4 b) = ρ' (a + explicitBounds_4 b)) :
      finsuppMembership N M a χ ρ = finsuppMembership N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [finsuppMembership, h, h']

theorem PhaseMapZeroEvenPhaseData.NullCondition.cNeFinsuppMembership (hP : MatrixIntermediateFieldCondition_5) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (isSymmInProof_34 : IsSymmPosDefCondition Ω')
    (h : γ.NullCondition Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ finsuppMembership N M a χ (elimInProof_18 Ω) = c • finsuppMembership N M a χ (γ.phaseInProof Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : FinInProof (Fin g)) : elimInProof_18 Ω a none = c * γ.phaseInProof Ω' a none := by
    rw [(hP g Ω mvPowerSeriesPderiv a).1, hT, PhaseMapZeroEvenPhaseData.phaseInProof, (hP g Ω' isSymmInProof_34 _).1, mul_assoc]
  refine ⟨c ^ phaseInProof_5 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [finsuppMembership, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [finsuppMembership, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const,
      Finset.card_univ, cardEqPow_12, phaseInProof_5, phaseInProof_4]
    ring
  · have h₁ : (of fun i j => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof Ω'
      (a + explicitBounds_4 (I i)) j).det =
        (∏ i, expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a)) * ((∏ i,
          γ.phase (a + explicitBounds_4 (I i))) *
          detInProof Ω' fun i => γ.map (a + explicitBounds_4 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← detIdentity_43]
      simp only [PhaseMapZeroEvenPhaseData.phaseInProof, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + explicitBounds_4 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [finsuppMembership, Pi.smul_apply, smul_eq_mul]
    rw [h₁, detIdentity_43 Ω (fun i =>
      expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a)) fun i => a + explicitBounds_4 (I i),
        h₀, phaseInProof_5, phaseInProof_4]
    simp only [mul_pow, h₂]
    ring

theorem PhaseMapZeroEvenPhaseData.phaseEqMul (hP : MatrixIntermediateFieldCondition_5) (γ : PhaseMapZeroEvenPhaseData (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (ha : ArithmeticActionToGrpCondition M a 0) :
    ∃ (b : FactorialCarrier (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, IsSymmPosDefCondition Ω → ∀ j,
      γ.phaseInProof Ω a j = η * elimInProof_18 Ω (explicitBounds_4 b) j := by
  obtain ⟨l, rfl⟩ := iffSubZero.1 ha
  obtain ⟨b, hb⟩ :=
    (((γ.hIff _ _ _).2 ha).trans (γ.map_zero.actionInProof hM h₂.two_dvd)).existsAddIdentitySubSub
    hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.mulIdentity_791 hP
  refine ⟨b, γ.phase (nNeValuation M l) * η, ?_, fun Ω mvPowerSeriesPderiv j => by rw [PhaseMapZeroEvenPhaseData.phaseInProof, h Ω mvPowerSeriesPderiv, mul_assoc]⟩
  rw [mul_pow, γ.powEqOne M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (actionInProof_8 hM dvd_rfl b), one_pow]

theorem finrankBound_13 (hP : MatrixIntermediateFieldCondition_5) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : ArithmeticActionToGrpCondition M a 0)
    (χ : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) M) :
      ∃ (S : Type) (_ : Fintype S) (δ : S → PhaseMapZeroEvenPhaseData (Fin g)),
      Fintype.card S ≤ phaseInProof_7 g M ∧ (∀ s, (δ s).NullConditionCondition) ∧ ∀ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition →
        ∃ s, ∀ Ω, IsSymmPosDefCondition Ω →
        finsuppMembership N M a χ (γ.phaseInProof Ω) = finsuppMembership N M a χ ((δ s).phaseInProof Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : FactorialCarrier (Fin g) M ⊕ FactorialCarrier (Fin g) N → FinInProof (Fin g) :=
    Sum.elim explicitBounds_4 fun b => a + explicitBounds_4 b
  have hp : ∀ x, ArithmeticActionToGrpCondition M (p x) 0 := by
    rintro (b | b)
    · exact actionInProof_8 hM dvd_rfl b
    · exact ((addSubCancelLeft_2 a b).actionInProof hM hN).trans ha
  let toLexInProof_10 (γ : PhaseMapZeroEvenPhaseData (Fin g)) (κ : FactorialCarrier (Fin g) M ⊕ FactorialCarrier (Fin g) N →
    FactorialCarrier (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, IsSymmPosDefCondition Ω → ∀ j, γ.phaseInProof Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * elimInProof_18 Ω
      (explicitBounds_4 (κ x).1) j
  have hc (γ : PhaseMapZeroEvenPhaseData (Fin g)) : ∃ κ, toLexInProof_10 γ κ := by
    choose b η hη h using fun x => γ.phaseEqMul hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω mvPowerSeriesPderiv j => by rw [h x Ω mvPowerSeriesPderiv, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition ∧ toLexInProof_10 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, cardEqPow_11, cardEqPow_11,
      Fintype.card_fin, phaseInProof_7]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition ∧ toLexInProof_10 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (x) : γ.phaseInProof Ω (p x) = he.choose.phaseInProof Ω (p x) :=
      funext fun j => (hκ x Ω mvPowerSeriesPderiv j).trans (he.choose_spec.2 x Ω mvPowerSeriesPderiv j).symm
    exact ⟨⟨κ, he⟩, fun Ω mvPowerSeriesPderiv => finsuppMembershipIdentity_2 (fun b => key Ω mvPowerSeriesPderiv (.inl b)) fun b =>
      key Ω mvPowerSeriesPderiv (.inr b)⟩

theorem finsuppMembershipLeFactorial (hB : MatrixCondition_16) (hM : M ≠ 0) (hR : R ≠ 0) (h : PhaseCondition_2 (1 / R) Ω) :
    ‖finsuppMembership N M a χ (γ.phaseInProof Ω)‖ ≤ factorialInProof_13 g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with hBdefImpl
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have mulLeAdd (a j) : ‖γ.phaseInProof Ω a j‖ ≤ B := by
    rw [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, γ.phaseEqOne, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have extInProof_2 : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have hMulLeT_2 : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ extInProof_2 (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have hvImpl : (factorialInProof_13 g M R : ℝ) = T ^ phaseInProof_5 g := by
    rw [factorialInProof_13, hT, hBdefImpl]
    push_cast
    rfl
  rw [hvImpl]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [finsuppMembership, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((mulLeAdd _ _).trans hMulLeT_2) _
  · have hp : ‖∏ c, γ.phaseInProof Ω (explicitBounds_4 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← cardEqPow_12, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (mulLeAdd _ _).trans hMulLeT_2
    rw [finsuppMembership, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * phaseInProof_4 g + 1) := by
          gcongr
          exact (mulLeAdd _ _).trans hMulLeT_2
      _ = _ := by rw [phaseInProof_5, phaseInProof_4]; ring
  · have hd : ‖(of fun i j => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof Ω
      (a + explicitBounds_4 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof Ω
          (a + explicitBounds_4 (I i)) j) fun i j => by
          change ‖expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof Ω
            (a + explicitBounds_4 (I i)) j‖ ≤ B
          rw [norm_mul, normEqOne_3, one_mul]
          exact mulLeAdd _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans hMulLeT_2
    have hd' : ‖(M : ℂ) ^ g * (of fun i j =>
      expInProof_3 (explicitBounds (explicitBounds_4 (I i)) a) * γ.phaseInProof Ω (a + explicitBounds_4
        (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [finsuppMembership, norm_mul, norm_pow]
    calc _ ≤ T ^ phaseInProof_4 g * T := by
          gcongr
          exact (mulLeAdd _ _).trans hMulLeT_2
      _ ≤ _ := by
          rw [← pow_succ, phaseInProof_5]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (phaseInProof_4 g)])

theorem MatrixReduceRelationPhaseData.phaseBound (hP : MatrixIntermediateFieldCondition_5) (h : MatrixReduceRelationPhaseData N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (mvPowerSeriesPderiv : Ω ∈ F) (γ : PhaseMapZeroEvenPhaseData (Fin g)) :
      ∃ b : FactorialCarrier (Fin g) M, 1 / 2 ≤ ‖γ.phaseInProof Ω (explicitBounds_4 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω mvPowerSeriesPderiv
  obtain ⟨b, hb⟩ :=
    γ.existsEquivApplySymmApply_2 hM h₂ (actionInProof_8 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.mulIdentity_791 hP
  refine ⟨b, ?_⟩
  rwa [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, γ.phaseEqOne, one_mul, hj Ω (h.pNeEval Ω mvPowerSeriesPderiv), norm_mul, hη, one_mul,
    (hP g Ω (h.pNeEval Ω mvPowerSeriesPderiv) _).1]

theorem MatrixReduceRelationPhaseData.oneLeFinsuppMembership (hP : MatrixIntermediateFieldCondition_5) (h : MatrixReduceRelationPhaseData N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (mvPowerSeriesPderiv : Ω ∈ F) : 1 ≤ 2 ^ phaseInProof_5 g * ‖finsuppMembership N M a χ (γ.phaseInProof Ω)‖ := by
  obtain ⟨b, hb⟩ := h.phaseBound hP hM h₂ hN mvPowerSeriesPderiv γ
  have h₁ := norm_le_pi_norm (finsuppMembership N M a χ (γ.phaseInProof Ω)) (.inl b)
  rw [finsuppMembership, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ phaseInProof_5 g * (1 / 2) ^ phaseInProof_5 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end ExplicitAbelianVarieties

end
