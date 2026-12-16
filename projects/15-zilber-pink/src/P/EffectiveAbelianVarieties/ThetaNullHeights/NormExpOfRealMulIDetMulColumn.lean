import P.EffectiveAbelianVarieties.HermiteReduction.Factorial2
import P.EffectiveAbelianVarieties.ThetaNullHeights.ArithmeticActionToGrpConditionTrans

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M} {γ : PhaseMapZeroEvenPhaseData (Fin g)}

private theorem addIdentity_317 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    nNeValuation n (l + l') = nNeValuation n l + nNeValuation n l' := by
  rw [nNeValuation, addIdentity_8, smul_add, nNeValuation, nNeValuation]

private theorem normExpOfRealMulIEq (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : nNeValuation n (-l) = -nNeValuation n l := by
  ext <;> simp [nNeValuation, weierstrassPIdentity]

private theorem addIdentity_1050 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : toLexInProof (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := polynomialIdentity (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : toLexInProof (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem ArithmeticActionToGrpCondition.symm (h : ArithmeticActionToGrpCondition N a a') : ArithmeticActionToGrpCondition N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [normExpOfRealMulIEq, ← hl, neg_sub]⟩

theorem ArithmeticActionToGrpCondition.actionInProof (hM : M ≠ 0) (hN : N ∣ M) (h : ArithmeticActionToGrpCondition N a a') : ArithmeticActionToGrpCondition M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, nNeValuation, nNeValuation, symEq, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem addSubCancelLeft (a : V (Fin g)) (b : toLexInProof (Fin g) N) : ArithmeticActionToGrpCondition N (a + mvPolynomialEqAeval b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, wittVectorIdentity, nNeValuation]⟩

theorem iffSubZero : ArithmeticActionToGrpCondition N a 0 ↔ ∃ l, a = nNeValuation N l := by
  simp only [ArithmeticActionToGrpCondition, sub_zero]

theorem ArithmeticActionToGrpCondition.cDistinct (hN : N ≠ 0) (h : ArithmeticActionToGrpCondition N a' a) : ∃ b : toLexInProof (Fin g) N, ArithmeticActionToGrpCondition 1 a' (a + mvPolynomialEqAeval b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := addIdentity_1050 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, wittVectorIdentity, nNeValuation, nNeValuation, addIdentity_8, symEq, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem PhaseMapZeroEvenPhaseData.cDistinct (γ : PhaseMapZeroEvenPhaseData (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : toLexInProof (Fin g) N) :
    ∃ b' : toLexInProof (Fin g) N, ArithmeticActionToGrpCondition 1 (γ.map (a + mvPolynomialEqAeval b')) (γ.map a + mvPolynomialEqAeval b) := by
  have h : ArithmeticActionToGrpCondition N (γ.map (γ.map.symm (γ.map a + mvPolynomialEqAeval b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact addSubCancelLeft _ _
  obtain ⟨b', hb⟩ := ((γ.hIff _ _ _).1 h).cDistinct hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.hIff _ _ _).2 hb.symm⟩

theorem PhaseMapZeroEvenPhaseData.existsEquivApplySymmApply (γ : PhaseMapZeroEvenPhaseData (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : ArithmeticActionToGrpCondition M a 0) :
    ∃ b : toLexInProof (Fin g) M, ArithmeticActionToGrpCondition 1 (γ.map (mvPolynomialEqAeval b)) a := by
  have h' : ArithmeticActionToGrpCondition M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.actionInProof hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.hIff _ _ _).1 h').cDistinct hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.hIff _ _ _).2 hb.symm⟩

theorem ArithmeticActionToGrpCondition.mulIdentity_215 (hP : MatrixIntermediateFieldCondition_5) (h : ArithmeticActionToGrpCondition 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, ArithmeticActionToGrpCondition M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, subringMvPolynomial Ω → ∀ j, supportMemIdeal Ω a' j = η * supportMemIdeal Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [nNeValuation, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω mvPowerSeriesPderiv j => hm ▸ (hP g Ω mvPowerSeriesPderiv a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := iffSubZero.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h0Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), nNeValuation, symIdentity, symEqSub]
    congr 1
    push_cast
    field_simp

theorem detIdentity_17 (hP : MatrixIntermediateFieldCondition_5) (mvPowerSeriesPderiv : subringMvPolynomial Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, ArithmeticActionToGrpCondition 1 (A i) (A' i)) : ‖detInProof Ω A‖ = ‖detInProof Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).mulIdentity_215 hP
  have h3 : detInProof Ω A = (∏ i, η i) * detInProof Ω A' := by
    simp only [detInProof, h2 _ Ω mvPowerSeriesPderiv]
    exact det_mul_column η _
  simp [h3, h1]

theorem detIdentity_28 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * supportMemIdeal Ω (A i) j).det = (∏ i, η i) * detInProof Ω A := by
  exact det_mul_column η _

theorem normEqOne_4 (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem MatrixReduceRelationPhaseData.detNeZero_8 (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (h : MatrixReduceRelationPhaseData N R F) (hN : N ≠ 0)
    (mvPowerSeriesPderiv : subringMvPolynomial Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → toLexInProof (Fin g) N, (detInProof Ω fun i => a + mvPolynomialEqAeval (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω mvPowerSeriesPderiv
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' mvPowerSeriesPderiv hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.cDistinct a hN (I i)
  rw [← detIdentity_17 hP (h.pNeEval Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + mvPolynomialEqAeval (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.phaseEqOne _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem MatrixReduceRelationPhaseData.mulNeZeroProdNeZeroIff (hP : MatrixIntermediateFieldCondition_5) (hA : MatrixRelationCondition) (h : MatrixReduceRelationPhaseData N R F) (hN : N ≠ 0) :
    MatrixTangentCondition g N := by
  intro Ω mvPowerSeriesPderiv a h0
  obtain ⟨I, hI⟩ := h.detNeZero_8 hP hA hN mvPowerSeriesPderiv a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => valueNeZero _) hI
    ((detIdentity_28 Ω (fun i => ex (sym (mvPolynomialEqAeval (I i)) a)) fun i => a + mvPolynomialEqAeval (I i)).symm.trans (congrFun h0 I))

theorem intermediateFieldNeZero (hP : MatrixIntermediateFieldCondition_5) (hC : MatrixIntermediateFieldCondition_8) (hM : M ≠ 0) (h₄ : 4 ∣ M) (mvPowerSeriesPderiv : subringMvPolynomial Ω) :
    ∃ χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M, PhaseCondition χ ∧ ∀ c, intermediateFieldInProof Ω (mvPolynomialEqAeval (χ c)) ≠ 0 := by
  have key (c : toLexInProof (Fin g) 2) : ∃ b : toLexInProof (Fin g) M, ArithmeticActionToGrpCondition 2 (mvPolynomialEqAeval b) (nNeValuation 4 (up c)) ∧ intermediateFieldInProof Ω (mvPolynomialEqAeval b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω mvPowerSeriesPderiv (nNeValuation 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.actionInProof hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((iffSubZero.2 ⟨_, rfl⟩).actionInProof hM h₄)).cDistinct hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.mulIdentity_215 hP
    refine ⟨b, (hb.symm.actionInProof two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω mvPowerSeriesPderiv a).1, hη Ω mvPowerSeriesPderiv, (hP g Ω mvPowerSeriesPderiv _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := iffSubZero.1 hq
  obtain ⟨c, l', rfl⟩ := addIdentity_1050 two_ne_zero l
  refine ⟨c, (h1 c).trans (ArithmeticActionToGrpCondition.symm ⟨l', ?_⟩)⟩
  rw [addIdentity_317, add_sub_cancel_left, nNeValuation, nNeValuation, symEq, smul_smul]
  norm_num

end ExplicitAbelianVarieties
