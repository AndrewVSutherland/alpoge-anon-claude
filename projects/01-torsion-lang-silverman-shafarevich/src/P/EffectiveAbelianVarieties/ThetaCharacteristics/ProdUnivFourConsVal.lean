import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.DiffContOnClMon

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem eqOrNeZeroSmulMem {m : ℕ} (b : toLexInProof (Fin g) m) : m • natDegreeEqEval b ∈ submoduleInProof_19 (Fin g) := by
  rcases eq_or_ne m 0 with rfl | h
  · rw [zero_smul]; exact zero_mem _
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  refine iffAddSubgroupMemZmultiplesIff.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [normedFieldInProof, natDegreeEqEval] <;> field_simp

theorem mulCommMulSmulMem {m k : ℕ} (d : m ∣ k) {a : ZmultiplesCarrier (Fin g)} (h : m • a ∈ submoduleInProof_19 _) : k • a ∈ submoduleInProof_19 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem intermediateFieldIdentity_35 (s : subringMvPolynomial Ω) (x : V (Fin g)) (l) : ‖intermediateFieldInProof Ω (x + weierstrassPIdentity l)‖ = ‖intermediateFieldInProof Ω x‖ := by
  rw [addEqSym_3 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, normEqOne_20, one_mul]

theorem neIffEvenTwoNe (d : 2 ∣ r) (z : r ≠ 0) (s : subringMvPolynomial Ω) : polynomialInProof_3 (normedFieldEqNorm r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (s.valueNeZero_10 even_two two_ne_zero ((2 : ℝ)⁻¹ • existsEncArr (natDegreeEqEval b)))
  have h1 : intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b + natDegreeEqEval c)) ≠ 0 := by
    simp only [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [addIdentity_259, normedFieldEq c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ := addIdentity_214 z (b := natDegreeEqEval b + natDegreeEqEval c) (by
    rw [smul_add]; exact add_mem (eqOrNeZeroSmulMem b) (mulCommMulSmulMem d (eqOrNeZeroSmulMem c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show natDegreeEqEval i - natDegreeEqEval b = natDegreeEqEval c - normedFieldInProof l by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (mulCommMulSmulMem (by norm_num) (eqOrNeZeroSmulMem c)) (nsmul_mem (iffAddSubgroupMemZmultiplesIff.2 ⟨l, rfl⟩) _)
  · rw [e, addIdentity_259, normedFieldIdentity, ← norm_ne_zero_iff, intermediateFieldIdentity_35 s, norm_ne_zero_iff] at h1
    exact h1

theorem lamBound_18 (z : r ≠ 0) (s : subringMvPolynomial Ω) {a : ZmultiplesCarrier (Fin g)} (h : r • a ∈ submoduleInProof_19 _) : ‖intermediateFieldInProof Ω (existsEncArr a)‖ ≤ ‖normedFieldEqNorm r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := addIdentity_214 z h
  rw [addIdentity_259, normedFieldIdentity, intermediateFieldIdentity_35 s]
  exact norm_le_pi_norm (normedFieldEqNorm r Ω) i

theorem oneLeIntermediateField (s : subringMvPolynomial Ω) : ∃ x, 1 ≤ ‖intermediateFieldInProof Ω x‖ ∧ ∀ y, ‖intermediateFieldInProof Ω y‖ ≤ ‖intermediateFieldInProof Ω x‖ := by
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd (n := Fin g)
  obtain ⟨x, -, hx⟩ := k1Impl.exists_isMaxOn ((k2Impl 0).imp fun _ h => h.1)
    s.differentiableAtGtTop.continuousInProof.norm.continuousOn
  have all : ∀ y, ‖intermediateFieldInProof Ω y‖ ≤ ‖intermediateFieldInProof Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := k2Impl y
    rw [intermediateFieldIdentity_35 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := CompOfRealCompContinuousTheory.intermediateFieldIdentity_20 s 0
  have z : CompOfRealCompContinuousTheory.ofRealEqOne (0 : Fin g → ℤ) = 0 := funext fun i => by simp [CompOfRealCompContinuousTheory.ofRealEqOne]
  simp only [CompOfRealCompContinuousTheory.co, CompOfRealCompContinuousTheory.valueEqZero_138, z, zero_dotProduct, mul_zero, add_zero, neg_zero, oneIdentity_14,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := CompOfRealCompContinuousTheory.expIdentity (0 : Fin g → ℝ)) (f := fun y => intermediateFieldInProof Ω (0, y)) (C := ‖intermediateFieldInProof Ω x‖)
    (by rw [CompOfRealCompContinuousTheory.integralIdentity]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, CompOfRealCompContinuousTheory.integralIdentity] using this

theorem low (d : 2 ∣ r) (z : r ≠ 0) (s : subringMvPolynomial Ω) : 1 ≤ 2 ^ g * ‖normedFieldEqNorm r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := oneLeIntermediateField s
  obtain ⟨c, hc⟩ := (intermediateFieldGt_2 s two_ne_zero).prodLeSum
  have inlInr_2 := norm_nonneg (normedFieldEqNorm r Ω)
  set N := ‖normedFieldEqNorm r Ω‖ with hN
  set S := ‖intermediateFieldInProof Ω x‖
  have key : ∀ a : ZmultiplesCarrier (Fin g), 2 ^ g * ‖intermediateFieldInProof Ω (existsEncArr a)‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (intermediateFieldGt_2 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := lamBound_18 z s (mulCommMulSmulMem d (eqOrNeZeroSmulMem b))
      rw [norm_mul, ← Complex.ofReal_ratCast, normEqOne_20, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (existsEncArr (a + a + natDegreeEqEval b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : V (Fin g) | 2 ^ g * ‖intermediateFieldInProof Ω y‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.differentiableAtGtTop.continuousInProof.norm.pow 4)) continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (denseMembership_2 le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one inlInr_2 this (by norm_num)
  nlinarith

end ThetaConstants.K.frameInProof

end
