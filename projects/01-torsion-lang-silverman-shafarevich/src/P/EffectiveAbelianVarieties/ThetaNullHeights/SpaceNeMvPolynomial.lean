import P.EffectiveAbelianVarieties.ThetaNullHeights.MatrixDetCondition
import P.EffectiveAbelianVarieties.ThetaNullHeights.HasDerivAtGtIntermediateField
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : SymMapSymSymMapData ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem normEqOne_5 (t : ℝ) : ‖ex t‖ = 1 := by simp [normEqExp_2]

theorem SymMapSymSymMapData.MatrixDetCondition_2.trdegIdentity (h : T.MatrixDetCondition_2 Ω W κ) (c a : V ν) : algebraicIndependentEqZero 1 c (intermediateFieldInProof Ω) a =
    κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c)) * algebraicIndependentEqZero 1 (T.map c + nNeValuation 2 T.mulMemOfReal) (intermediateFieldInProof W) (T.map a) := by
  rw [algebraicIndependentEqZero, h.2.2, algebraicIndependentEqZero, algebraicIndependentEqZero, map_add, add_assoc, ← T.sym_map, SpanBoundArithmeticActionCondition.symIdentity_8, SpanBoundArithmeticActionCondition.symIdentity_7]
  simp only [ofReal_one, one_mul, ofReal_add, SpanBoundArithmeticActionCondition.addEqMul]
  ring

theorem elimEqDet_2 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem SymMapSymSymMapData.MatrixDetCondition_2.detEqSym (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      supportMemIdeal Ω c = (κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c))) • supportMemIdeal W (T.map c + nNeValuation 2 T.mulMemOfReal) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [elimEqDet_2 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.trdegIdentity c 0
    simp only [algebraicIndependentEqZero, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, SpanBoundArithmeticActionCondition.oneIdentity, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, intermediateFieldIdentity_3 mvPowerSeriesPderiv.1, intermediateFieldIdentity_3 hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := hasDerivAtGtIntermediateField mvPowerSeriesPderiv c a
    have h2 := (hasDerivAtGtIntermediateField hW (T.map c + nNeValuation 2 T.mulMemOfReal) (T.map a)).const_mul
      (κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map c)))
    simp only [h.trdegIdentity c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem SymMapSymSymMapData.zModIdentity_3 (T : SymMapSymSymMapData ν) :
    ∃ γ : PhaseMapZeroEvenPhaseData ν, ∀ Ω W κ, subringMvPolynomial Ω → subringMvPolynomial W → T.MatrixDetCondition_2 Ω W κ → γ.NullCondition Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (nNeValuation n l) = nNeValuation n l' := fun n l =>
    (T.hEqInProof_10 l).imp fun l' e => by rw [nNeValuation, nNeValuation, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (nNeValuation 2 T.mulMemOfReal)),
    fun a => ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map a)), fun n a a' => ?_, ⟨T.mulMemOfReal, by simp⟩,
    fun a => normEqOne_5 _, fun M l _ => ?_⟩, fun Ω W κ mvPowerSeriesPderiv hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [ArithmeticActionToGrpCondition, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.hEqInProof_8 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, nNeValuation, nNeValuation, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symEqSub, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.mulMemOfReal.1 ⬝ᵥ l'.2 - T.mulMemOfReal.2 ⬝ᵥ l'.1)]
    generalize T.mulMemOfReal.1 ⬝ᵥ l'.2 - T.mulMemOfReal.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, algebraicIndependentEqZero, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.detEqSym mvPowerSeriesPderiv hW
    have e : (of fun i j => supportMemIdeal Ω (A i) j) = of (fun i j => (κ * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map (A i)))) *
        ((of fun i j => supportMemIdeal W (T.map (A i) + nNeValuation 2 T.mulMemOfReal) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [detInProof, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, detInProof]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem SymMapSymSymMapData.MatrixDetCondition_2.spaceNeMvPolynomial (h : T.MatrixDetCondition_2 Ω W κ) (c : V ν) : ∃ a, ‖intermediateFieldInProof Ω a‖ = ‖κ‖ * ‖intermediateFieldInProof W c‖ := by
  refine ⟨T.map.symm (c - nNeValuation 2 T.mulMemOfReal), ?_⟩
  rw [h.2.2, algebraicIndependentEqZero, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    normEqOne_5, one_mul]

end ExplicitAbelianVarieties
