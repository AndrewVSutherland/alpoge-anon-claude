import P.ExplicitAbelianVarieties.ThetaFunctions.TEqZero
import P.ExplicitAbelianVarieties.ThetaConstants.TwoDvdEven

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : SymMapSymSymMapData ν} {κ : ℂ}

theorem SymMapSymSymMapData.MatrixDetCondition_2.addIdentity_469 (h : T.MatrixDetCondition_2 Ω W κ) (c a : FinInProof ν) :
    expDifferentiable 1 c (expInProof_6 Ω) a =
    κ * expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map c)) * expDifferentiable 1
      (T.map c + nNeValuation 2 T.mulMemOfReal) (expInProof_6 W) (T.map a) := by
  rw [expDifferentiable, h.2.2, expDifferentiable, expDifferentiable, map_add, add_assoc, ← T.sym_map,
    explicitBoundsIdentity_3, explicitBoundsIdentity_5]
  simp only [ofReal_one, one_mul, ofReal_add, expIdentity_4]
  ring

theorem elimEqDet_2 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j =>
      k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem SymMapSymSymMapData.MatrixDetCondition_2.detEqPow_2 (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω)
    (hW : IsSymmPosDefCondition W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      elimInProof_18 Ω c = (κ * expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map c))) • elimInProof_18 W
        (T.map c + nNeValuation 2 T.mulMemOfReal) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [elimEqDet_2 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.addIdentity_469 c 0
    simp only [expDifferentiable, map_zero, zero_add, explicitBounds, Prod.fst_zero, Prod.snd_zero,
      dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, expEqOne, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, elimIdentity_6 mvPowerSeriesPderiv.1, elimIdentity_6 hW.1, this,
      explicitBounds]
  | some j =>
    obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.existsToFunMapAdd
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := hasDerivAtGtElim mvPowerSeriesPderiv c a
    have h2 := (hasDerivAtGtElim hW (T.map c + nNeValuation 2 T.mulMemOfReal) (T.map a)).const_mul
      (κ * expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map c)))
    simp only [h.addIdentity_469 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem SymMapSymSymMapData.zModIdentity_3 (T : SymMapSymSymMapData ν) :
    ∃ γ : PhaseMapZeroEvenPhaseData ν, ∀ Ω W κ, IsSymmPosDefCondition Ω → IsSymmPosDefCondition W → T.MatrixDetCondition_2 Ω W κ →
      γ.NullCondition Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (nNeValuation n l) = nNeValuation n l' := fun n l =>
    (T.hEqInProof_10 l).imp fun l' e => by rw [nNeValuation, nNeValuation, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (nNeValuation 2 T.mulMemOfReal)),
    fun a => expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map a)), fun n a a' => ?_, ⟨T.mulMemOfReal, by
      simp⟩,
    fun a => normEqOne_3 _, fun M l _ => ?_⟩, fun Ω W κ mvPowerSeriesPderiv hW h => ⟨κ, h.1, fun a => ?_,
      fun A => ?_⟩⟩
  · simp only [ArithmeticActionToGrpCondition, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.hEqInProof_8 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, nNeValuation, nNeValuation, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, nNeValuation, nNeValuation, explicitBoundsIdentity, explicitBoundsIdentity_2,
      subIdentity_5, expInProof_3, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.mulMemOfReal.1 ⬝ᵥ l'.2 - T.mulMemOfReal.2 ⬝ᵥ l'.1)]
    generalize T.mulMemOfReal.1 ⬝ᵥ l'.2 - T.mulMemOfReal.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, expDifferentiable, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.detEqPow_2 mvPowerSeriesPderiv hW
    have e : (of fun i j => elimInProof_18 Ω (A i) j) = of (fun i j =>
      (κ * expInProof_3 (explicitBounds (nNeValuation 2 T.mulMemOfReal) (T.map (A i)))) *
        ((of fun i j => elimInProof_18 W (T.map (A i) + nNeValuation 2 T.mulMemOfReal) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [detInProof, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, detInProof]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem SymMapSymSymMapData.MatrixDetCondition_2.spaceNeMvPolynomial (h : T.MatrixDetCondition_2 Ω W κ) (c : FinInProof ν) :
    ∃ a, ‖expInProof_6 Ω a‖ = ‖κ‖ * ‖expInProof_6 W c‖ := by
  refine ⟨T.map.symm (c - nNeValuation 2 T.mulMemOfReal), ?_⟩
  rw [h.2.2, expDifferentiable, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one,
    one_mul,
    normEqOne_3, one_mul]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem MatrixTranslateIsSymmPhaseCases.pNeEval (s : MatrixTranslateIsSymmPhaseCases Ω W) (h : IsSymmPosDefCondition Ω) : IsSymmPosDefCondition W := by
  cases s with
  | translate S hS => exact symMap h hS
  | rotate U hU => exact isSymmTransposeMul h hU
  | invert i => exact siegel h i

theorem normIdentity_63 (h : IsSymmPosDefCondition Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm)
    (c : FinInProof ν) :
    ∃ a, ‖expInProof_6 (Ω + S.map (↑)) c‖ = ‖expInProof_6 Ω a‖ := by
  obtain ⟨T, hT⟩ := existsMatrix_3 hS
  obtain ⟨a, ha⟩ := (hT Ω h).spaceNeMvPolynomial c
  exact ⟨a, by simp [ha]⟩

theorem normIdentity_59 (h : IsSymmPosDefCondition Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det)
    (c : FinInProof ν) :
    ∃ a, ‖expInProof_6 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖expInProof_6 Ω a‖ := by
  obtain ⟨T, hT⟩ := existsMatrix_2 hU
  obtain ⟨a, ha⟩ := (hT Ω h).spaceNeMvPolynomial c
  exact ⟨a, by simp [ha]⟩

theorem matrixEqNorm_3 (h : IsSymmPosDefCondition Ω) (i : ν) (c : FinInProof ν) :
    ∃ a, ‖expInProof_6 (matrixInProof_116 i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖expInProof_6 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (oneDivNeZeroPowMul h i).spaceNeMvPolynomial c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using valuePos_46 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc,
    mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem existsNullCondition_9 (T : SymMapSymSymMapData ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z,
    IsSymmPosDefCondition Z → IsSymmPosDefCondition (f Z))
    (h₂ : ∀ Z, IsSymmPosDefCondition Z → ∃ Y, IsSymmPosDefCondition Y ∧ f Y = Z) (h₃ : ∀ Z, IsSymmPosDefCondition Z →
      ∃ κ, T.MatrixDetCondition_2 Z (f Z) κ) (h : IsSymmPosDefCondition Ω) :
    ∃ γ : PhaseMapZeroEvenPhaseData ν, γ.NullConditionCondition ∧ γ.NullCondition Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.zModIdentity_3
  have k : ∀ Z, IsSymmPosDefCondition Z → γ.NullCondition Z (f Z) :=
    fun Z hZImpl => (h₃ Z hZImpl).elim fun κ => hγ _ _ κ hZImpl (h₁ Z hZImpl)
  refine ⟨γ, ⟨fun Z hZImpl => ⟨_, h₁ Z hZImpl, k Z hZImpl⟩, fun Z hZImpl => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z hZImpl
  exact ⟨Y, hY, k Y hY⟩

theorem MatrixTranslateIsSymmPhaseCases.zModIdentity_3 (s : MatrixTranslateIsSymmPhaseCases Ω W) (h : IsSymmPosDefCondition Ω) :
    ∃ γ : PhaseMapZeroEvenPhaseData ν, γ.NullConditionCondition ∧ γ.NullCondition Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := existsMatrix_3 hS
    have := existsNullCondition_9 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k =>
      symMap k hS)
      (fun _ k => addIdentity_148 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := existsMatrix_2 hU
    have := existsNullCondition_9 T (f := fun Z =>
      (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => isSymmTransposeMul k hU) (fun _ k => mulIdentity_178 k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact existsNullCondition_9 _ (fun _ k => siegel k i)
      (fun _ k => matrixEqW k i) (fun Z k => ⟨_, oneDivNeZeroPowMul k i⟩) h

theorem reflTail_2 (c : Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W) (h : IsSymmPosDefCondition Ω) :
    IsSymmPosDefCondition W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.pNeEval ih

theorem reflTail : MatrixRelationCondition := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := PhaseMapZeroEvenPhaseData.nullEqPow (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.zModIdentity_3 (reflTail_2 c h)
    obtain ⟨ε, hε⟩ := γ.existsNullCondition δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z hZImpl => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, hZImpl, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, hZImpl, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z hZImpl
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem addCommInProof : MatrixIntermediateFieldCondition_5 := fun _ _ h a =>
  ⟨elimIdentity_6 h.1 a, fun m j => by rw [elimIdentity_73, add_comm]⟩

theorem neIffEvenTwo : MatrixIntermediateFieldCondition_8 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.subalgebraOpensNeZero (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + explicitBounds_4 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e =>
    hb ?_⟩
  · ext i <;> simp [explicitBounds_4, nNeValuation, explicitBounds_2, div_eq_inv_mul]
  · simp [subalgebraOpens_2, expDifferentiable, smul_smul, e]

end ExplicitAbelianVarieties

end
