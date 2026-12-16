import P.EffectiveAbelianVarieties.ThetaNullHeights.DetEqMvPolynomial
import P.EffectiveAbelianVarieties.ThetaNullHeights.NeIffEvenTwo
import P.EffectiveAbelianVarieties.QExpansionSystems.OneLeFinsuppMembership

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem SymMapSymSymMapData.phaseEqSym (T : SymMapSymSymMapData (Fin g)) : ∃ γ : PhaseMapZeroEvenPhaseData (Fin g),
    (∀ a, γ.map a = T.map a + nNeValuation 2 T.mulMemOfReal) ∧ ∀ a, γ.phase a = ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (nNeValuation n l) = nNeValuation n l' := fun n l =>
    (T.hEqInProof_10 l).imp fun l' e => by rw [nNeValuation, nNeValuation, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (nNeValuation 2 T.mulMemOfReal)),
    fun a => ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map a)), fun n a a' => ?_, ⟨T.mulMemOfReal, by simp⟩,
    fun a => normEqOne_5 _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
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

theorem bIdentity_13 {b b' : toLexInProof (Fin g) M} (h : ArithmeticActionToGrpCondition 1 (mvPolynomialEqAeval b) (mvPolynomialEqAeval b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by simpa [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by simpa [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity] using congrFun (congrArg Prod.snd hl) i))

theorem symEqOne (hM : M ≠ 0) (b : toLexInProof (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym (mvPolynomialEqAeval b) (weierstrassPIdentity l)) ^ (2 * M) = 1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [SpanBoundArithmeticActionCondition.wittVectorIdentity, SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symEqSub]
  generalize (SpanBoundArithmeticActionCondition.up b).1 ⬝ᵥ l.2 - (SpanBoundArithmeticActionCondition.up b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem SymMapSymSymMapData.existsNullCondition_2 (T : SymMapSymSymMapData (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : PhaseSurjectiveSurjectivePhaseData g M, ∀ Ω W κ, subringMvPolynomial Ω → subringMvPolynomial W → T.MatrixDetCondition_2 Ω W κ → s.NullCondition Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.phaseEqSym
  have h₁ (b : toLexInProof (Fin g) M) : ∃ (b' : toLexInProof (Fin g) M) (l : _), γ.map (mvPolynomialEqAeval b) = mvPolynomialEqAeval b' + weierstrassPIdentity l := by
    obtain ⟨b', l, e⟩ := (((γ.hIff M _ _).2 (actionInProof_5 hM dvd_rfl b)).trans
      (γ.map_zero.mvPolynomialCastNeZero h₂ hM)).cDistinct hM
    exact ⟨b', l, by simpa [nNeValuation, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : ArithmeticActionToGrpCondition 1 (γ.map (mvPolynomialEqAeval b)) (mvPolynomialEqAeval (σ b)) := ⟨l b, by simp [hσ, nNeValuation]⟩
  have h₄ (b : toLexInProof (Fin g) M) : phaseInProof_2 b ≠ 0 := SpanBoundArithmeticActionCondition.valueNeZero _
  refine ⟨⟨σ, fun b => phaseInProof_2 b * γ.phase (mvPolynomialEqAeval b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (mvPolynomialEqAeval (σ b)) (weierstrassPIdentity (l b))) /
    phaseInProof_2 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ mvPowerSeriesPderiv hW h => ?_⟩
  · obtain ⟨b', e⟩ := γ.existsEquivApplySymmApply hM h₂ (actionInProof_5 hM dvd_rfl b)
    exact ⟨b', bIdentity_13 ((h₃ b').symm.trans e)⟩
  · have k (b : toLexInProof (Fin g) M) : phaseInProof_2 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, powEqOne_2, one_pow]
    have k' : γ.phase (mvPolynomialEqAeval b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, SpanBoundArithmeticActionCondition.wittVectorIdentity, ← nNeValuation, γ.powEqOne M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, symEqOne hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.hIff 4 _ _).1 (hq.trans (γ.map_zero.mvPolynomialCastNeZero (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.actionInProof two_ne_zero (one_dvd 2)).trans ((γ.hIff 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.detEqMvPolynomial mvPowerSeriesPderiv hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 mvPowerSeriesPderiv.1, mulIdentity_20 hW.1,
      h.2.2, algebraicIndependentEqZero, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← elimIdentityEq hW.1, addEqSym_5, elimIdentityEq hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => mvPolynomialInProof_140 Ω (mvPolynomialEqAeval (f i)) j) = of (fun i j => (κ * (γ.phase (mvPolynomialEqAeval (f i)) *
        ex (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + sym (mvPolynomialEqAeval (σ (f i))) (weierstrassPIdentity (l (f i)))))) *
          ((of fun i j => mvPolynomialInProof_140 W (mvPolynomialEqAeval (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply, addEqSym_5,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, phaseInProof_2 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, exponentIdentity mvPowerSeriesPderiv, exponentIdentity hW, mvPolynomialDet, e, det_mul_column,
      det_mul, mvPolynomialDet, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, cardEqAdd_2, Function.comp_apply, arithmeticAbelianHeights_2]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem PhaseSurjectiveSurjectivePhaseData.nullEqPow : ∃ s : PhaseSurjectiveSurjectivePhaseData g M, s.NullConditionCondition ∧ ∀ Ω, s.null Ω = expInProof M Ω ∧
    s.natDegreeIdentity Ω = fun f => genFinsuppMembership M Ω f ^ 4 := by
  let s : PhaseSurjectiveSurjectivePhaseData g M := ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = expInProof M Ω ∧ s.natDegreeIdentity Ω = fun f => genFinsuppMembership M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, s]⟩
  have k (Ω) : s.NullCondition Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω mvPowerSeriesPderiv => ⟨Ω, mvPowerSeriesPderiv, k Ω⟩, fun Ω mvPowerSeriesPderiv => ⟨Ω, mvPowerSeriesPderiv, k Ω⟩⟩, h⟩

theorem PhaseSurjectiveSurjectivePhaseData.existsNullCondition (r s : PhaseSurjectiveSurjectivePhaseData g M) :
    ∃ u : PhaseSurjectiveSurjectivePhaseData g M, ∀ Ω W Z, r.NullCondition Ω W → s.NullCondition W Z → u.NullCondition Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.powEqOne, s.powEqOne, one_mul], fun χ h => s.relBound_6 _ (r.relBound_6 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, smul_eq_mul, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem MatrixTranslateIsSymmPhaseCases.existsMatrix_7 {W : Matrix (Fin g) (Fin g) ℂ} (s : MatrixTranslateIsSymmPhaseCases Ω W) :
    ∃ (T : SymMapSymSymMapData (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, subringMvPolynomial Z → subringMvPolynomial (f Z) ∧ (∃ Y, subringMvPolynomial Y ∧ f Y = Z) ∧ ∃ κ, T.MatrixDetCondition_2 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := existsMatrix_3 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨symMap k hS, addIdentity_148 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := existsMatrix_2 hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨isSymmTransposeMul k hU, mulIdentity_178 k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrixInProof_116 i, rfl, fun Z k =>
      ⟨siegel k i, matrixEqW k i, _, oneDivNeZeroPowMul k i⟩⟩

theorem existsNullCondition_2 (hM : M ≠ 0) (h₂ : Even M) (h : subringMvPolynomial Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen MatrixTranslateIsSymmPhaseCases Ω W) : ∃ s : PhaseSurjectiveSurjectivePhaseData g M, s.NullConditionCondition ∧ s.NullCondition Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := PhaseSurjectiveSurjectivePhaseData.nullEqPow (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.existsMatrix_7
    obtain ⟨s, hs⟩ := T.existsNullCondition_2 hM h₂
    have k (Z) (hZImpl : subringMvPolynomial Z) : s.NullCondition Z (f Z) := (hf Z hZImpl).2.2.elim fun κ => hs _ _ κ hZImpl (hf Z hZImpl).1
    obtain ⟨u, hu⟩ := r.existsNullCondition s
    refine ⟨u, ⟨fun X hX => ?_, fun Z hZImpl => ?_⟩, hu _ _ _ r₂ (k _ (reflTail_2 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z hZImpl).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end ExplicitAbelianVarieties
