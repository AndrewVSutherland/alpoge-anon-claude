import P.EffectiveAbelianVarieties.ComputableUniformBounds.PeriodEven

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ} {F G G' : V ν → ℂ}

structure MatrixPeriodPeriodData (m : ℕ) (Ω : Matrix ν ν ℂ) (G : V ν → ℂ) : Prop where
  differentiableAtGtTop : OpensDifferentiableAtToMulData Ω 1 G
  period : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) G = G
  hGIdentity : ∀ u, algebraicIndependentEqZero 1 (weierstrassPIdentity (u, 0)) G = G

theorem symIdentityAddCommEq (l l' : (ν → ℤ) × (ν → ℤ)) (G : V ν → ℂ) :
    algebraicIndependentEqZero 1 (weierstrassPIdentity l) (algebraicIndependentEqZero 1 (weierstrassPIdentity l') G) = algebraicIndependentEqZero 1 (weierstrassPIdentity l') (algebraicIndependentEqZero 1 (weierstrassPIdentity l) G) := by
  rw [symIdentity_6, symIdentity_6, add_comm, symIdentity_4 (weierstrassPIdentity l), symEqSub, mulOneMulRightCancelEq (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem MatrixPeriodPeriodData.valueEqZero_789 [NeZero m] (hG : MatrixPeriodPeriodData m Ω G) (h : subringMvPolynomial Ω) (hm : Even m) {b : toLexInProof ν m}
    (hb : P b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := intermediateFieldIdentity_5 h hm hG.differentiableAtGtTop hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : algebraicIndependentEqZero 1 (weierstrassPIdentity (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, sumIdentity_44]
    exact Finset.sum_congr rfl fun c _ => by rw [S, symEq_3, symEq_3, symIdentityAddCommEq, hG.hGIdentity]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [algebraicIndependentEqZero, Pi.smul_apply, intermediateFieldEqSym h, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e₁
  have e₂ : ex ((1 : ℝ) * sym (weierstrassPIdentity (Pi.single i 1, 0)) w) * ex (-(sym (weierstrassPIdentity (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← addEqMul, Complex.ofReal_one, one_mul, add_neg_cancel, oneIdentity]
  obtain ⟨z, hz⟩ := rEqK (r := sym (mvPolynomialEqAeval b) (weierstrassPIdentity (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - ex ((2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity (Pi.single i 1, 0)) : ℝ) : ℂ) * c * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) w * e₂))
  rw [singleIdentity_30] at hz
  simp only [sym, dotProduct_zero, dotProduct_single, mul_one, zero_sub, mvPolynomialEqAeval] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem MatrixPeriodPeriodData.valueEqZero_215 (hG : MatrixPeriodPeriodData m Ω G) (hG' : MatrixPeriodPeriodData m Ω G') (h : subringMvPolynomial Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) : G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (toLexInProof ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sumEqCard_2 (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := intermediateFieldIdentity_5 h hm hG.differentiableAtGtTop hG.period b
  have hP : ∀ u : ν → ℤ, P b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [P, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : V ν) + weierstrassPIdentity (up d) =
        (fun i => (((u + (m : ℤ) • (up d).1) i : ℤ) : ℝ) / m, fun i => ((up d).2 i : ℝ)) := by
      ext i
      · simp only [weierstrassPIdentity, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [weierstrassPIdentity]
    simp only [S, algebraicIndependentEqZero, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (sumEqCard_2 (m := m) (F := G')) 0).symm.trans ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := intermediateFieldIdentity_5 h hm hG'.differentiableAtGtTop hG'.period b'
  have e : ((fun i => ((up b').1 - (up b).1) i / m, 0) : V ν) + mvPolynomialEqAeval b = 0 + mvPolynomialEqAeval b' := by
    ext i
    · simp [mvPolynomialEqAeval, up, sub_div]
    · simp [mvPolynomialEqAeval, hG.valueEqZero_789 h hm hb, hG'.valueEqZero_789 h hm (Function.ne_iff.2 ⟨0, hb'⟩)]
  have e' := hP ((up b').1 - (up b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, algebraicIndependentEqZero, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb), mul_eq_zero_iff_left (valueNeZero _)] at e'
  rw [hc', Pi.smul_apply, algebraicIndependentEqZero, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem WittVectorMvPolynomialCondition.powGtMul (hF : WittVectorMvPolynomialCondition N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    MatrixPeriodPeriodData (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : V ν) l, ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • weierstrassPIdentity l →
      (algebraicIndependentEqZero 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [algebraicIndependentEqZero, sym, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.differentiableAtGtTop
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : mapsToIdentity Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • mapsToIdentity ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [mapsToIdentity, symEq_2, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, symEq_2, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [weierstrassPIdentity]
    · simp only [weierstrassPIdentity, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [weierstrassPIdentity]

theorem WittVectorMvPolynomialCondition.evalNeZero_3 (hF : WittVectorMvPolynomialCondition N Ω k F) (h : subringMvPolynomial Ω) (hN : Even N) (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (nNeValuation M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : subringMvPolynomial ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero h hN N₀ 0)
  have hF' := (valuationIdentityGt h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.powGtMul N₀ k₀).valueEqZero_215 (hF'.powGtMul N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [nNeValuation, weierstrassPIdentity, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem WittVectorMvPolynomialCondition.valueNeZero_99 (hF : WittVectorMvPolynomialCondition N Ω k F) (h : subringMvPolynomial Ω) (hN : Even N) (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (nNeValuation M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := valuationIdentityGt h hN b
    exact ((hF.mul hb').evalNeZero_3 h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.differentiableAtGtTop.valueNeZero_20 h hb'.differentiableAtGtTop F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l => left_ne_zero_of_mul
  · exact hF.evalNeZero_3 h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end ExplicitAbelianVarieties
