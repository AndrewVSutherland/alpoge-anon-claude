import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsVolumeIco
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.SpaceNeZero

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K AlgebraicNumberSetting ThetaConstants.repEqZero

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open SpanBoundArithmeticActionCondition in
theorem arithmeticIdentity_10 (h : subringMvPolynomial Ω) {b b' : toLexInProof (Fin g) M} {l} (e : mvPolynomialEqAeval b' = -mvPolynomialEqAeval b + weierstrassPIdentity l) :
    Arithmetic.AbelianHeights.expInProof M Ω b' = ex (-2 * ((mvPolynomialEqAeval b).1 ⬝ᵥ (weierstrassPIdentity l).2) : ℝ) * Arithmetic.AbelianHeights.expInProof M Ω b := by
  have c : ((l.1 ⬝ᵥ l.2 : ℤ) : ℝ) = (weierstrassPIdentity l).1 ⬝ᵥ (weierstrassPIdentity l).2 := by simp [weierstrassPIdentity, dotProduct]
  rw [mulIdentity_20 h.1, mulIdentity_20 h.1, phaseInProof_2, phaseInProof_2, e, addEqSym_2 h,
    intermediateFieldIdentity_6, ← mulEqPow, dotProductEq, dotProductEq, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul, ← addEqMul,
    mulOneMulRightCancelEq (l.1 ⬝ᵥ l.2)]
  rw [← Complex.ofReal_intCast, c]
  simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
    neg_dotProduct, dotProduct_neg, dotProduct_comm (weierstrassPIdentity l).2 (mvPolynomialEqAeval b).1]
  push_cast
  ring

theorem singleIdentity_107 {m : ℕ} (m₀ : m ≠ 0) (o : Fin g) (t : toLexInProof (Fin g) 2) :
    ∃ b : toLexInProof (Fin g) (4 * m), mvPolynomialEqAeval b = (Pi.single o (1 / 4), fun _ => 1 / 4) + mvPolynomialEqAeval t := by
  have lt (x : Fin 2) {k : ℕ} (hk : k ≤ m) : k + 2 * m * x < 4 * m := by
    have : 2 * m * x ≤ 2 * m * 1 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.2)
    omega
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  refine ⟨(fun j => ⟨(if j = o then m else 0) + 2 * m * t.1 j, lt _ (by split_ifs <;> omega)⟩,
    fun j => ⟨m + 2 * m * t.2 j, lt _ le_rfl⟩), Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · by_cases hj : j = o <;> simp [mvPolynomialEqAeval, hj] <;> field_simp <;> ring
  · simp [mvPolynomialEqAeval]; field_simp; ring

open SpanBoundArithmeticActionCondition in
theorem existsRightNeZeroOfMulPosOfNeZero (g₀ : g ≠ 0) (h : subringMvPolynomial Ω) (M₀ : M ≠ 0) (h4 : 4 ∣ M) {L : Type} [Field L] {i : L →+* ℂ} {y}
    (hy : Arithmetic.AbelianHeights.ArithmeticAbelianHeightsCondition i (Arithmetic.AbelianHeights.expInProof M Ω) y) : ∃ x, i x = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have m₀ : m ≠ 0 := right_ne_zero_of_mul M₀
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (valuationIdentityNeZero h even_two two_ne_zero (Pi.single o (1 / 4), fun _ => 1 / 4))
  obtain ⟨b, hb⟩ := singleIdentity_107 m₀ o t
  obtain ⟨b', hb'⟩ := singleIdentity_107 m₀ o (fun j => if j = o then (t.1 j).rev else t.1 j, fun j => (t.2 j).rev)
  have rev (x : Fin 2) : ((x.rev : ℕ) : ℝ) = 1 - x := by fin_cases x <;> simp
  have e := arithmeticIdentity_10 h (b := b) (b' := b')
    (l := (fun j => if j = o then 1 else (t.1 j : ℕ), fun _ => 1)) (by
      rw [hb, hb']
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = o <;> simp [mvPolynomialEqAeval, weierstrassPIdentity, hj, rev, -Fin.val_rev] <;> ring
      · simp [mvPolynomialEqAeval, weierstrassPIdentity, rev, -Fin.val_rev]; ring)
  have n : Arithmetic.AbelianHeights.expInProof (4 * m) Ω b ≠ 0 := by
    rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, ← hb] at ht
    rw [mulIdentity_20 h.1]
    exact mul_ne_zero (valueNeZero _) (right_ne_zero_of_mul ht)
  obtain ⟨κ, hκ⟩ := hy
  rw [← div_eq_iff n, hκ] at e
  rw [hκ] at n
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e n
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul n), ← map_div₀] at e
  have sq : i (y b' / y b) ^ 2 = Complex.I ^ 2 := by
    rw [e, Complex.I_sq, pow_two, ← addEqMul, ← zpow_one (-1 : ℂ), ← mulEqPow, mulOneMulRightCancelEq (-1 - ∑ j, (t.1 j : ℕ))]
    have u : (mvPolynomialEqAeval b).1 ⬝ᵥ (fun _ => 1) = 1 / 4 + (∑ j, ((t.1 j : ℕ) : ℝ)) / 2 := by
      rw [hb, Prod.fst_add, add_dotProduct, single_dotProduct]
      simp [mvPolynomialEqAeval, dotProduct, Finset.sum_div]
    simp only [weierstrassPIdentity, Int.cast_one, u]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · exact ⟨_, k⟩
  · exact ⟨-_, by rw [map_neg, k, neg_neg]⟩

theorem morSubgroupEq (g₀ : g ≠ 0) {K : snocLast} [NumberField K] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {j : V (Fin g) →+ EncArrTopEncData A e}
    (t : subringInProof_7 A Ω j) (principal : ∀ l, j (weierstrassPIdentity l) = 0) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    (hI : σ Complex.I = Complex.I) (fixed : ∀ P, 256 • P = 0 → cjImpl A hσ P = P) : σ (ex (1 / 8)) = ex (1 / 8) := by
  obtain ⟨φ, ga, mor, -⟩ := actionIdentity t
  have fx (a) (ha : j (256 • a) = 0) : φ ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 hσ⟩ (j a) = j a :=
    (AllData.Pt.ext (mor _ _)).trans (fixed _ (by rw [← map_nsmul, ha]))
  have pr := submoduleMatrixConj ga ⟨σ, subgroupInProof_3.J.MatrixFrameConeData.rangeIdentity_2 hσ⟩ (fun a ha => fx a (by
    rw [show 256 • a = 32 • 8 • a from mul_nsmul' a 32 8, map_nsmul, ha, nsmul_zero])) hI
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  have tor (l) : j (256 • (256 : ℝ)⁻¹ • weierstrassPIdentity l) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num), principal]
  have k := pr 256 _ _ _ _ (by norm_num) (tor (Pi.single o 1, 0)) (tor (0, Pi.single o 1)) ⟨_, fx _ (tor _)⟩
    ⟨_, fx _ (tor _)⟩
  have s : sym ((256 : ℝ)⁻¹ • weierstrassPIdentity (Pi.single o 1, 0)) ((256 : ℝ)⁻¹ • weierstrassPIdentity (0, Pi.single o 1)) = 1 / 65536 := by
    rw [SpanBoundArithmeticActionCondition.symIdentity, SpanBoundArithmeticActionCondition.symIdentity_3, SpanBoundArithmeticActionCondition.symEqSub]
    simp
    norm_num
  rw [ComplexTori.T.ExtBasisNsmulRightInjectiveTheory.constantCoeffEqAdd, LinearMap.mk₂_apply, s, ← mulEqPow_10, ← mulEqPow_10] at k
  convert k using 2 <;> push_cast <;> norm_num

end ExplicitAbelianVarieties
