import P.EffectiveAbelianVarieties.ComputableUniformBounds.FlatMapComputableGt
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix ChartsAndUniformization

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem isOfFinOrderSym (q : ℚ) : IsOfFinOrder (ex q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← mulEqPow_3, ← mulEqOne_10 q.num, ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem isOfFinOrderSym_2 {a b : V (Fin g)} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsOfFinOrder (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := symEqSub l l'
  rw [← h₂, ← h₄, symIdentity, symIdentity_3] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have j0Impl : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert isOfFinOrderSym (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem isOfFinOrderEqIntermediateField_2 (h : subringMvPolynomial Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : toLexInProof (Fin g) 2) :
    ∃ (u : ℂ) (r : toLexInProof (Fin g) M), IsOfFinOrder u ∧ algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) (nNeValuation M l) = u * intermediateFieldInProof_3 M Ω r := by
  obtain ⟨n, r, e⟩ := valuationIdentityEqPow h M₀ hM l b
  refine ⟨_, r, ?_, (valuationIdentityEqIntermediate h _ b).symm.trans e⟩
  rw [← mulEqPow_3]
  simpa using isOfFinOrderSym (n * (1 / M ^ (2 : ℕ)))

theorem intermediateFieldEqExp (h : subringMvPolynomial Ω) (c : toLexInProof (Fin g) 8) :
    intermediateFieldInProof_3 8 Ω c = ex (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * expInProof_5 Ω c := by
  have e := valuationIdentityEqIntermediate h 0 c
  simp only [algebraicIndependentEqZero, symEqZero, zero_add, Complex.ofReal_zero, mul_zero, oneIdentity, one_mul, valuationIdentity_4, fieldIdentity, of_apply] at e
  simp only [intermediateFieldInProof_3, ← e, supportMemIdeal, ex, Option.elim, one_mul, ← tsum_mul_left, expInProof_5]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [mvPolynomialEqAeval, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [ofRealIdentity]; push_cast; ring

theorem isOfFinOrderEqIntermediateField (h : subringMvPolynomial Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (r : toLexInProof (Fin g) M) :
    ∃ (u : toLexInProof (Fin g) 2 → ℂ) (s : _ → toLexInProof (Fin g) M) (t : _ → toLexInProof (Fin g) 8), (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * intermediateFieldInProof_3 M Ω r ^ 4 = ∑ d, u d * (intermediateFieldInProof_3 M Ω (s d) * expInProof_5 Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : toLexInProof (Fin g) 2 → ℚ, ∀ a : Fin 4 → ZmultiplesCarrier (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + subIsSymm (natDegreeEqEval b) (∑ j, a j) : ℚ) * ∏ i, intermediateFieldInProof Ω (existsEncArr (a i + natDegreeEqEval b)) := (intermediateFieldGt_2 h two_ne_zero).prodLeSum
  have e := hc ![natDegreeEqEval r + natDegreeEqEval r, 0, 0, 0]
  have mulMemOfReal : ((2 : ℕ) : ℚ)⁻¹ • (natDegreeEqEval r + natDegreeEqEval r) = natDegreeEqEval r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : intermediateFieldInProof Ω (existsEncArr (-natDegreeEqEval r)) = intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval r)) := (intermediateFieldGt_2 h two_ne_zero).even _
  have real {m : ℕ} (b : toLexInProof (Fin g) m) : existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b := by ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]
  have sum (b : toLexInProof (Fin g) 2) : existsEncArr (natDegreeEqEval r + natDegreeEqEval r + natDegreeEqEval b) = nNeValuation M (up r + up r) + mvPolynomialEqAeval b := by
    rw [nNeValuation, addIdentity_8, smul_add, ← wittVectorIdentity]
    ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]
  have zero : nNeValuation (ν := Fin g) 8 0 = 0 := by rw [nNeValuation, valueEqZero_40, smul_zero]
  choose u s hu k using isOfFinOrderEqIntermediateField_2 h M₀ hM (up r + up r)
  choose u' t hu' k' using isOfFinOrderEqIntermediateField_2 h (M := 8) (by decide) (by decide) 0
  simp only [zero, algebraicIndependentEqZero, symEqZero, zero_add, Complex.ofReal_zero, mul_zero, oneIdentity, one_mul,
    intermediateFieldEqExp h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, mulMemOfReal, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d => ((isOfFinOrderSym (c d + subIsSymm (natDegreeEqEval d) (natDegreeEqEval r + natDegreeEqEval r))).mul ((isOfFinOrderSym_2 (finiteDimensionalNeIsIntegral_2 d)
    (b := nNeValuation M (up r + up r)) ⟨M, _, M₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (isOfFinOrderSym (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)), ?_⟩
  rw [intermediateFieldInProof_3, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : intermediateFieldInProof Ω (nNeValuation M (up r + up r) + mvPolynomialEqAeval d) =
      ex ((-1 : ℤ) * sym (mvPolynomialEqAeval d) (nNeValuation M (up r + up r))) * (u d * intermediateFieldInProof_3 M Ω (s d)) := by
    rw [← k, algebraicIndependentEqZero, ← mul_assoc, ← addEqMul]
    simp [oneIdentity]
  rw [this]
  ring

end ExplicitAbelianVarieties
