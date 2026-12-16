import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsVolumeIco
import P.EffectiveAbelianVarieties.QExpansionSystems.FoundationsLemmas

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

variable {g N k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (toLexInProof (Fin g) N) ℂ}

private theorem evalIdentity_175 (hG : G.IsHomogeneous k) (c : ℂ) (x : toLexInProof (Fin g) N → ℂ) :
    eval (fun b => c * x b) G = c ^ k * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ b, d b = k := by
    rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem intermediateFieldEqMul (h : subringMvPolynomial Ω) (a : V (Fin g)) (b : toLexInProof (Fin g) N) :
    phaseInProof_2 b * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) a = ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) * expInProof_2 N Ω (mapsToIdentity Ω a) b := by
  have e := congrFun (inrIdentity_4 (P := (Ω, mapsToIdentity Ω a)) h b) (.inl (.inl true))
  simp only [inlIsRight, elimInProof_22, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, inlInrTerm,
    inlInr_13, one_mul] at e
  rw [e, intermediateFieldEqTerm h.1, ← mul_assoc, ← mul_assoc, mul_comm (ex _) (phaseInProof_2 b)]

private noncomputable def smulFst (N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a : V (Fin g)) : ℂ :=
  ex (((k * N ^ 2 : ℕ) : ℝ) * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * f ((N : ℂ) • mapsToIdentity Ω a)

private theorem evalIdentity_392 (h : subringMvPolynomial Ω) (hG : G.IsHomogeneous k) (a : V (Fin g)) :
    smulFst N k Ω (fun z => eval (expInProof_9 N Ω z) G) a =
      eval (fun b => phaseInProof_2 b * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) ((N : ℝ) • a)) G := by
  simp only [intermediateFieldEqMul h]
  rw [evalIdentity_175 hG, smulFst, ex, ex, ← Complex.exp_nat_mul]
  simp only [smulFstSmulSndEq, Prod.smul_fst, symEq_2, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 2
  ring

private theorem powGtEval (h : subringMvPolynomial Ω) (G : MvPolynomial (toLexInProof (Fin g) N) ℂ) :
    OpensDifferentiableAtToMulData Ω (k * N ^ 2 : ℕ) (smulFst N k Ω fun z => eval (expInProof_9 N Ω z) G) := by
  refine ⟨fun z => eval (expInProof_9 N Ω ((N : ℂ) • z)) G, ?_, fun a => rfl⟩
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((differentiableGt h b).comp (differentiable_id.const_smul (N : ℂ)))

private theorem evalIdentity_318 (h : subringMvPolynomial Ω) (hG : G.IsHomogeneous k) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    algebraicIndependentEqZero (k * N ^ 2 : ℕ) (weierstrassPIdentity l) (smulFst N k Ω fun z => eval (expInProof_9 N Ω z) G) =
      (-1 : ℂ) ^ ((k * N ^ 2 : ℕ) * (l.1 ⬝ᵥ l.2)) •
        smulFst N k Ω fun z => eval (expInProof_9 N Ω z) G := by
  funext a
  have shift (b : toLexInProof (Fin g) N) : phaseInProof_2 b * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) ((N : ℝ) • (a + weierstrassPIdentity l)) =
      ex ((N ^ 2 * (l.1 ⬝ᵥ l.2) : ℤ) - N ^ 2 * (sym (weierstrassPIdentity l) a : ℝ)) *
        (phaseInProof_2 b * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) ((N : ℝ) • a)) := by
    obtain ⟨u, hu⟩ := SpanBoundArithmeticActionCondition.existsSmulInvSmulCastNeZero b
    have e := intermediateFieldEqSym h (mvPolynomialEqAeval b) ((N : ℝ) • a) ((N : ℤ) • l)
    rw [SpanBoundArithmeticActionCondition.symEq, Int.cast_natCast, SpanBoundArithmeticActionCondition.symIdentity_3 (mvPolynomialEqAeval b), ← SpanBoundArithmeticActionCondition.symIdentity (mvPolynomialEqAeval b), hu, SpanBoundArithmeticActionCondition.symEqSub,
      ← SpanBoundArithmeticActionCondition.mulEqPow] at e
    rw [smul_add, e, ← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul, mul_left_comm]
    congr 1
    refine SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, SpanBoundArithmeticActionCondition.symIdentity,
      SpanBoundArithmeticActionCondition.symIdentity_3]
    push_cast
    ring
  rw [algebraicIndependentEqZero, Pi.smul_apply, evalIdentity_392 h hG, evalIdentity_392 h hG, funext shift, evalIdentity_175 hG, ← mul_assoc,
    ← SpanBoundArithmeticActionCondition.mulEqPow, smul_eq_mul, ex, ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem finrankLeOfRankLeRankLe : MatrixSiegelCondition_25 := by
  intro g N k τ hN hk h
  refine Module.finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have form (f : s) : ∃ G : MvPolynomial (toLexInProof (Fin g) N) ℂ, G.IsHomogeneous k ∧
      f.1.1 = fun z => eval (expInProof_9 N τ z) G := by
    refine Submodule.span_induction (fun _ hf => hf) ⟨0, isHomogeneous_zero _ _ _, by ext; simp⟩ ?_ ?_ f.1.2
    · rintro _ _ - - ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', by ext; simp⟩
    · rintro c _ - ⟨G, hG, rfl⟩
      exact ⟨C c * G, by simpa using (isHomogeneous_C _ c).mul hG, by ext; simp⟩
  choose G hG e using form
  have bound := subringMvPolynomial.dimBound h (k := k * N ^ 2) (by positivity) (F := fun f : s => smulFst N k τ f.1.1)
    (fun f => by rw [e]; exact powGtEval h _) (fun f l => by rw [e]; exact evalIdentity_318 h (hG f) l) ?_
  · simpa using bound
  rw [Fintype.linearIndependent_iff] at hs ⊢
  refine fun c hc => hs c (Subtype.ext (funext fun z => ?_))
  obtain ⟨P, hP⟩ := subringMvPolynomial.algebraMapEqAeval h
  obtain ⟨a, ha⟩ := P.surjective ((N : ℂ)⁻¹ • z)
  have e₁ := congrFun hc a
  rw [hP] at ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smulFst, ha, Pi.zero_apply,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0), mul_left_comm (c _), ← Finset.mul_sum] at e₁
  simpa using (mul_eq_zero.1 e₁).resolve_left (valueNeZero_7 _)

end ExplicitAbelianVarieties
