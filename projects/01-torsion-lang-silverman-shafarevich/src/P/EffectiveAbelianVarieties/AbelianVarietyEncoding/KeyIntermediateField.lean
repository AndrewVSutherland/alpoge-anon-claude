import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Trans

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : UniformlyEncardCondition g k C Γ}

theorem UniformlyEncardCondition.intermediateFieldEqSym_7 {l : V (Fin g)} (hl : X.map l = 0) (t : V (Fin g)) :
    algebraicIndependentEqZero 1 (16 • l) (algebraicIndependentEqZero 1 t (intermediateFieldInProof X.Ω)) = ex (2 * sym ((16 : ℝ) • t) l) • algebraicIndependentEqZero 1 t (intermediateFieldInProof X.Ω) := by
  conv_rhs => rw [← (UniformlyEncardCondition.intermediateFieldInProof_58 (X := X)).2 l hl]
  rw [symIdentity_6, symIdentity_6, add_comm, SpanBoundArithmeticActionCondition.symIdentity_4 _ t, symIdentity_18, SpanBoundArithmeticActionCondition.symIdentity, smul_smul, ← SpanBoundArithmeticActionCondition.addEqMul]
  congr 2
  push_cast
  ring

theorem keyIntermediateField : SubmoduleSpanCondition_9 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (toLexInProof (Fin g) (16 * k))) : ∀ c : _ → ℂ, F = ∑ b, c b • algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval b)) → F ∈ Submodule.span ℂ (Set.range X.evalIdentity_10) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ : ∃ l, X.map l = 0 ∧ 1 - ex (2 * sym ((16 : ℝ) • mvPolynomialEqAeval a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl => (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (sym ((16 : ℝ) • mvPolynomialEqAeval a) l : ℂ) = _ * (n : ℂ) by linear_combination hn)
      refine ih (fun b => (1 - ex (2 * sym ((16 : ℝ) • mvPolynomialEqAeval a) l))⁻¹ * (c b *
        (ex (2 * sym ((16 : ℝ) • mvPolynomialEqAeval b) l) - ex (2 * sym ((16 : ℝ) • mvPolynomialEqAeval a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, SpanBoundArithmeticActionCondition.sumIdentity_44]
        simp only [SpanBoundArithmeticActionCondition.symEq_3, UniformlyEncardCondition.intermediateFieldEqSym_7 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (ex (2 * sym ((16 : ℝ) • mvPolynomialEqAeval a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.pNeEval.isUnitGtElim (m := 16 * k) ⟨8 * k, by ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.formInProof.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end ExplicitAbelianVarieties
