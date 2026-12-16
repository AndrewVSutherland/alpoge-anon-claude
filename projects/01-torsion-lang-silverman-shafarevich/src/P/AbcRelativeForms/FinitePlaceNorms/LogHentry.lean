import P.AbcRelativeForms.FinitePlaceNorms.BelowFinitePlace

noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One

namespace ArithmeticVariantsCondition_21

variable {k : Type} [Field k] {d s : ℕ}


theorem mulEqSum_8 (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem mulEqSum_6 {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem valuationIdentityIdentity_29 (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    valuationIdentity_9 t ((C * v) b) f = ∑ b', C b b' * valuationIdentity_9 t (v b') f := by
  simp only [valuationIdentity_9, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem eqZeroOrPosHm {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : NumberFieldFinitePlaceCondition_11) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : BGtIsAdmissibleSubData (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : AlgebraMapDefsCondition P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : BGtIsAdmissibleSubData (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end ArithmeticVariantsCondition_21

open ArithmeticVariantsCondition_21 in
theorem logHentry : ArithmeticVariantsCondition_21 := by
  intro skelInProof_2 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ logInProof W w P m C hG lamInProof_84 hW hψ hOneEqBy
  obtain ⟨-, -, -, -, subgroupSubgroupEquiv_5, withTopInProof_4⟩ := hG
  have hentry : ∀ b a, P a (valuationIdentity_5 x₀ ((C * v) b)) ≤ Real.exp (logInProof (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, hclImpl⟩ := hOneEqBy b
    refine lamInProof_84 (P a) w ((C * v) b) c e (eqZeroOrPosHm hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := subgroupSubgroupEquiv_5 fun b' => t * C b b'
      exact ⟨γ, by rwa [mulEqSum_8]⟩
    · intro f hf rEqZero
      obtain ⟨l, hxl, hVl⟩ := withTopInProof_4 f hf rEqZero
      have h1 : (C * V) b l / x l = valuationIdentity_9 (lmulCharpoly k d x₀) ((C * v) b) f := by
        rw [mulEqSum_6, valuationIdentityIdentity_29]
        simp only [hVl]
      have h2 := hclImpl l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine skelInProof_2 L W.val s (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ ((C * v) b)))
    (fun a => (Real.exp (logInProof (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (valuationIdentity_5 x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end Arithmetic.RelativeForm
