module

public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound

public section

namespace Arithmetic.V.EffectiveForm
open NumberField

namespace ValuationConditionBaseBoundCondition

theorem hJHQ {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : NumberFieldFinrankCondition_11 d ι κ n s k J₀ Q) (hJImpl : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : NumberFieldFinrankCondition_11 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 h6Impl h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 hJImpl).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 h6Impl h7

theorem effectiveFormValuationCondition (B blockSizeImpl : ℕ → ℕ) : ValuationCondition (baseBound B blockSizeImpl) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold baseBound
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem blockSizeLeBaseBound_2 (B blockSizeImpl : ℕ → ℕ) (k : ℕ) :
    (B (blockSizeImpl k) + 1) * (blockSizeImpl k + 1) ≤ baseBound B blockSizeImpl k := by
  unfold baseBound
  exact (Finset.single_le_sum (f := fun j => (B (blockSizeImpl j) + 1) * (blockSizeImpl j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end ValuationConditionBaseBoundCondition

open ValuationConditionBaseBoundCondition in
theorem blockSizeAddLeAdd : ValuationConditionBaseBoundCondition := by
  intro B blockSizeImpl hB hO
  refine ⟨effectiveFormValuationCondition B blockSizeImpl, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 h6Impl
  have hk : k * k ≤ blockSizeImpl k := by simpa [sq] using hO.1 k
  have hkkImpl : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (blockSizeImpl k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := blockSizeLeBaseBound_2 B blockSizeImpl k
  have hJImpl : B (blockSizeImpl k) ≤ baseBound B blockSizeImpl k := le_trans (by nlinarith) hT
  have hQ : (B (blockSizeImpl k) + 1) * blockSizeImpl k ≤ baseBound B blockSizeImpl k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact hJHQ (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 h6Impl (hC.mono hJImpl le_rfl)) le_rfl hQ

end Arithmetic.V.EffectiveForm
