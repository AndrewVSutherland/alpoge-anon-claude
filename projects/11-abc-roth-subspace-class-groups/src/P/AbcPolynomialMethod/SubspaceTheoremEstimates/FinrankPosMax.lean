import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa3
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open _root_.NumberField Arithmetic

theorem normHouse_2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (w :
    InfinitePlace F) :
    |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
  have h := norm_norm_le_norm_mul_house_pow (x : F) w.embedding
  rw [InfinitePlace.norm_embedding_eq, ← Rat.norm_cast_real, Real.norm_eq_abs,
    ← Algebra.coe_norm_int] at h
  simpa using h

theorem houseBound_2 {F : Type} [Field F] [NumberField F] (x : F) (w : InfinitePlace F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem finrankPosMax : NumberFieldFinrankCondition_88 := by
  intro d F _ _ hd x
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  set H := max 1 (house (x : F)) with hH
  have expInProof_149 : 1 ≤ H := le_max_left _ _
  have hAevalIdentity_5 : house (x : F) ≤ H := le_max_right _ _
  have hH0 : 0 < H := lt_of_lt_of_le one_pos expInProof_149
  have hlh : modularFormCard.varLocalHeight x = Real.log H := rfl
  have key : ∀ w : InfinitePlace F, |(Algebra.norm ℤ x : ℝ)| ≤ w (x : F) * H ^ (d - 1) := by
    intro w
    refine (normHouse_2 x w).trans ?_
    rw [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) hAevalIdentity_5 _) (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hN : |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := by
      refine (key w).trans ?_
      have hw : w (x : F) ≤ H := (houseBound_2 _ w).trans hAevalIdentity_5
      calc w (x : F) * H ^ (d - 1) ≤ H * H ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = H ^ d := by rw [← pow_succ']; congr 1; omega
    have hmax : max 1 |(Algebra.norm ℤ x : ℝ)| ≤ H ^ d := max_le (one_le_pow₀ expInProof_149) hN
    unfold Arithmetic.intLogHeight
    rw [hlh, ← Real.log_pow]
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  · intro hx w
    have hN1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have hNeInProof : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
      exact_mod_cast Int.one_le_abs hNeInProof
    have hw0 : 0 < w (x : F) := by
      rw [InfinitePlace.pos_iff]
      exact_mod_cast hx
    have h1 : 1 ≤ w (x : F) * H ^ (d - 1) := hN1.trans (key w)
    have differentiableOnEqExp : 0 ≤ Real.log (w (x : F)) + ((d - 1 : ℕ) : ℝ) * Real.log H := by
      rw [← Real.log_pow, ← Real.log_mul hw0.ne' (by positivity)]
      exact Real.log_nonneg h1
    rw [hlh]
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1Impl, Nat.cast_one]
    rw [hc] at differentiableOnEqExp
    linarith

end ExplicitBounds.SubspaceTheorem
