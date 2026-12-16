import P.NumberFieldAbc.NumberFieldGaussianGeometry.SubFromBlocks

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace BasisENNRealTheory

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} (parInProof_2 : NumberFieldBasisFinrankActData_2 (ω := ω) B) (e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit parInProof_2 in
theorem logBound_319 (he : ReprExpCondition e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    Real.log (maxEntryNatAbs (matrixInProof_198 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have hNeInProof : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (StableProdCongrApplyTheory.valueNonneg_84 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × ComputableIrreducibleCondition F) × (ι × ComputableIrreducibleCondition F) => (matrixInProof_198 e g p.1 p.2).natAbs)
  rw [maxEntryNatAbs, hp]
  rcases Nat.eq_zero_or_pos (matrixInProof_198 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (matrixExp e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (varLocalHeight (g p.1.1 p.2.1)) := by
    rw [varLocalHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem degBoundInProof_9 (d : ArakelovDegree A) (he : ReprExpCondition e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.IsStepGenerated S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, varLocalHeight (g k i) ≤ c) :
    d.deg (subInProof_51 parInProof_2 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (subInProof_51 parInProof_2 e (S.map (mvPolynomialFractionRing g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := StableProdCongrApplyTheory.finrankStrictBound_4 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (mvPolynomialFractionRing g) : B.M.Sub ι) = S := SubmoduleSystem.Sub.aEqB fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := subInProof_51 parInProof_2 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := wordInProof_2 parInProof_2 e hS
  have h := d.rationalImage (matrixInProof_198 e g) Y hY (injectiveMatrix_18 e hg)
  rw [← subEqEvalDistinct parInProof_2 e g S] at h
  have hUnfoldIdentity := WordSumSumSumCommTheory.valueNonneg_29 (matrixInProof_198 e g) hY
  have hlg : FiniteMassSubmoduleSystem.rank Y ≤ m * (D + D) := by
    refine (FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top).trans_eq ?_
    rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (StableProdCongrApplyTheory.valueNonneg_84 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hLogNonneg : 0 ≤ Real.log (maxEntryNatAbs (matrixInProof_198 e g)) := Real.log_natCast_nonneg _
  have differentiableOnEqExp := logBound_319 e he g c hc
  have hmgImpl := StableProdCongrApplyTheory.cardBound_11 (matrixInProof_198 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at hmgImpl
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hOneLeLogDiscr : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have hprodImpl : FiniteMassSubmoduleSystem.rank Y * Real.log (maxEntryNatAbs (matrixInProof_198 e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg differentiableOnEqExp hLogNonneg (by positivity)
  have hMLeD : 0 ≤ m * (D + D) := by positivity
  have hAddEqAddMul_2 : logRowSupportCost (matrixInProof_198 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    hmgImpl.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) hMLeD)
  have hr := StableProdCongrApplyTheory.valueNonneg_48 F
  have hr' : 0 ≤ m * (D + D) * cfInProof F := mul_nonneg hMLeD hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold logFinrank_2
  nlinarith

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
