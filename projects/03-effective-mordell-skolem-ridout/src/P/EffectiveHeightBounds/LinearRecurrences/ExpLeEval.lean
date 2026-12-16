import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition2
import P.EffectiveHeightBounds.WittVectorHeights.ToAlgebra
import P.EffectiveHeightBounds.SkolemAndPositivity.OneBoundNormEmbeddingEq
import P.EffectiveHeightBounds.LinearRecurrences.UnfoldFormHeight

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial NumberField

theorem expLeEval {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : ComputableCondition_9 A) (hC : ComputableCondition_8 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {k B n t ValuationAlgebraMapCondition subalgebraInProof_5 : ℕ} (α : Fin n → K) (P : Fin n → K[X]) (h2 : 2 ≤ n)
    (hnk : n ≤ k) (hFinrankLeFactorial : Module.finrank ℚ K ≤ k.factorial) (hα : ArithmeticRothCondition α)
    (hdegImpl : ∀ i, (P i).natDegree ≤ k) (realInProof_99 : ∀ i, IsIntegralCondition ((B : ℝ) + 1) (α i))
    (logHeightInProof_8 : ∀ i j, IsIntegralCondition ((B : ℝ) + 1) ((P i).coeff j))
    (hFactorialBound : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d t ≤ ValuationAlgebraMapCondition)
    (carrierInProof_16 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ subalgebraInProof_5) (m : ℕ)
    (hm : (ValuationAlgebraMapCondition : ℝ) * (1 + (k + 1) * ((B : ℝ) + 1) + subalgebraInProof_5 * ((B : ℝ) + 2)) ≤ m) (i : Fin n)
    (hPi : (P i).eval (m : K) ≠ 0) :
    ‖σ (α i)‖ ^ m * Real.exp (-(1 / ((t : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
      ‖∑ j, σ ((P j).eval (m : K)) * σ (α j) ^ m‖ := by
  classical
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hLogNonneg : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg hB1
  have differentiableOnEqExp : Real.log ((B : ℝ) + 1) ≤ (B : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    linarith
  let g : Fin (n + n * (k + 1)) → K := Fin.append α fun p =>
    (P (finProdFinEquiv.symm p).1).coeff (finProdFinEquiv.symm p).2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g) with hF
  have constantHImpl : ∀ p, g p ∈ F := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have hHjj_3 : ∀ i, α i ∈ F := fun i => by
    have := constantHImpl (Fin.castAdd _ i)
    simp only [g, Fin.append_left] at this
    exact this
  have hcF : ∀ i l, (P i).coeff l ∈ F := by
    intro i l
    by_cases hl : l ≤ k
    · have := constantHImpl (Fin.natAdd n (finProdFinEquiv (i, ⟨l, Nat.lt_succ_of_le hl⟩)))
      simp only [g, Fin.append_right, Equiv.symm_apply_apply] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdegImpl i).trans_lt (not_le.mp hl))]
      exact F.zero_mem
  have hgB : ∀ p, IsIntegralCondition ((B : ℝ) + 1) (g p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact realInProof_99 i
    | right q =>
      simp only [g, Fin.append_right]
      exact logHeightInProof_8 _ _
  let finiteIndexInProof_70 : Fin n → F := fun i => ⟨α i, hHjj_3 i⟩
  let submoduleSubmodule_2 : Fin n → F[X] := fun i => ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (⟨(P i).coeff l, hcF i l⟩ : F) * Polynomial.X ^ l
  have hSubmoduleSubmoduleIdentity_6 : ∀ i, (submoduleSubmodule_2 i).map (algebraMap F K) = P i := by
    intro i
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P i) (Nat.lt_succ_of_le (hdegImpl i))]
    simp [submoduleSubmodule_2, Polynomial.map_sum]
  have hNatDegreeIdentity_3 : ∀ i, (submoduleSubmodule_2 i).natDegree ≤ k := fun i => by
    rw [← Polynomial.natDegree_map (algebraMap F K), hSubmoduleSubmoduleIdentity_6]
    exact hdegImpl i
  have heval : ∀ j, algebraMap F K ((submoduleSubmodule_2 j).eval (m : F)) = (P j).eval (m : K) := fun j => by
    rw [← hSubmoduleSubmoduleIdentity_6 j, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  have hSubmoduleSubmoduleNeHeval : (submoduleSubmodule_2 i).eval (m : F) ≠ 0 := fun h => hPi (by rw [← heval i, h, map_zero])
  have hByIdentity_368 : ArithmeticRothCondition finiteIndexInProof_70 := by
    refine ⟨fun j h0 => hα.1 j (by simpa [finiteIndexInProof_70] using congrArg Subtype.val h0),
      fun j j' hjj' p hp h1 => hα.2 j j' hjj' p hp ?_⟩
    have := congrArg (algebraMap F K) h1
    simpa [finiteIndexInProof_70] using this
  have hHcoordEachIdentity : Module.finrank ℚ F ≤ k.factorial :=
    (LinearMap.finrank_le_finrank_of_injective (f := (F.val : F →ₐ[ℚ] K).toLinearMap)
      fun a b h => Subtype.ext h).trans hFinrankLeFactorial
  have hAffineHeightIdentity_2 : ∀ {N : ℕ} (v : Fin N → F), affineHeight (fun j => algebraMap F K (v j)) = affineHeight v :=
    fun v => toAlgebraInProof F K (algebraMap F K) _ v
  have hFormHeightIdentity_8 : ∀ {N : ℕ} (v : Fin N → F), formHeight (fun j => algebraMap F K (v j)) = formHeight v := by
    intro N v
    unfold formHeight
    rw [← hAffineHeightIdentity_2]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have hFormHeightEqBy_5 : formHeight finiteIndexInProof_70 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← hFormHeightIdentity_8]
    exact oneBoundNormEmbeddingEq K n _ α hB1 realInProof_99
  have hFormHeightEqBy_2 : ∀ j, formHeight (fun l : Fin (k + 1) => (submoduleSubmodule_2 j).coeff l) ≤ Real.log ((B : ℝ) + 1) := by
    intro j
    rw [← hFormHeightIdentity_8]
    have hc : (fun l : Fin (k + 1) => algebraMap F K ((submoduleSubmodule_2 j).coeff l)) =
        fun l : Fin (k + 1) => (P j).coeff l := by
      funext l
      rw [← Polynomial.coeff_map, hSubmoduleSubmoduleIdentity_6]
    rw [hc]
    exact oneBoundNormEmbeddingEq K (k + 1) _ _ hB1 fun l => logHeightInProof_8 j l
  have hSubmoduleSubmoduleEqBy_2 : formHeightCoeff k finiteIndexInProof_70 submoduleSubmodule_2 ≤ (k + 1) * ((B : ℝ) + 1) := by
    unfold formHeightCoeff
    have hsum : ∑ j, formHeight (fun l : Fin (k + 1) => (submoduleSubmodule_2 j).coeff l) ≤
        n * Real.log ((B : ℝ) + 1) := by
      calc _ ≤ ∑ _j : Fin n, Real.log ((B : ℝ) + 1) := Finset.sum_le_sum fun j _ => hFormHeightEqBy_2 j
        _ = n * Real.log ((B : ℝ) + 1) := by simp
    have hPowEqHk : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  let equivFinInProof : Fin (n + n * (k + 1)) → F := fun p => ⟨g p, constantHImpl p⟩
  have htop : IntermediateField.adjoin ℚ (Set.range equivFinInProof) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have himgImpl : (F.val : F → K) '' Set.range equivFinInProof = Set.range g := by
      rw [← Set.range_comp]
      rfl
    rw [himgImpl]
    apply SetLike.coe_injective
    rw [IntermediateField.coe_map, IntermediateField.coe_top, Set.image_univ]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hdisc := hC (n + n * (k + 1)) (Module.finrank ℚ F) F rfl equivFinInProof htop
  have hFormHeightEqBy_4 : formHeight equivFinInProof ≤ Real.log ((B : ℝ) + 1) := by
    rw [← hFormHeightIdentity_8]
    exact oneBoundNormEmbeddingEq K _ _ g hB1 hgB
  have hCLeSetoidSmul : (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) ≤ subalgebraInProof_5 := by
    have : n + n * (k + 1) ≤ k * (k + 2) := by nlinarith
    exact_mod_cast carrierInProof_16 _ this _ hHcoordEachIdentity
  have hModularFormIdentity : Real.log |(discr F : ℝ)| ≤ subalgebraInProof_5 * ((B : ℝ) + 2) := by
    refine hdisc.trans ?_
    calc (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * (1 + formHeight equivFinInProof)
        ≤ (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * ((B : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ subalgebraInProof_5 * ((B : ℝ) + 2) := mul_le_mul_of_nonneg_right hCLeSetoidSmul (by linarith)
  have hFieldTermLeMul : (A n k (Module.finrank ℚ F) t : ℝ) *
      (1 + formHeightCoeff k finiteIndexInProof_70 submoduleSubmodule_2 + Real.log |(discr F : ℝ)|) ≤ m := by
    have hAle : (A n k (Module.finrank ℚ F) t : ℝ) ≤ ValuationAlgebraMapCondition := by exact_mod_cast hFactorialBound n hnk _ hHcoordEachIdentity
    have hY : 0 ≤ 1 + (k + 1) * ((B : ℝ) + 1) + subalgebraInProof_5 * ((B : ℝ) + 2) := by positivity
    calc (A n k (Module.finrank ℚ F) t : ℝ) * (1 + formHeightCoeff k finiteIndexInProof_70 submoduleSubmodule_2 + Real.log |(discr F : ℝ)|)
        ≤ (A n k (Module.finrank ℚ F) t : ℝ) *
            (1 + (k + 1) * ((B : ℝ) + 1) + subalgebraInProof_5 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ ValuationAlgebraMapCondition * (1 + (k + 1) * ((B : ℝ) + 1) + subalgebraInProof_5 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hAle hY
      _ ≤ m := hm
  have hOneLeMul_4 := hA n k (Module.finrank ℚ F) t h2 F rfl finiteIndexInProof_70 submoduleSubmodule_2 hByIdentity_368 hNatDegreeIdentity_3 m hFieldTermLeMul
    (InfinitePlace.mk (σ.comp (algebraMap F K))) i hSubmoduleSubmoduleNeHeval
  have hw : ∀ x : F, InfinitePlace.mk (σ.comp (algebraMap F K)) x = ‖σ (algebraMap F K x)‖ :=
    fun x => InfinitePlace.apply _ x
  rw [hw, hw, map_sum] at hOneLeMul_4
  have hsum : ∑ j, algebraMap F K ((submoduleSubmodule_2 j).eval (m : F) * finiteIndexInProof_70 j ^ m) =
      ∑ j, (P j).eval (m : K) * α j ^ m :=
    Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, heval]; rfl
  rw [hsum, map_sum] at hOneLeMul_4
  simp only [map_mul, map_pow] at hOneLeMul_4
  have hAffineHeightIdentity_5 : affineHeight finiteIndexInProof_70 ≤ Real.log ((B : ℝ) + 1) :=
    ((unfoldFormHeight F n finiteIndexInProof_70).2).trans hFormHeightEqBy_5
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hOneLeMul_4
  have hc : 0 ≤ 1 / ((t : ℝ) + 1) * m := by positivity
  nlinarith

end Arithmetic.Roth.Positivity
