import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.PullVar

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module DynamicalSetting Parshin IdPUnitTheory
open scoped Classical

namespace ApplyNatCastLeOnePartTheory

theorem logLeCard {I J : Type} [Fintype I] [Finite J] (s : I → AlgebraicClosureCarrier) (t : J → AlgebraicClosureCarrier) (j : J) (hj : t j ≠ 0) (M : I → ℕ)
    (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hna : IsNonarchimedean v) (hvImpl : ∀ i, v (M i) * v (s i / t j) ≤ 1) :
    v (∏ i, M i : ℕ) * ((⨆ i, v (s i)) / ⨆ j, v (t j)) ≤ 1 := by
  have hnatImpl : ∀ m : ℕ, v (m : AlgebraicClosureCarrier) ≤ 1 := fun m => hna.apply_natCast_le_one (by simp) (by simp)
  have hMs : ∀ i, v ((∏ i, M i : ℕ) : AlgebraicClosureCarrier) ≤ v (M i : AlgebraicClosureCarrier) := fun i => by
    rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => hnatImpl _)
  have h1 : v (t j) ≤ ⨆ j, v (t j) := le_ciSup (f := fun j => v (t j)) (Finite.bddAbove_range _) j
  have h2 := v.pos hj
  rw [← mul_div_assoc, div_le_one (h2.trans_le h1), Real.mul_iSup_of_nonneg (v.nonneg _)]
  refine Real.iSup_le (fun i => le_trans ?_ h1) (h2.le.trans h1)
  have := hvImpl i
  rw [map_div₀, ← mul_div_assoc, div_le_one h2] at this
  exact (mul_le_mul_of_nonneg_right (hMs i) (v.nonneg _)).trans this

end ApplyNatCastLeOnePartTheory

theorem inrGtThin : AvoidsCentersCondition := by
  intro hP hD A hA P _ V κ _ a R keyInProof_5 inrGt thin f ⟨I, J, S, T, hS, hT, hf⟩
  have := hS.1.1
  have := hT.1.1
  have hQ : AlgCondition V (fun π => I π × J π) fun π τ j => S π τ j.1 / T π τ j.2 := ⟨hS.1.inlMemInr hT.1,
    A.div (A.pull (ρ := fun p : Σ π, I π × J π => ⟨p.1, p.2.1⟩) hS.2 ((lamInProof.matrixGt_2 .id').lamGt_5 _))
      (A.pull (ρ := fun p : Σ π, I π × J π => ⟨p.1, p.2.2⟩) hT.2 ((lamInProof.matrixGt_2 .id').lamGt_5 _))⟩
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := hA P V κ a R keyInProof_5 inrGt thin _ _ hQ
  have addBoundGt := hS.1.2
  refine ⟨fun π => (Nat.card (I π) * c π * c π : ℕ), by fun_prop, fun π σ y hy F _ _ _ hF => ?_⟩
  let s : I π → AlgebraicClosureCarrier := S π ⟨AlgebraicClosureCarrier, y, .trivial⟩
  let t : J π → AlgebraicClosureCarrier := T π ⟨AlgebraicClosureCarrier, y, .trivial⟩
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := Function.ne_iff.1 (hf π ⟨AlgebraicClosureCarrier, y, .trivial⟩).1
  obtain ⟨h1, h2⟩ := hc π σ y .trivial hy
  have key : ∀ i, ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ c π * finrank ℚ F * (c π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, IsNonarchimedean v → v M * v (s i / t j) ≤ 1 := fun i => by
    obtain ⟨q, q0, q1Impl, q2Impl⟩ := h2 F hF (i, j)
    obtain ⟨M, M0, M1Impl, M2⟩ := hD F (s i / t j) q q0 q2Impl
    obtain ⟨p0, p1⟩ := hP.part.1 _ _ (fun j : I π × J π => s j.1 / t j.2) ![s i / t j] fun l =>
      .inr (.inr ⟨(i, j), by simp⟩)
    refine ⟨M, M0, M1Impl.trans ?_, M2⟩
    gcongr
    exact p1.trans h1
  choose M M0 M1Impl M2 using key
  have := Fintype.ofFinite (I π)
  refine ⟨∏ i, M i, Finset.prod_ne_zero_iff.2 fun i _ => M0 i, ?_, fun v hna => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (M0 i)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => M1Impl i).trans (le_of_eq ?_)
    simp only [Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
    push_cast
    ring
  · have e : f π ⟨AlgebraicClosureCarrier, y, v⟩ = (⨆ i, v (s i)) / ⨆ j, v (t j) := (hf π _).2.trans (congrArg₂ _
      (iSup_congr fun i => congrArg v (pEqZero hS π y _ _ i)) (iSup_congr fun i => congrArg v (pEqZero hT π y _ _ i)))
    rw [e]
    exact ApplyNatCastLeOnePartTheory.logLeCard s t j hj M v hna fun i => M2 i v hna

end Arithmetic.EffectiveFormImpl
