import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem genusFiniteDimensional : ArithmeticValuationCondition_11 := by
  intro cl hK hNo k F _ _ _ _ X b i hg
  have hValueEqZero_21 : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
  have : FiniteDimensional k (X.R b 0) := cl.ratFunc_5 k F _
  have : Module.Free k (X.R b 0) := Module.Free.of_divisionRing _ _
  let rNeEval := Module.finBasis k (X.R b 0)
  let M0 : Submodule F (F ⊗[k] F) := Submodule.span F (Set.range fun m => (1 : F) ⊗ₜ[k] (rNeEval m : F))
  have hM0Impl : FiniteDimensional F M0 := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hChartEqIdeal : ∀ q ∈ X.R b 0, (1 : F) ⊗ₜ[k] q ∈ M0 := by
    intro q hq
    have hq' : (⟨q, hq⟩ : X.R b 0) ∈ Submodule.span k (Set.range rNeEval) := by
      rw [rNeEval.span_eq]
      exact Submodule.mem_top
    have hspanImpl := Submodule.mem_map_of_mem (f := (TensorProduct.mk k F F 1).comp (X.R b 0).subtype) hq'
    rw [Submodule.map_span, ← Set.range_comp] at hspanImpl
    exact Submodule.span_le_restrictScalars k F _ hspanImpl
  set W : Submodule k (F ⊗[k] F) := box ⊤ (X.R b 0) ⊓ valuationBound_4 X.D i with hW
  have extInProof_27 : ∀ e ∈ W, e ∈ M0 := by
    intro e he
    refine submoduleISupInduction (p := fun e => e ∈ M0) (fun u _ q hq => ?_) (fun s t hs ht => M0.add_mem hs ht) he.1
    have : u ⊗ₜ[k] q = u • ((1 : F) ⊗ₜ[k] q) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact M0.smul_mem u (hChartEqIdeal q hq)
  let N : Submodule F (F ⊗[k] F) := Submodule.span F (W : Set (F ⊗[k] F))
  have hNM : N ≤ M0 := Submodule.span_le.2 extInProof_27
  have : FiniteDimensional F N := Submodule.finiteDimensional_of_le hNM
  have : Module.Free F N := Module.Free.of_divisionRing _ _
  have submonoidInProof_7 : ∀ x ∈ N, x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | smul f x _ hx => exact ⟨boxMembership_2 (fun g _ => Submodule.mem_top) hx.1, valuationBoundMembership f hx.2⟩
  let bN := Module.finBasis F N
  choose r u q hui hDegreeOfNeZero hUBound_3 hMulLeM hsum using fun j => hNo k F F ⊤ (X.R b 0) (bN j : F ⊗[k] F) (submonoidInProof_7 _ (bN j).2).1
  let subalgebraInProof_4 : EqnLocallyOpensToBaseData k F := ∑ x : (Σ j, Fin (r j)), Finsupp.mapRange (fun z : ℤ => |z|) abs_zero (evalLePow k (u x.1 x.2))
  have hE0 : ∀ (x : Σ j, Fin (r j)) Q, |evalLePow k (u x.1 x.2) Q| ≤ subalgebraInProof_4 Q := by
    intro x Q
    have hQ : subalgebraInProof_4 Q = ∑ y : (Σ j, Fin (r j)), |evalLePow k (u y.1 y.2) Q| := by
      simp only [subalgebraInProof_4, Finsupp.finset_sum_apply, Finsupp.mapRange_apply]
    rw [hQ]
    exact Finset.single_le_sum (f := fun y : (Σ j, Fin (r j)) => |evalLePow k (u y.1 y.2) Q|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  have hSubalgebraEqBy_52 : ∀ x : (Σ j, Fin (r j)), u x.1 x.2 ∈ pImpl k subalgebraInProof_4 := by
    intro x
    rw [cl.placeCondition]
    intro Q
    by_cases h0 : u x.1 x.2 = 0
    · rw [h0]
      exact Q.inlInProof_5 _
    · refine Or.inr ?_
      have h1 := hE0 x Q
      rw [valuationIdentityIdentity_4 cl.ratFunc_4 h0] at h1
      linarith [neg_abs_le (Q.valuationIdentity (u x.1 x.2))]
  refine ⟨max 0 (subalgebraInProof_4.asIdealEqP + genusImpl k F), fun a ha e he => ?_⟩
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha
  have ha1Impl : subalgebraInProof_4.asIdealEqP + genusImpl k F ≤ a := le_trans (le_max_right _ _) ha
  obtain ⟨η, hη, hValueNonneg_21⟩ := ((hK k F X).2 (a • X.K - subalgebraInProof_4)).2.2.2.1 (by
    rw [aevalLeTotalDegree, mulIdentity_59, cl.ratFunc_7 k F X]
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℤ) ≤ genusImpl k F - 2)])
  have extInProof_4 : ∀ j, (bN j : F ⊗[k] F) ∈ Submodule.span F (SSImpl X a b i : Set (F ⊗[k] F)) := by
    intro j
    have hw : η • (bN j : F ⊗[k] F) ∈ SSImpl X a b i := by
      refine ⟨?_, valuationBoundMembership η (submonoidInProof_7 _ (bN j).2).2⟩
      rw [hsum j, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      refine boxMembership ?_ (hMulLeM j l)
      have := ((hK k F X).2 (a • X.K - subalgebraInProof_4)).2.1 subalgebraInProof_4 η hη (u j l) (hSubalgebraEqBy_52 ⟨j, l⟩)
      simpa [Frame.R] using this
    have := Submodule.smul_mem (Submodule.span F (SSImpl X a b i : Set (F ⊗[k] F))) η⁻¹ (Submodule.subset_span hw)
    rwa [smul_smul, inv_mul_cancel₀ hValueNonneg_21, one_smul] at this
  have heN : e ∈ N := Submodule.subset_span he
  have hb : (⟨e, heN⟩ : N) ∈ Submodule.span F (Set.range bN) := by
    rw [bN.span_eq]
    exact Submodule.mem_top
  have hmapImpl := Submodule.mem_map_of_mem (f := N.subtype) hb
  rw [Submodule.map_span, ← Set.range_comp] at hmapImpl
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact extInProof_4 j) hmapImpl

end Arithmetic.FunctionFieldCurves.SlopeInequality
