import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem arithmeticInProof_25 : SubmoduleCoreCondition := by
  intro T h1 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb w n e δ κ hw hκ ⟨n1, n2Impl⟩
  have matrixInProof_26 := h1 L Ω F t₀ hB X β hg s b hb w hw
  refine ⟨fun j => ?_, fun q hq => ?_⟩
  · have m : κ • e j ∈ X.R w 0 := n1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have := (n2Impl (Pi.single j κ)).2
    rw [show ∑ i, (Pi.single j κ : Fin n → Ω) i • e i = κ • e j by simp [Pi.single_apply], matrixInProof_26 _ m] at this
    refine ⟨m, NNReal.coe_le_coe.mp (this.trans (le_trans ?_ hκ))⟩
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)) (Real.exp_pos _).le
    by_cases h : i = j <;> simp [h, logHeightLeFinrank_2]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (n1 ▸ hq.1)
    rw [Finset.smul_sum]
    refine sumIdentity_53 _ _ fun i _ => smul_smul κ (a i) (e i) ▸ spanIdentityEq ?_ (aMembership_8 ⟨i, rfl⟩)
    have := (le_ciSup (Finite.bddAbove_range fun i => logHeightLeFinrank_2 β.1 (a i)) i).trans (n2Impl a).1
    rw [matrixInProof_26 _ hq.1] at this
    rw [map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (this.trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (NNReal.coe_le_coe.mpr hq.2))) (NNReal.coe_nonneg _)).trans hκ

end Arithmetic.Parshin.Loc
