import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.SumEqUniv

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField EqZeroSubSmulTheory
open scoped NNReal

theorem vChar : ValuationConditionCondition_48 := by
  intro hN hM L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r e b hli logHeightLeNum submoduleSpanInProof_52
  have hML := hM L Ω t hb
  have hU := ValuationSubmoduleAddLeAppendData.addMemSmul submoduleSpanInProof_52
  have honeImpl : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1 := by
    intro n hn
    have := hb.char
    simpa using b.2.1 (n : L) (Nat.cast_ne_zero.mpr hn)
  have happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.MatrixAlgCondition γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε := by
    intro s
    obtain ⟨N', -, hSNeAdd, hMem_20⟩ := hML.level N s
    obtain ⟨w, hNBound_6, hw⟩ := (hML.valuationIdentity_2 N b).2.1
    obtain ⟨n, -, -, γ, hn, -, -, algebraMapInProof_147, -, hSumIdentity_4, -, -, hSplits⟩ := hML.powDvdIdeal N N' b w hNBound_6 hw
    have : Normal L⟮t⟯ Ω := { toIsAlgebraic := hb.alg, splits' := fun _ => hb.closed.splits _ }
    have hmapImpl := (normal_iff_forall_map_le (K := N'.1)).mp hMem_20.to_normal
      (γ.restrictScalars L⟮t⟯ : Ω →ₐ[L⟮t⟯] Ω)
    exact ⟨N'.1.toSubfield, n, γ, hn, hSNeAdd, algebraMapInProof_147, fun a ha => hmapImpl ⟨a, ha, rfl⟩, hSumIdentity_4, hSplits⟩
  obtain ⟨g, hCoeffLeN, -, hgne, evalEvalInProof_15⟩ :=
    sumEqUniv N b (ν b) e hU (fun U hUW y hy => isMaxOrderIndexSetBound (hN Ω V V b.1) submoduleSpanInProof_52 hUW hy) hli
      (fun γ hγ a => logHeightLeNum γ b b hγ a) honeImpl happ r le_rfl
  have hvalImpl : ∀ i, ∃ c : Ω, b.1 c * ν b (∑ j, g i j • e j) = 1 := by
    intro i
    obtain ⟨r', f, hf, appendInProof_8⟩ := submoduleSpanInProof_52
    have hmem : ∑ j, g i j • e j ∈ Submodule.span Ω (Set.range f) := by
      rw [hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨a, ha⟩ := UnivSupCondition.yMemSubmodule_2 _ hmem
    have hNeInProof : (Finset.univ : Finset (Fin r')).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hgne i (by rw [ha]; simp)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ hNeInProof fun l => b.1 (a l)
    have halImpl : a l ≠ 0 := by
      intro h0
      refine hgne i (hU.eq_zero _ ?_ ?_)
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [ha, appendInProof_8, hl, h0, map_zero]
    refine ⟨(a l)⁻¹, ?_⟩
    rw [ha, appendInProof_8, hl, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr halImpl)]
  choose c hc using hvalImpl
  refine ⟨g, c, hCoeffLeN, fun a => ?_⟩
  show ν b (∑ i, a i • (c i • ∑ j, g i j • e j)) = _
  have hs : ∑ i, a i • (c i • ∑ j, g i j • e j) = ∑ i, (a i * c i) • ∑ j, g i j • e j := by
    simp only [smul_smul]
  rw [hs, evalEvalInProof_15]
  congr 1
  funext i
  rw [map_mul, mul_assoc, hc i, mul_one]

end Arithmetic.FunctionFieldCurves
