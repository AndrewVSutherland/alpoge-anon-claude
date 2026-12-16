import P.CurvesOverFunctionFields.AdelicNormedSpaces.ExpExpPos

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField SpanApplyCoeMaxTheory
open scoped NNReal

theorem meanDegree_3 : FinrankConditionCutOutInWeight_5 := by
  intro hA hG pderivInProof_11 argumentInProof_3 naturalInProof_50 hLoc bothInProof_6 L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT hH
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB (V × V') (Fin r → Ω) (Fin r → Ω)
  obtain ⟨linearIndependentInProof_55, -⟩ := naturalInProof_50 L Ω t hB N σ V V' r j ν ν' e hT
  have hLocIdentity_24 := hLoc L Ω t hB N σ V V' r j ν ν' e hT
  have subgroupInProof_125 := bothInProof_6 L Ω t hB N σ V V' r j ν ν' e hT
  obtain ⟨C, hC⟩ := univLeAdd hT.ind
  obtain ⟨C', hMaxEqLeMaxRight_5⟩ := univLeAdd linearIndependentInProof_55
  have hC' : ∀ a : Fin r → Ω, C' (∑ i, a i • j (e i)) = a := hMaxEqLeMaxRight_5
  set f : V × V' →ₗ[Ω] (Fin r → Ω) := C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V' with hf
  have hSubIdentity_32 : ∀ p, f p = C p.1 - C' p.2 := fun p => rfl
  have hmemE : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmemJ : ∀ a : Fin r → Ω, ∑ i, a i • j (e i) ∈ Submodule.span Ω (Set.range (j ∘ e)) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hValuationIff_2 : ∀ a : Fin r → Ω,
      ∑ i, a i • (e i, j (e i)) ∈ Submodule.span Ω (Set.range fun i => (e i, j (e i))) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have interInProof_2 : both Ω j e ⊓ LinearMap.ker f = Submodule.span Ω (Set.range fun i => (e i, j (e i))) := by
    apply le_antisymm
    · rintro p ⟨hp, hk⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
      simp only [Function.comp_apply] at ha'
      have hk' : f p = 0 := LinearMap.mem_ker.mp hk
      rw [hSubIdentity_32, ← ha, ← ha', hC, hC', sub_eq_zero] at hk'
      have hp' : p = ∑ i, a i • (e i, j (e i)) := by
        rw [sumIdentity_265]
        exact Prod.ext ha.symm (by rw [hk', ha'])
      rw [hp']
      exact hValuationIff_2 a
    · intro p hp
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
      rw [sumIdentity_265]
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hmemE a, hmemJ a⟩, LinearMap.mem_ker.mpr ?_⟩
      rw [hSubIdentity_32, hC, hC', sub_self]
  have hDb : Submodule.span Ω (Set.range fun i => (e i, j (e i))) ≤ both Ω j e := interInProof_2 ▸ inf_le_left
  refine ⟨?_, ?_⟩
  · have hsurj : (both Ω j e).map f = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.mem_map.mpr ⟨(∑ i, y i • e i, 0),
        Submodule.mem_prod.mpr ⟨hmemE y, Submodule.zero_mem _⟩, ?_⟩
      rw [hSubIdentity_32, hC, map_zero, sub_zero]
    have hInjectiveGt : (fun b => logLeNatAbs (expExpPos_2 N σ b)) = arithmeticPair N σ := funext fun b => expIdentityEq b
    have hle := hD.map_le (expLenTagIdentity N σ j ν ν' e) (fun b x => univSup b.1 x) f (both Ω j e)
      (fun b => expExpPos_2 N σ b) subgroupInProof_125.1 (by rw [hsurj]; exact univSupGt)
      (fun b => valuePos_136 b) (by rw [hInjectiveGt]; exact (pderivInProof_11 L Ω t hB N).1 σ hT.atTopAlgebraMap)
      (fun b v hvImpl => univSupLeMul_2 hM hG hT hH hC hC' b (hLocIdentity_24 b).1 v hvImpl)
    rw [hsurj, univSupEqZero hA hB, finrank_top, Module.finrank_fin_fun, interInProof_2, hInjectiveGt, subgroupInProof_125.2.1] at hle
    linarith
  · intro W' hW'
    have hsizeInProof_2 : W' ≤ both Ω j e := hW'.trans hDb
    have hCutEqMin := (argumentInProof_3 L Ω t hB (V × V') (expLenTagIdentity N σ j ν ν' e) W' (hD.sub _ _ _ subgroupInProof_125.1 hsizeInProof_2)).2.2.1 0 ?_
    · simpa using hCutEqMin
    intro v hvImpl hNeInProof
    have hvb := hsizeInProof_2 hvImpl
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hW' hvImpl)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hc
      apply hNeInProof
      simp [not_exists] at hc
      simp [hc]
    have hLogBound_36 := (hD.line (expLenTagIdentity N σ j ν ν' e) (both Ω j e) _ subgroupInProof_125.1 hvb hNeInProof).1
    have hprodImpl := hM.product (a k) hk
    refine (hM.vInProof.mono hM.both hLogBound_36 hprodImpl.1 fun b => ?_).trans_eq hprodImpl.2
    refine negLeNegIffLogLeLogLe (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hk)) ?_
    calc b.1 (a k) ≤ ν b (∑ l, a l • e l) := hH b a k
      _ = ν b (∑ i, a i • (e i, j (e i))).1 := by rw [sumIdentity_265]
      _ ≤ ν b (∑ i, a i • (e i, j (e i))).1 ⊔ ν' b (∑ i, a i • (e i, j (e i))).2 := le_sup_left
      _ ≤ expLenTagIdentity N σ j ν ν' e b (∑ i, a i • (e i, j (e i))) := ((hLocIdentity_24 b).2.2.2 _ hvb).1

end Arithmetic.FunctionFieldCurves.Pair
