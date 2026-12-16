import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem submoduleSpanInProof : FamIndepCondition_2 := by
  intro hB hG L Ω _ _ _ t ht Y _ _ ν U f S hν
  obtain ⟨hgA, hgIImpl⟩ := hG L Ω t ht Y S
  set W : Submodule Ω Y := Submodule.span Ω (S : Set Y) with hW
  let μ : FieldPointAbsoluteValueStrictData L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ expLen b.1 (S : Set Y) p.2
  have hμA : SubmoduleSpanCondition_2 μ (U.prod W) :=
    ((hB.2.degree L Ω t ht Y Y Y).prod ν (fun b => expLen b.1 (S : Set Y)) U W hν hgA).1
  let g : Y × Y →ₗ[Ω] Y := f.coprod LinearMap.id
  have hg : ∀ p : Y × Y, g p = f p.1 + p.2 := fun p => by simp [g]
  have hqA := ((hB.2.degree L Ω t ht (Y × Y) Y Y).parEqShift μ g (U.prod W) hμA).1
  have realInProof_32 : ∀ b, ν b 0 = 0 := by
    intro b
    obtain ⟨r, e, -, hon⟩ := hν.1 b
    have h := hon (fun _ => 0)
    simp only [zero_smul, Finset.sum_const_zero, map_zero] at h
    rw [h]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)
  have hg0 : ∀ b : FieldPointAbsoluteValueStrictData L t, expLen b.1 (S : Set Y) 0 ≤ 0 := fun b =>
    (hgIImpl b 0 W.zero_mem 0).2 ⟨0, by simp, by simp⟩
  have hle : ∀ b (p : Y × Y), p ∈ U.prod W → adjoinRootMaximalIdeal (μ b) g (U.prod W) (g p) ≤ μ b p :=
    fun b p hp => csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl, rfl⟩
  refine ⟨fun b => adjoinRootMaximalIdeal (μ b) g (U.prod W), (U.prod W).map g, hqA, ?_, ?_, ?_⟩
  · intro φ hφ
    have hp : ((φ, 0) : Y × Y) ∈ U.prod W := Submodule.mem_prod.2 ⟨hφ, W.zero_mem⟩
    have hgp : g (φ, 0) = f φ := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    exact this.trans (sup_le le_rfl ((hg0 b).trans (by positivity)))
  · intro s hs
    have hp : ((0, s) : Y × Y) ∈ U.prod W :=
      Submodule.mem_prod.2 ⟨U.zero_mem, Submodule.subset_span hs⟩
    have hgp : g (0, s) = s := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    refine this.trans (sup_le (by rw [realInProof_32]; positivity) ?_)
    refine (hgIImpl b s (Submodule.subset_span hs) 1).2 ⟨fun s' => if s' = s then 1 else 0, ?_, ?_⟩
    · intro s' _
      dsimp only
      split_ifs <;> simp
    · have hs' : s ∈ S := hs
      simp [ite_smul, hs']
  · intro b ψ hψ h1
    have submoduleSpanInProof_52 : PeriodPairMatrixPrimData b.1 (μ b) (U.prod W) := hμA.1 b
    obtain ⟨v, hvImpl, hgvImpl, hq⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).realInProof_16 (μ b) g (U.prod W) submoduleSpanInProof_52).2 ψ hψ
    have hv1 : μ b v ≤ 1 := by rw [hq]; exact h1
    obtain ⟨onePoint_30, hga⟩ := sup_le_iff.1 hv1
    obtain ⟨hvU, hvW⟩ := Submodule.mem_prod.1 hvImpl
    obtain ⟨c, hc, hcs⟩ := (hgIImpl b v.2 hvW 1).1 hga
    exact ⟨v.1, hvU, onePoint_30, c, hc, by rw [← hgvImpl, hg, hcs]⟩

end Arithmetic.Parshin.LatticeChernInequality
