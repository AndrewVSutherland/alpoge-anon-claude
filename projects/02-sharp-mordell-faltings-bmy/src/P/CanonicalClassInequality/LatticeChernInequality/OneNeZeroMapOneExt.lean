import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace oneNeZeroMapOne

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y]

def gramEqDet (S : Finset Y) : (S → Ω) →ₗ[Ω] Y := Fintype.linearCombination Ω fun x : S => (x : Y)

def dNotMemAdjoin (b : Valuation Ω ℝ≥0) (S : Finset Y) (z : S → Ω) : ℝ≥0 := Finset.univ.sup fun j => b (z j)

def ext (S : Finset Y) (v : S → Ω) (y : Y) : Ω := if h : y ∈ S then v ⟨y, h⟩ else 0

omit [AddCommGroup Y] [Module Ω Y] in
theorem aEqB (S : Finset Y) (v : S → Ω) {s : Y} (hs : s ∈ S) : ext S v s = v ⟨s, hs⟩ := by
  simp [ext, hs]

theorem sum_ext (S : Finset Y) (v : S → Ω) : ∑ s ∈ S, ext S v s • s = gramEqDet S v := by
  rw [gramEqDet, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by rw [aEqB S v x.2]

omit [AddCommGroup Y] [Module Ω Y] in
theorem leCiSupFiniteRangeLe (b : Valuation Ω ℝ≥0) (S : Finset Y) (v : S → Ω) (j : S) : b (v j) ≤ dNotMemAdjoin b S v :=
  Finset.le_sup (f := fun j => b (v j)) (Finset.mem_univ j)

theorem algebraMapIdentity_56 (S : Finset Y) : (⊤ : Submodule Ω (S → Ω)).map (gramEqDet S) = .span Ω (S : Set Y) := by
  rw [Submodule.map_top, gramEqDet, Fintype.range_linearCombination]
  congr 1
  ext y
  simp

theorem le (b : Valuation Ω ℝ≥0) (S : Finset Y) (c : Y → Ω) (r : ℝ≥0) (h : ∀ s ∈ S, b (c s) ≤ r) :
    expLen b (S : Set Y) (∑ s ∈ S, c s • s) ≤ r := by
  refine csInf_le (OrderBot.bddBelow _) ⟨S.card, fun i => c (S.equivFin.symm i),
    fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
    fun i => h _ (S.equivFin.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp S.equivFin.symm]

theorem eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (φ : Y) (v : S → Ω) (hvImpl : gramEqDet S v = φ)
    (hq : dNotMemAdjoin b S v = adjoinRootMaximalIdeal (dNotMemAdjoin b S) (gramEqDet S) ⊤ φ) :
    expLen b (S : Set Y) φ = adjoinRootMaximalIdeal (dNotMemAdjoin b S) (gramEqDet S) ⊤ φ := by
  apply le_antisymm
  · rw [← hq, ← hvImpl, ← sum_ext]
    exact le b S _ _ fun s hs => by rw [aEqB S v hs]; exact leCiSupFiniteRangeLe b S v _
  · refine le_csInf ⟨dNotMemAdjoin b S v, S.card, fun i => v (S.equivFin.symm i),
      fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
      fun i => leCiSupFiniteRangeLe b S v _, ?_⟩ ?_
    · rw [← hvImpl, gramEqDet, Fintype.linearCombination_apply, ← Equiv.sum_comp S.equivFin.symm]
    · rintro s ⟨n, c, q, hqS, hc, hs⟩
      let g : Fin n → S := fun i => ⟨q i, hqS i⟩
      let w : S → Ω := fun x => ∑ i with g i = x, c i
      have hw : gramEqDet S w = φ := by
        rw [hs, gramEqDet, Fintype.linearCombination_apply, ← Finset.sum_fiberwise Finset.univ g]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      have hmem : dNotMemAdjoin b S w ∈ {s | ∃ v ∈ (⊤ : Submodule Ω (S → Ω)), gramEqDet S v = φ ∧ dNotMemAdjoin b S v = s} :=
        ⟨w, Submodule.mem_top, hw, rfl⟩
      refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
      exact Finset.sup_le fun x _ => b.map_sum_le fun i _ => hc i

end oneNeZeroMapOne

theorem oneNeZeroMapOne : FinrankConditionCutOutInWeight := by
  intro hB hD L Ω _ _ _ t ht Y _ _ S
  have heightLeFinrank : ∀ j : S, CardNatAbsCondition (fun _ : FieldPointAbsoluteValueStrictData L t => (1 : ℝ≥0)) := fun _ =>
    ⟨fun b => ⟨1, one_ne_zero, map_one b.1⟩, by
      convert (oneNeZeroMap : SubmoduleColIdentityCondition (0 : FieldPointAbsoluteValueStrictData L t → ℝ)) using 1
      funext b
      simp [logLeNatAbs]⟩
  have hA := (hD L Ω t ht S (fun _ _ => 1) heightLeFinrank).1
  have hd : ∀ b : FieldPointAbsoluteValueStrictData L t, wittVector_3 (fun (_ : S) _ => (1 : ℝ≥0)) b = oneNeZeroMapOne.dNotMemAdjoin b.1 S := by
    intro b
    funext z
    simp [wittVector_3, oneNeZeroMapOne.dNotMemAdjoin]
  have hA' : SubmoduleSpanCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => oneNeZeroMapOne.dNotMemAdjoin b.1 S) ⊤ := hA.congr fun b z _ => by rw [hd]
  have hkeyImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, ∀ φ ∈ Submodule.span Ω (S : Set Y),
      expLen b.1 (S : Set Y) φ = adjoinRootMaximalIdeal (oneNeZeroMapOne.dNotMemAdjoin b.1 S) (oneNeZeroMapOne.gramEqDet S) ⊤ φ ∧
      ∃ v : S → Ω, oneNeZeroMapOne.gramEqDet S v = φ ∧
        oneNeZeroMapOne.dNotMemAdjoin b.1 S v = adjoinRootMaximalIdeal (oneNeZeroMapOne.dNotMemAdjoin b.1 S) (oneNeZeroMapOne.gramEqDet S) ⊤ φ := by
    intro b φ hφ
    rw [← oneNeZeroMapOne.algebraMapIdentity_56] at hφ
    obtain ⟨v, -, hvImpl, hq⟩ := ((hB.2.norm Ω (S → Ω) Y b.1).realInProof_16 _ _ _ (hA'.1 b)).2 φ hφ
    exact ⟨oneNeZeroMapOne.eq b.1 S φ v hvImpl hq, v, hvImpl, hq⟩
  refine ⟨?_, fun b φ hφ r => ⟨fun h => ?_, ?_⟩⟩
  · have hQ := ((hB.2.degree L Ω t ht (S → Ω) Y Y).parEqShift _ (oneNeZeroMapOne.gramEqDet S) ⊤ hA').1
    rw [oneNeZeroMapOne.algebraMapIdentity_56] at hQ
    exact hQ.congr fun b φ hφ => ((hkeyImpl b φ hφ).1).symm
  · obtain ⟨heq, v, hvImpl, hq⟩ := hkeyImpl b φ hφ
    refine ⟨oneNeZeroMapOne.ext S v, fun s hs => ?_, by rw [oneNeZeroMapOne.sum_ext, hvImpl]⟩
    rw [oneNeZeroMapOne.aEqB S v hs]
    exact (oneNeZeroMapOne.leCiSupFiniteRangeLe b.1 S v _).trans (hq.trans heq.symm ▸ h)
  · rintro ⟨c, hc, rfl⟩
    exact oneNeZeroMapOne.le b.1 S c r hc

end Arithmetic.Parshin.LatticeChernInequality
