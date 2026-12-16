import P.CurvesOverFunctionFields.AdelicNormedSpaces.Matrix
import P.CurvesOverFunctionFields.AdelicNormedSpaces.SubBound

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory

open Module IntermediateField
open scoped NNReal

section Frames

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}

theorem UnivSupCondition.addBound_9 (hf : UnivSupCondition b ν f) (a : Fin r → Ω) (i : Fin r) : b (a i) ≤ ν (∑ l, a l • f l) := by
  rw [hf]
  exact Finset.le_sup (f := fun l => b (a l)) (Finset.mem_univ i)

theorem sumIdentity_345 (hf : UnivSupCondition b ν f) (hf' : UnivSupCondition b ν' f') {p : V × V'}
    (h1 : p.1 ∈ Submodule.span Ω (Set.range f)) (h2 : p.2 ∈ Submodule.span Ω (Set.range f')) {s : ℝ≥0}
    (hs : ν p.1 ⊔ ν' p.2 ≤ s) (hs1 : s ≤ 1) :
    ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧ ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ s := by
  obtain ⟨a, ha⟩ := UnivSupCondition.yMemSubmodule_2 p.1 h1
  obtain ⟨x, hx⟩ := UnivSupCondition.yMemSubmodule_2 p.2 h2
  refine ⟨a, x, Prod.ext ha hx, fun i => ?_⟩
  have hai : b (a i) ≤ s := by
    have := UnivSupCondition.addBound_9 hf a i
    rw [← ha] at this
    exact this.trans (le_sup_left.trans hs)
  have hxi : b (x i) ≤ s := by
    have := UnivSupCondition.addBound_9 hf' x i
    rw [← hx] at this
    exact this.trans (le_sup_right.trans hs)
  exact ⟨hxi.trans hs1, (b.map_sub _ _).trans (max_le hai hxi)⟩

end Frames

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : GenElimCondition L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0} {e : Fin r → V}

theorem tagIdentityIffSubmodule {b : FieldPointAbsoluteValueStrictData L t} {p : V × V'} :
    p ∈ tagIdentity_2 N σ j ν ν' e b ↔ (p.1 ∈ totalDegreeEqAeval N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1) ∨
      (p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
        ((ν b p.1 ⊔ ν' b p.2 : ℝ≥0) : ℝ) ≤ Real.exp (-arithmeticPair N σ b)) :=
  Iff.rfl

theorem submoduleInclusion_8 : totalDegreeEqAeval N e ⊆ Submodule.span Ω (Set.range e) := by
  rintro _ ⟨g, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem submoduleMembership_75 (htwImpl : ValuationFilterCondition_2 N σ j ν ν' e) {v : V} (hvImpl : v ∈ Submodule.span Ω (Set.range e)) :
    j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hvImpl
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [htwImpl.heightConjectureIffRoot]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem tagIdentitySubsetBoth (htwImpl : ValuationFilterCondition_2 N σ j ν ν' e) (b : FieldPointAbsoluteValueStrictData L t) :
    tagIdentity_2 N σ j ν ν' e b ⊆ both Ω j e := by
  intro p hp
  rcases tagIdentityIffSubmodule.mp hp with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -⟩
  · have hvImpl := submoduleInclusion_8 h1
    exact Submodule.mem_prod.mpr ⟨hvImpl, h2 ▸ submoduleMembership_75 htwImpl hvImpl⟩
  · exact Submodule.mem_prod.mpr ⟨h1, h2⟩

theorem submoduleEqBoth_2 {b : FieldPointAbsoluteValueStrictData L t} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}
    (hfsImpl : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e))
    (submoduleSpanInProof_56 : Submodule.span Ω (Set.range f') = Submodule.span Ω (Set.range (j ∘ e)))
    (hexpImpl : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-arithmeticPair N σ b)) (hlg : logLeNatAbs (b.1 w) = arithmeticPair N σ b)
    (key : Submodule.span Ω (tagIdentity_2 N σ j ν ν' e b) =
        (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      PeriodPairMatrixPrimData b.1 (expLen b.1 (tagIdentity_2 N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expLen b.1 (tagIdentity_2 N σ j ν ν' e b))
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * logLeNatAbs (b.1 w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν b p.1 ⊔ ν' b p.2 ≤ expLen b.1 (tagIdentity_2 N σ j ν ν' e b) p ∧
          b.1 w * expLen b.1 (tagIdentity_2 N σ j ν ν' e b) p ≤ ν b p.1 ⊔ ν' b p.2) :
    Submodule.span Ω (tagIdentity_2 N σ j ν ν' e b) = both Ω j e ∧ PeriodPairMatrixPrimData b.1 (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (expLenTagIdentity N σ j ν ν' e b) (both Ω j e) = r * arithmeticPair N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ expLenTagIdentity N σ j ν ν' e b p ∧
        Real.exp (-arithmeticPair N σ b) * expLenTagIdentity N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have eReal_13 : both Ω j e = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) := by
    rw [hfsImpl, submoduleSpanInProof_56]
    rfl
  obtain ⟨k1Impl, k2Impl, k3, k4⟩ := key
  rw [eReal_13]
  unfold expLenTagIdentity
  refine ⟨k1Impl, k2Impl, ?_, fun p hp => ⟨(k4 p hp).1, ?_⟩⟩
  · rw [← hlg]
    exact k3
  · rw [← hexpImpl]
    exact_mod_cast (k4 p hp).2

end Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory
