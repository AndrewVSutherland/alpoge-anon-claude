import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairBothTheory

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {n : ℕ}

theorem vEqZero_39 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin n → V} (h : UnivSupCondition b ν e) {v : V}
    (hvImpl : v ∈ Submodule.span Ω (Set.range e)) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hvImpl
  rw [h] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hle : b (a i) ≤ Finset.univ.sup fun j => b (a j) :=
      Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem valuePos_123 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : PeriodPairMatrixPrimData b ν W) {v : V}
    (hvImpl : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  exact pos_iff_ne_zero.mpr fun hz => h0 (vEqZero_39 he (hs ▸ hvImpl) hz)

theorem aIdentity_61 {e : Fin n → V} (he : LinearIndependent Ω e) {a a' : Fin n → Ω}
    (h : ∑ i, a i • e i = ∑ i, a' i • e i) : a = a' := by
  have h0 := Fintype.linearIndependent_iff.mp he (a - a')
    (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext i
  exact sub_eq_zero.mp (h0 i)

theorem expLenBound_2 {G : Type} [FunLike G Ω Ω] [RingHomClass G Ω Ω] {b b' : Valuation Ω ℝ≥0} (γ : G)
    (hb : ∀ x, b' x = b (γ x)) {e : Fin n → V} (he : LinearIndependent Ω e) {A A' : Set V}
    (hA' : A' ⊆ Submodule.span Ω (Set.range e))
    (hmapImpl : ∀ a : Fin n → Ω, ∑ i, a i • e i ∈ A' → ∑ i, γ (a i) • e i ∈ A) (a : Fin n → Ω)
    (hvImpl : ∑ i, a i • e i ∈ Submodule.span Ω A') :
    expLen b A (∑ i, γ (a i) • e i) ≤ expLen b' A' (∑ i, a i • e i) := by
  obtain ⟨m, c, q, hq⟩ := Submodule.mem_span_set'.mp hvImpl
  unfold expLen
  refine le_csInf ⟨Finset.univ.sup fun k => b' (c k), m, c, fun k => q k, fun k => (q k).2,
    fun k => Finset.le_sup (f := fun k => b' (c k)) (Finset.mem_univ k), hq.symm⟩ ?_
  rintro s ⟨m, c, q, hqA, hcs, hsum⟩
  have hd : ∀ k, ∃ d : Fin n → Ω, q k = ∑ i, d i • e i := fun k => by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hA' (hqA k))
    exact ⟨d, hd.symm⟩
  choose d hd using hd
  have ha : a = fun i => ∑ k, c k * d k i := by
    apply aIdentity_61 he
    rw [hsum]
    simp_rw [hd, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine csInf_le (OrderBot.bddBelow _) ⟨m, fun k => γ (c k), fun k => ∑ i, γ (d k i) • e i,
    fun k => hmapImpl (d k) (hd k ▸ hqA k), fun k => by rw [← hb]; exact hcs k, ?_⟩
  rw [ha]
  simp_rw [map_sum, map_mul, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Arithmetic.FunctionFieldCurves.Pair.PairBothTheory
