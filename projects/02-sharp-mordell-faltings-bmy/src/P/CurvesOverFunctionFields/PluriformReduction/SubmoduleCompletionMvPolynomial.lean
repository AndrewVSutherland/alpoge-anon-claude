import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem valuationInProof_106.infinitePlaceLeLogHeight {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : PeriodPairMatrixPrimData b ν W) {κ : Type} [Fintype κ] (c : κ → Ω) (q : κ → V) (s : ℝ≥0)
    (hc : ∀ i, b (c i) ≤ s) (hq : ∀ i, q i ∈ W ∧ ν (q i) ≤ 1) : ν (∑ i, c i • q i) ≤ s := by
  obtain ⟨r, e, rfl, hon⟩ := h
  choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq i).1
  rw [show ∑ i, c i • q i = ∑ j, (∑ i, c i * x i j) • e j by
    simp only [← hx, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm, hon]
  refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (((sumBound_8 hon).2 _ j).trans (hx i ▸ (hq i).2))).trans (hc i)

theorem submoduleCompletionMvPolynomial_2 : GroundCondition_2 := by
  intro submoduleCompletion isHomogeneousIdentity nlImpl hb L Ω F _ _ _ _ _ _ t ht hg C n hn b q hq
  have mvPolynomialInProof_19 : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.heightConjectureIffRoot, Algebra.smul_def]
  have one : ∀ n b, ∀ q ∈ C.X.R n 0, (∀ γ, C.ρ γ q = q) → C.ν n b q ≤ 1 → C.hat n b q ≤ 1 := fun n b q h1 h2 h3 =>
    csInf_le' ⟨1, fun _ => 1, fun _ => q, fun _ => ⟨h1, h2, h3⟩, by simp, by simp⟩
  obtain ⟨r, e, he, inv, le1Impl, hon, rat⟩ := hb L Ω F t ht hg C b n hn
  have em : ∀ j, e j ∈ C.X.R n 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq)
  refine ⟨valuationInProof_106.infinitePlaceLeLogHeight (nlImpl L Ω F t ht hg C b n hn).1 _ _ _ ((sumBound_8 hon).2 x) fun j => ⟨em j, le1Impl j⟩, fun h => ?_,
    fun γ b' h => ?_, fun n' hn' q' hq' => ?_⟩
  · rw [hon]
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, zero_mem _, by simp [h0]⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ h0 fun j => b.1 (x j)
      exact ⟨_, rat x h j, hj⟩
  · have mv : ∀ q, C.ν n b' q = C.ν n b (C.ρ γ q) :=
      (isHomogeneousIdentity Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.heightConjectureIffRoot γ⟩ (C.fix γ)).2.2 n b.1 b'.1 h
    obtain ⟨r', e', heImpl, inv', hHeInv, existsBoundOfContinuousOn, -⟩ := hb L Ω F t ht hg C b' n hn
    refine ⟨mv _, le_antisymm ?_ ?_⟩
    · simp only [map_sum, mvPolynomialInProof_19, inv]
      exact valuationInProof_106.infinitePlaceLeLogHeight ⟨_, _, heImpl, existsBoundOfContinuousOn⟩ _ _ _ (fun j => (h _).le.trans ((sumBound_8 hon).2 (fun j => γ (x j)) j))
        fun j => ⟨em j, one n b' _ (em j) (inv · j) (by rw [mv, inv]; exact le1Impl j)⟩
    · obtain ⟨x', hx'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (heImpl.ge hq)
      have em' : ∀ j, e' j ∈ C.X.R n 0 := fun j => heImpl ▸ Submodule.subset_span ⟨j, rfl⟩
      rw [← hx']
      simp only [map_sum, mvPolynomialInProof_19, inv']
      exact valuationInProof_106.infinitePlaceLeLogHeight ⟨_, _, he, hon⟩ _ _ _ (fun j => (h _).ge.trans ((sumBound_8 existsBoundOfContinuousOn).2 x' j))
        fun j => ⟨em' j, one n b _ (em' j) (inv' · j) (by rw [← inv' γ, ← mv]; exact hHeInv j)⟩
  · obtain ⟨r', e', heImpl, inv', hHeInv, existsBoundOfContinuousOn, -⟩ := hb L Ω F t ht hg C b n' hn'
    obtain ⟨r₂, e₂, he₂, -, -, hExchange, -⟩ := hb L Ω F t ht hg C b (n + n') (by omega)
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (heImpl.ge hq')
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [smul_mul_smul_comm]
    refine valuationInProof_106.infinitePlaceLeLogHeight ⟨_, _, he₂, hExchange⟩ _ _ _ (fun y => ?_) fun y => ?_
    · rw [map_mul]
      exact mul_le_mul' ((sumBound_8 hon).2 x _) ((sumBound_8 existsBoundOfContinuousOn).2 x' _)
    · obtain ⟨h1, h2⟩ := (nlImpl L Ω F t ht hg C b n hn).2 n' hn' _ (em y.1) _
        (heImpl ▸ Submodule.subset_span ⟨y.2, rfl⟩ : e' y.2 ∈ _)
      exact ⟨h1, one _ b _ h1 (fun γ => by rw [map_mul, inv, inv']) (h2.trans (mul_le_one' (le1Impl _) (hHeInv _)))⟩

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
