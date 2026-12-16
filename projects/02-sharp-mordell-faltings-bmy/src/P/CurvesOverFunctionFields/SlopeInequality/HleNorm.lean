import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

namespace PairAnalyticOnNhdCondition
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem sumIdentity_670 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {g : Fin r → V} (hg : UnivSupCondition b ν g)
    {v : V} (hvImpl : v ∈ Submodule.span k (Set.range g)) (h1 : ν v ≤ 1) :
    ∃ a : Fin r → k, (∀ i, b (a i) ≤ 1) ∧ v = ∑ i, a i • g i := by
  obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 (e := g) v hvImpl
  exact ⟨a, fun i => (sumBound_8 hg a i).trans h1, rfl⟩

theorem submoduleBound_106 {r : ℕ} {f : Fin r → V} {c : Fin r → k} (hc : ∀ i, c i ≠ 0) :
    Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range fun i => c i • f i) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have : f i = (c i)⁻¹ • (c i • f i) := by rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem coeffNeZero_7 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {f : Fin r → V} {c : Fin r → k}
    (h : UnivSupCondition b ν fun i => c i • f i) (i : Fin r) : c i ≠ 0 := by
  intro h0
  have h1 := oneIdentity_23 h i
  simp only [h0, zero_smul] at h1
  rw [valueEqZero_341 h] at h1
  exact zero_ne_one h1

theorem sumIdentity_820 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {W : Submodule k V}
    {W' : Submodule k V'} {r r' : ℕ} {g : Fin r → V} {g' : Fin r' → V'} (hg : UnivSupCondition b ν g) (hg' : UnivSupCondition b ν' g')
    (hW : W ≤ Submodule.span k (Set.range g)) (hW' : W' ≤ Submodule.span k (Set.range g'))
    {s : V ⊗[k] V'} (hs : s ∈ sumsImpl k (tailGt ν W) (tailGt ν' W')) :
    ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧ s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l') := by
  refine addSubgroupClosureInduction (p := fun s => ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧
    s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l')) ?_ ?_ ?_ ?_ hs
  · intro u hu q hq
    obtain ⟨a, ha, rfl⟩ := sumIdentity_670 hg (hW hu.1) hu.2
    obtain ⟨a', ha', rfl⟩ := sumIdentity_670 hg' (hW' hq.1) hq.2
    refine ⟨fun l l' => a l * a' l', fun l l' => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha l) (ha' l')
    · rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
  · exact ⟨0, fun _ _ => by simp, by simp⟩
  · rintro s t ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩
    refine ⟨β + β', fun l l' => (Valuation.map_add b _ _).trans (max_le (hβ l l') (hβ' l l')), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro s ⟨β, hβ, rfl⟩
    refine ⟨-β, fun l l' => by simpa using hβ l l', ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

end PairAnalyticOnNhdCondition

theorem hleNorm : ArithmeticConditionInterCondition := by
  intro hA k V V' _ _ _ _ _ b ν μ ν' μ' W W' hν hμ hν' hμ' hle hle' s hs hs0
  obtain ⟨r, f, c, hspImpl, hfμ, hgν, -⟩ := (hA.norm k V V' b).common μ ν W hμ hν
  obtain ⟨r', f', c', hspImpl_2, hHspNorm, hHspNorm_2, -⟩ := (hA.norm k V' V b).common μ' ν' W' hμ' hν'
  have hc := PairAnalyticOnNhdCondition.coeffNeZero_7 hgν
  have hc' := PairAnalyticOnNhdCondition.coeffNeZero_7 hHspNorm_2
  have hfW : ∀ l, f l ∈ W := fun l => hspImpl ▸ Submodule.subset_span ⟨l, rfl⟩
  have hHspIdentity : ∀ l, f' l ∈ W' := fun l => hspImpl_2 ▸ Submodule.subset_span ⟨l, rfl⟩
  have hcb : ∀ l, b (c l) ≤ 1 := fun l => by
    calc b (c l) = μ (c l • f l) := (singleSumEqSingleEq hfμ _ _).symm
      _ ≤ ν (c l • f l) := hle _ (W.smul_mem _ (hfW l))
      _ = 1 := oneIdentity_23 hgν l
  have hCoeffDistinct_2 : ∀ l, b (c' l) ≤ 1 := fun l => by
    calc b (c' l) = μ' (c' l • f' l) := (singleSumEqSingleEq hHspNorm _ _).symm
      _ ≤ ν' (c' l • f' l) := hle' _ (W'.smul_mem _ (hHspIdentity l))
      _ = 1 := oneIdentity_23 hHspNorm_2 l
  have hW : W ≤ Submodule.span k (Set.range fun i => c i • f i) := by
    rw [← hspImpl]; exact PairAnalyticOnNhdCondition.submoduleBound_106 hc
  have hW' : W' ≤ Submodule.span k (Set.range fun i => c' i • f' i) := by
    rw [← hspImpl_2]; exact PairAnalyticOnNhdCondition.submoduleBound_106 hc'
  obtain ⟨β, hβ, hSDistinct⟩ := PairAnalyticOnNhdCondition.sumIdentity_820 hgν hHspNorm_2 hW hW' hs
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → Fin r' → k, ∀ l l', δ l l' = β l l' * (c l * c' l') := ⟨_, fun _ _ => rfl⟩
  have hsδ : s = ∑ l, ∑ l', δ l l' • (f l ⊗ₜ[k] f' l') := by
    rw [hSDistinct]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [hδ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1
    ring
  have hNeInProof : ∃ l l', δ l l' ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [hsδ]
    simp [h]
  obtain ⟨l1, hLogNonnegIdentity, hl1Impl⟩ := hNeInProof
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun p : Fin r × Fin r' => b (δ p.1 p.2))
    ⟨(l1, hLogNonnegIdentity), Finset.mem_univ _⟩
  have hc0 : δ p0.1 p0.2 ≠ 0 := by
    intro h0
    have := hp0 (l1, hLogNonnegIdentity) (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hl1Impl ((Valuation.zero_iff b).1 (le_antisymm this zero_le))
  have hValuationDistinct_2 : b (δ p0.1 p0.2) ≠ 0 := (Valuation.ne_zero_iff b).2 hc0
  have hνf : ∀ l, ν (f l) = b (c l)⁻¹ := fun l => by
    have := singleSumEqSingleEq hgν (c l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc l), one_smul] at this
    exact this
  have hSmulTmul : ∀ l, ν' (f' l) = b (c' l)⁻¹ := fun l => by
    have := singleSumEqSingleEq hHspNorm_2 (c' l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc' l), one_smul] at this
    exact this
  refine ⟨r, r', f, f', fun l l' => δ l l' / δ p0.1 p0.2, δ p0.1 p0.2, hfW, hHspIdentity, hfμ, hHspNorm, hc0, ?_, ?_,
    ⟨p0.1, p0.2, ?_⟩, ?_⟩
  · rw [hsδ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  · intro l l'
    dsimp only
    rw [map_div₀]
    exact div_le_one_of_le₀ (hp0 (l, l') (Finset.mem_univ _)) zero_le
  · dsimp only
    rw [div_self hc0, map_one]
  · intro l l' h1
    dsimp only at h1
    rw [map_div₀, div_eq_one_iff_eq hValuationDistinct_2] at h1
    have hbl : b (c l) ≠ 0 := (Valuation.ne_zero_iff b).2 (hc l)
    have hbl' : b (c' l') ≠ 0 := (Valuation.ne_zero_iff b).2 (hc' l')
    constructor
    · rw [← h1, hνf, hδ, map_mul, map_mul, map_inv₀, mul_comm (b (c l)), ← mul_assoc, mul_inv_cancel_right₀ hbl]
      exact mul_le_one' (hβ l l') (hCoeffDistinct_2 l')
    · rw [← h1, hSmulTmul, hδ, map_mul, map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel_right₀ hbl']
      exact mul_le_one' (hβ l l') (hcb l)

end Arithmetic.FunctionFieldCurves.SlopeInequality
