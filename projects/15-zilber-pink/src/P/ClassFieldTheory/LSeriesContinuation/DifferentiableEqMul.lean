import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.SubmoduleIdentity
import P.ClassFieldTheory.LSeriesContinuation.MellinConvergentEqFinrank
import P.ClassFieldTheory.LSeriesContinuation.SummableMemMixedEmbedding
import P.ClassFieldTheory.LSeriesContinuation.DifferentiableEqExp
import P.ClassFieldTheory.LSeriesContinuation.SubmoduleIdentity2
import P.ClassFieldTheory.LSeriesContinuation.ExpPos2

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma normLeMixedEmbedding (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) (B : ℝ)
    (hW : ∀ b, ‖W b‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖mixedEmbeddingFundamentalCone (S : Set K) (fun b ↦ W b * embeddingOfIsReal A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hptImpl : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * embeddingOfIsReal A a * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|Algebra.norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have hLtInProof_10 : ‖embeddingOfIsReal A (a : K)‖ = 1 := by
      unfold embeddingOfIsReal
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold modulusInProof
      split_ifs <;> simp
    rw [norm_mul, norm_mul, hLtInProof_10, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have hSummableIdentity_6 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hptImpl (hsum.mul_left B)
  unfold mixedEmbeddingFundamentalCone
  calc _ ≤ _ := norm_tsum_le_tsum_norm hSummableIdentity_6
    _ ≤ _ := hSummableIdentity_6.tsum_le_tsum hptImpl (hsum.mul_left B)
    _ = _ := tsum_mul_left

open scoped Classical in
theorem differentiableEqMul (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * embeddingOfIsReal A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * gammaNrRealPlaces_2 A s * mixedEmbeddingFundamentalCone (Λ : Set K) (fun a ↦ w a * embeddingOfIsReal A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * gammaNrRealPlaces_2 A s * mixedEmbeddingFundamentalCone (hspanLinearMap (M : Set K))
            (fun b ↦ cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * embeddingOfIsReal A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖mixedEmbeddingFundamentalCone (hspanLinearMap (M : Set K))
            (fun b ↦ cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * embeddingOfIsReal A b) s‖ ≤ C) := by
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (NumberField.Units.rank K + 1) *
    (MeasureTheory.volume (logSpaceInProof K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM hMBound_11 hper hw hunit
  obtain ⟨M', hValueNonneg_63, hM'⟩ := existsFractionalIdeal M hM
  set ŵ := cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with submoduleToAddSubgroup_2
  have hNormIdentity_47 : ∀ b, ‖ŵ b‖ ≤ B := submoduleLeB Λ M w B hw
  have hMulIdentity_350 : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * embeddingOfIsReal A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ hspanLinearMap (M : Set K) := by rw [← hM']; exact hb
    exact submoduleIdentity_96 Λ M hM hMBound_11 A w hper hunit ε b hb'
  obtain ⟨P, hPf, boundedDegree_141, coneInProof_46, hPε, hFundamentalCone_3, hFundamentalCone_2⟩ :=
    submoduleIdentity_172 Λ M hΛ hM hMBound_11 A w B hper hw hunit
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdfImpl : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, hFundamentalCone_3]; exact expPos_7 Λ hΛ w B hw A
  have torsionPoints : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [boundedDegree_141, hFundamentalCone_2, ← hM']; exact expPos_7 M' hValueNonneg_63 ŵ B hNormIdentity_47 A
  have hk : P.k = (Module.finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [coneInProof_46]; simp [finrankCard_3]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [hFundamentalCone_3, hFundamentalCone_2]; simp [explicitBounds_12, hA']
  obtain ⟨E, Ê, hE, toNNRealInProof_27, submoduleSpanInProof_53, hFundamentalCone, hFE, hE0, hHrestIdentity, C, hC⟩ :=
    weakFEPairInProof.differentiableEqExp P (Module.finrank ℚ K) hn A.card hk h0 hdfImpl torsionPoints
  set C1 : ℂ := ((Module.finrank ℚ K * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) with sliceInProof_20
  have hcomapImpl : C1 ≠ 0 := by
    rw [sliceInProof_20]; exact_mod_cast (by positivity : (0 : ℝ) < Module.finrank ℚ K * 2 ^ NumberField.Units.rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, toNNRealInProof_27.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := mellinConvergentEqFinrank Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [submoduleSpanInProof_53 s hs, hPf, hFundamentalCone_3]
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = finrankCard_2 K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := mellinConvergentEqFinrank M' hValueNonneg_63 ŵ B hNormIdentity_47 A hMulIdentity_350 s hs
    simp only
    rw [hFundamentalCone s hs, boundedDegree_141, hFundamentalCone_2, ← hM']
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = finrankCard_2 K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have hIsIntegralEqBy_4 : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, hIsIntegralEqBy_4, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [hE0, hFundamentalCone_3]
    by_cases hA : A = ∅
    · simp only [explicitBounds_12, hA, ite_true, hρ, sliceInProof_20]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [submoduleToAddSubgroup_2]
      ring
    · simp [explicitBounds_12, hA]
  · simp only
    rw [hHrestIdentity, hFundamentalCone_2]
    by_cases hA : A = ∅
    · simp only [explicitBounds_12, hA, ite_true, hρ, sliceInProof_20]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [submoduleToAddSubgroup_2]
      ring
    · simp [explicitBounds_12, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have hCLeSetoidSmul : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have hexpImpl : Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤
        Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCLeSetoidSmul hx)
    have hAddBound_21 : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hAddBound_21 (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := summableMemMixedEmbedding M' hValueNonneg_63 (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact normLeMixedEmbedding M' ŵ B hNormIdentity_47 A s hs hsum

end LSeriesContinuation

end DeductionImpl
