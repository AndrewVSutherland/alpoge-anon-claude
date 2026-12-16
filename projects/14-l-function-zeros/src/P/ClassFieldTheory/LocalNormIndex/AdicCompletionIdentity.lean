import Mathlib
import P.ClassFieldTheory.LocalNormIndex.IsUnit
import P.ClassFieldTheory.LocalNormIndex.YMemAdd

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem wBound_5 (γ : WithZero (Multiplicative ℤ)) : ∃ n : ℤ, γ ≤ withZeroMultiplicative_2 (-n) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨Multiplicative.toAdd g, le_of_eq ?_⟩
    simp [withZeroMultiplicative_2]

private theorem unfoldWithZeroLe (a b : ℤ) (h : a ≤ b) : withZeroMultiplicative_2 (-a) ≤ withZeroMultiplicative_2 (-b) := by
  unfold withZeroMultiplicative_2
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))

private theorem tendstoIdentity (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K)
    (k : ℤ) : ∃ a : K, Valued.v (y - algebraMap K (v.adicCompletion K) a) ≤ withZeroMultiplicative_2 k := by
  obtain ⟨b, hb⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v (withZeroMultiplicative_2 k)
  have hb0Impl : Valued.v b ≠ 0 := by
    rw [hb]; exact WithZero.coe_ne_zero
  have hr : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).restrict b ≠ 0 :=
    ((Valuation.restrict_pos_iff _ b).mpr (zero_lt_iff.mpr hb0Impl)).ne'
  have hS : {z : v.adicCompletion K | Valued.v (z - y) < Valued.v b} ∈ nhds y := by
    rw [Valued.mem_nhds]
    exact ⟨Units.mk0 _ hr, fun z hz => (Valuation.restrict_lt_iff _).mp hz⟩
  obtain ⟨a, ha⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := K) (v := v)).mem_nhds hS
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) a - y) < Valued.v b := ha
  rw [Valuation.map_sub_swap, ← hb]
  exact ha'.le

theorem adicCompletionIdentity_2 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ weierstrassPIdentity K M v α i → y ∈ weierstrassPIdentity K M v α j →
      x * y ∈ weierstrassPIdentity K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (x : (v.adicCompletion K ⊗[K] M)ˣ) :
    ∃ y : Mˣ, ∃ w ∈ subgroupAdicCompletion K M v α j,
      (x : (v.adicCompletion K ⊗[K] M)) = (1 ⊗ₜ[K] (y : M)) * (w : (v.adicCompletion K ⊗[K] M)) := by
  classical
  obtain ⟨B, hB, submoduleSpanInProof_52⟩ := adicCompletionIffValued (K := K) (M := M) (v := v) α hα
  choose n hn using fun τ => wBound_5
    (Valued.v (B.repr ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) τ))
  obtain ⟨N, hN⟩ := Finite.exists_le n
  have levelInProof_20 : ((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) ∈
      weierstrassPIdentity K M v α (-N) :=
    (submoduleSpanInProof_52 _ _).2 fun τ => (hn τ).trans (unfoldWithZeroLe _ _ (hN τ))
  choose a ha using fun τ => tendstoIdentity v (B.repr (x : v.adicCompletion K ⊗[K] M) τ) (j + N + c)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : M, y₀ = ∑ τ, a τ • τ α := ⟨_, rfl⟩
  have hx : (x : v.adicCompletion K ⊗[K] M) =
      ∑ τ, B.repr (x : v.adicCompletion K ⊗[K] M) τ ⊗ₜ[K] τ α := by
    conv_lhs => rw [← B.sum_repr (x : v.adicCompletion K ⊗[K] M)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hy : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ =
      ∑ τ, algebraMap K (v.adicCompletion K) (a τ) ⊗ₜ[K] τ α := by
    rw [hy₀, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  have hδ : (x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀ ∈ weierstrassPIdentity K M v α (j + N + c) := by
    rw [hy]
    nth_rewrite 1 [hx]
    rw [← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    rw [← TensorProduct.sub_tmul]
    exact AddSubgroup.subset_closure ⟨_, τ, ha τ, rfl⟩
  have hm := hmul _ _ _ _ levelInProof_20 hδ
  have hidx : -N + (j + N + c) - (c : ℤ) = j := by ring
  rw [hidx] at hm
  obtain ⟨w', hw'⟩ : ∃ w' : v.adicCompletion K ⊗[K] M, w' = 1 +
      -(((x⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) *
        ((x : v.adicCompletion K ⊗[K] M) - 1 ⊗ₜ[K] y₀)) := ⟨_, rfl⟩
  have hu : IsUnit w' := by
    rw [hw']
    exact isUnitInProof_28 α hα c hmul j hj _ (neg_mem hm)
  have hxw : (1 : v.adicCompletion K) ⊗ₜ[K] y₀ = (x : v.adicCompletion K ⊗[K] M) * w' := by
    rw [hw', mul_add, mul_one, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
    abel
  have hy0 : y₀ ≠ 0 := by
    intro h0
    rw [h0, TensorProduct.tmul_zero] at hxw
    have hIsUnitIdentity_6 : IsUnit (0 : v.adicCompletion K ⊗[K] M) := hxw ▸ (x.isUnit.mul hu)
    have h01Impl : (0 : v.adicCompletion K ⊗[K] M) = 1 := isUnit_zero_iff.mp hIsUnitIdentity_6
    apply B.ne_zero (1 : Gal(M/K))
    rw [← mul_one (B 1), ← h01Impl, mul_zero]
  refine ⟨Units.mk0 y₀ hy0, hu.unit⁻¹, ?_, ?_⟩
  · refine inv_mem (Subgroup.subset_closure ?_)
    show ((hu.unit : (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) - 1 ∈ weierstrassPIdentity K M v α j
    rw [IsUnit.unit_spec, hw', add_sub_cancel_left]
    exact neg_mem hm
  · rw [Units.val_mk0, hxw]
    exact (Units.mul_inv_cancel_right (x : v.adicCompletion K ⊗[K] M) hu.unit).symm

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
