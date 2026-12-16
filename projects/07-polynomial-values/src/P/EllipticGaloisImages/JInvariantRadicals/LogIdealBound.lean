module
public import P.EllipticGaloisImages.JInvariantRadicals.NumberFieldLogIdealCondition
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem valuationLtOne_114 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < vAdd v x) : v.valuation F x < 1 := by
  unfold vAdd at h
  by_cases hx : v.valuation F x = 0
  · rw [hx]
    exact zero_lt_one
  · have h' : WithZero.log (v.valuation F x) < 0 := by omega
    simpa using (WithZero.log_lt_iff_lt_exp hx).1 h'

private theorem oneLtValuation_11 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < -vAdd v x) : 1 < v.valuation F x := by
  unfold vAdd at h
  have hx : v.valuation F x ≠ 0 := by
    intro hx
    rw [hx, WithZero.log_zero] at h
    simp at h
  have h' : (0 : ℤ) < WithZero.log (v.valuation F x) := by omega
  simpa using (WithZero.lt_log_iff_exp_lt hx).1 h'

private theorem vAddIdentity_4 (v : HeightOneSpectrum (𝓞 F)) (x : F) : vAdd v x⁻¹ = -vAdd v x := by
  unfold vAdd
  rw [map_inv₀, WithZero.log_inv]

private theorem vAddEqZero {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : vAdd v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 h
  rw [map_natCast] at h1
  unfold vAdd
  rw [h1]
  simp

private theorem vAddIdentity_43 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : 0 < -vAdd v j) : vAdd v (j - 1728) = vAdd v j := by
  have hj := oneLtValuation_11 h
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    calc v.valuation F (1728 : F) = v.valuation F (algebraMap (𝓞 F) F 1728) := by
          rw [map_ofNat (algebraMap (𝓞 F) F)]
      _ ≤ 1 := HeightOneSpectrum.valuation_le_one (K := F) v (1728 : 𝓞 F)
  unfold vAdd
  rw [Valuation.map_sub_eq_of_lt_left _ (h1728.trans_lt hj)]

private theorem heightOneSpectrumLtVAdd (j : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      0 < -vAdd v j ∨ 0 < vAdd v j ∨ 0 < vAdd v (j - 1728)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) j).union
    ((HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹))).subset ?_
  rintro v (h | h | h)
  · exact Or.inl (oneLtValuation_11 h)
  · refine Or.inr (Or.inl (oneLtValuation_11 ?_))
    rw [vAddIdentity_4]
    omega
  · refine Or.inr (Or.inr (oneLtValuation_11 ?_))
    rw [vAddIdentity_4]
    omega

theorem logIdealBound_4 (j : F) (p M : ℕ) :
    logIdeal_6 (heightOneSpectrum_14 (6 * p) j) + logIdeal_6 (heightOneSpectrum_12 (6 * p) M j) ≤
      heightOneSpectrumVAdd_2 M p j := by
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | vAdd v (6 * p : F) = 0 ∧
      ((0 < -vAdd v j ∧ -vAdd v j < M) ∨ (0 < vAdd v j ∧ ¬ (3 : ℤ) ∣ vAdd v j) ∨
        (0 < vAdd v (j - 1728) ∧ ¬ (2 : ℤ) ∣ vAdd v (j - 1728)))} with hS
  have hcast : ((6 * p : ℕ) : F) = 6 * p := by push_cast; ring
  have hfin : S.Finite := (heightOneSpectrumLtVAdd j).subset (by
    rintro v ⟨-, (h | h | h)⟩
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1))
  have hA : heightOneSpectrum_14 (6 * p) j ⊆ S := by
    rintro v ⟨hvImpl, h⟩
    refine ⟨by rw [← hcast]; exact vAddEqZero hvImpl, ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hB : heightOneSpectrum_12 (6 * p) M j ⊆ S := by
    rintro v ⟨hvImpl, h₁, h₂⟩
    exact ⟨by rw [← hcast]; exact vAddEqZero hvImpl, Or.inl ⟨h₁, h₂⟩⟩
  have hdisj : Disjoint (heightOneSpectrum_14 (6 * p) j) (heightOneSpectrum_12 (6 * p) M j) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h⟩ ⟨-, valuationWithZero_4, -⟩
    have hsub := vAddIdentity_43 valuationWithZero_4
    omega
  have hAB : heightOneSpectrum_14 (6 * p) j ∪ heightOneSpectrum_12 (6 * p) M j ⊆ S := Set.union_subset hA hB
  have key : (∑ᶠ v ∈ heightOneSpectrum_14 (6 * p) j, log (Ideal.absNorm v.asIdeal : ℝ)) +
      ∑ᶠ v ∈ heightOneSpectrum_12 (6 * p) M j, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_mem_union hdisj (hfin.subset hA) (hfin.subset hB), ← Set.union_sdiff_cancel hAB,
      finsum_mem_union Set.disjoint_sdiff_right ((hfin.subset hA).union (hfin.subset hB))
        hfin.sdiff]
    exact le_add_of_nonneg_right
      (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ Real.log_natCast_nonneg _)
  unfold logIdeal_6 heightOneSpectrumVAdd_2
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Corollaries
