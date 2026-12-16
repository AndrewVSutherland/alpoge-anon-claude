module
public import P.EllipticGaloisImages.JInvariantRadicals.NumberFieldLogIdealCondition
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem valuationEqWithZero_8 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ∃ a : ℤ, v.valuation F x = WithZero.exp a ∧ vAdd v x = -a :=
  ⟨WithZero.log (v.valuation F x), (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm, rfl⟩

private theorem heightOneSpectrumNeVAdd (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | vAdd v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v hvImpl => ?_
  obtain ⟨a, ha, ho⟩ := valuationEqWithZero_8 v hx
  have ha0 : a ≠ 0 := by
    rw [Set.mem_ofPred_eq, ho] at hvImpl
    omega
  rcases lt_or_gt_of_ne ha0 with h | h
  · refine Or.inr (show 1 < v.valuation F x⁻¹ from ?_)
    rw [map_inv₀, ha, ← WithZero.exp_neg, WithZero.one_lt_exp_iff]
    omega
  · refine Or.inl (show 1 < v.valuation F x from ?_)
    rw [ha, WithZero.one_lt_exp_iff]
    exact h

private theorem vAddIffValuation_3 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ vAdd v x ↔ v.valuation F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  obtain ⟨a, ha, ho⟩ := valuationEqWithZero_8 v hx
  rw [ho, ha, WithZero.exp_le_one_iff]
  omega

private theorem vAddNonneg_12 (v : HeightOneSpectrum (𝓞 F)) {j : F}
    (h : 0 < vAdd v (j - 1728)) : 0 ≤ vAdd v j := by
  rw [vAddIffValuation_3]
  have h1 := (vAddIffValuation_3 v (j - 1728)).1 h.le
  have h2 : v.valuation F (algebraMap (𝓞 F) F 1728) ≤ 1 := v.valuation_le_one _
  rw [map_ofNat] at h2
  calc v.valuation F j = v.valuation F ((j - 1728) + 1728) := by rw [sub_add_cancel]
    _ ≤ max (v.valuation F (j - 1728)) (v.valuation F 1728) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h1 h2

private theorem vAddEqZero (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : vAdd v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  rw [map_natCast] at h1
  simp [vAdd, h1]

private theorem vAddDistinct_2 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : VAddCondition_2 v j) : vAdd v j ≠ 0 ∨ vAdd v (j - 1728) ≠ 0 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h.ne
  · exact Or.inl h.ne'
  · exact Or.inr h.ne'

private theorem sumBound_105 {α : Type*} {s t : Set α} (g : α → ℝ) (hg : ∀ v, 0 ≤ g v)
    (ht : t.Finite) (hst : s ⊆ t) :
    ∑ᶠ v ∈ s, g v ≤ ∑ᶠ v ∈ t, g v := by
  rw [← Set.union_sdiff_cancel hst, finsum_mem_union Set.disjoint_sdiff_right (ht.subset hst)
    (ht.subset Set.sdiff_subset)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ => hg v)

theorem logIdealBound_5 (j₁ j₂ : F) (p M : ℕ) (hM : 1 ≤ M) :
    logIdeal_6 (heightOneSpectrum_14 (6 * p) j₁) + logIdeal_6 (heightOneSpectrum_12 (6 * p) M j₁) ≤
      heightOneSpectrumVAdd M p j₁ j₂ +
        logIdeal_6 {v : HeightOneSpectrum (𝓞 F) | vAdd v j₂ ≤ -(M : ℤ)} := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hg : ∀ v, 0 ≤ g v := fun v => log_natCast_nonneg _
  set A := heightOneSpectrum_14 (6 * p) j₁
  set B := heightOneSpectrum_12 (6 * p) M j₁
  set S₁ : Set (HeightOneSpectrum (𝓞 F)) := {v | vAdd v (6 * p : F) = 0 ∧
    -(M : ℤ) < vAdd v j₁ ∧ -(M : ℤ) < vAdd v j₂ ∧ (VAddCondition_2 v j₁ ∨ VAddCondition_2 v j₂)}
  set S₂ : Set (HeightOneSpectrum (𝓞 F)) := {v | vAdd v j₂ ≤ -(M : ℤ)} with heightOneSpectrumVAdd_3
  have hS₂ : S₂.Finite := (heightOneSpectrumNeVAdd j₂).subset fun v hvImpl => by
    simp only [heightOneSpectrumVAdd_3, Set.mem_ofPred_eq] at hvImpl ⊢
    omega
  have hS₁ : S₁.Finite := by
    refine (((heightOneSpectrumNeVAdd j₁).union (heightOneSpectrumNeVAdd (j₁ - 1728))).union
      ((heightOneSpectrumNeVAdd j₂).union (heightOneSpectrumNeVAdd (j₂ - 1728)))).subset fun v hvImpl => ?_
    rcases hvImpl.2.2.2 with h | h
    · exact Or.inl (vAddDistinct_2 h)
    · exact Or.inr (vAddDistinct_2 h)
  have hprime : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      vAdd v (6 * p : F) = 0 := fun v h => by
    have h1 := vAddEqZero v h
    push_cast at h1
    exact h1
  have hsplit : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      -(M : ℤ) < vAdd v j₁ → VAddCondition_2 v j₁ → v ∈ S₁ ∪ S₂ := fun v hn hlt hspImpl => by
    by_cases h₂ : -(M : ℤ) < vAdd v j₂
    · exact Or.inl ⟨hprime v hn, hlt, h₂, Or.inl hspImpl⟩
    · exact Or.inr (show vAdd v j₂ ≤ -(M : ℤ) by omega)
  have hVAddIdentity_6 : ∀ v ∈ A, 0 ≤ vAdd v j₁ := fun v hvImpl => by
    rcases hvImpl.2 with h | h | h
    · omega
    · omega
    · exact vAddNonneg_12 v (by omega)
  have hsub : A ∪ B ⊆ S₁ ∪ S₂ := by
    rintro v (hvImpl | hvImpl)
    · refine hsplit v hvImpl.1 (by have := hVAddIdentity_6 v hvImpl; omega) ?_
      rcases hvImpl.2 with h | h | h
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [h]; decide⟩)
    · obtain ⟨hn, h0, hlt⟩ := hvImpl
      exact hsplit v hn (by omega) (Or.inl (by omega))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v algebraMapInProof_153 integralClosureAdjoin
    have := hVAddIdentity_6 v algebraMapInProof_153
    have := integralClosureAdjoin.2.1
    omega
  have hfin : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hA : A.Finite := hfin.subset (Set.subset_union_left.trans hsub)
  have hB : B.Finite := hfin.subset (Set.subset_union_right.trans hsub)
  unfold logIdeal_6 heightOneSpectrumVAdd
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ᶠ v ∈ A, g v) + ∑ᶠ v ∈ B, g v ≤ (∑ᶠ v ∈ S₁, g v) + ∑ᶠ v ∈ S₂, g v
  rw [← finsum_mem_union hdisj hA hB, ← finsum_mem_union_inter hS₁ hS₂]
  refine (sumBound_105 g hg hfin hsub).trans (le_add_of_nonneg_right ?_)
  exact finsum_nonneg fun v => finsum_nonneg fun _ => hg v

theorem unfoldFinsumCongrEq (M p : ℕ) (j₁ j₂ : F) :
    heightOneSpectrumVAdd M p j₁ j₂ = heightOneSpectrumVAdd M p j₂ j₁ := by
  unfold heightOneSpectrumVAdd
  congr 1
  refine finsum_congr fun v => ?_
  have h : (vAdd v (6 * p : F) = 0 ∧ -(M : ℤ) < vAdd v j₁ ∧ -(M : ℤ) < vAdd v j₂ ∧
      (VAddCondition_2 v j₁ ∨ VAddCondition_2 v j₂)) ↔ (vAdd v (6 * p : F) = 0 ∧
      -(M : ℤ) < vAdd v j₂ ∧ -(M : ℤ) < vAdd v j₁ ∧ (VAddCondition_2 v j₂ ∨ VAddCondition_2 v j₁)) := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, d.symm⟩
  rw [h]

end Corollaries
