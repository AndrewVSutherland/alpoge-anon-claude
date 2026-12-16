module

public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

private theorem corollariesIdentity_8 {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (α β γ δ z w : K) :
    φ (corollariesInProof_104 α β γ δ z w) = corollariesInProof_104 (φ α) (φ β) (φ γ) (φ δ) (φ z) (φ w) := by
  simp [corollariesInProof_104]

private theorem powBoundInProof_84 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 ^ (2 * G (G g) + 1) ≤ G' g := by
  have hG := h.1
  have hb : G (G g) ≤ G^[2] g := le_rfl
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.powBoundInProof_7 g) (by norm_num))
  have h3 : 3 ≤ G^[4] g := le_trans (by norm_num) (hG.up (hG.powBoundInProof_7 g) (by norm_num))
  exact h.le (hG.derivIdealSheafIterate_pow_le h3 (hG.add_memInProof (hG.mulLeMax h2 hb) h1)) (by norm_num)

theorem liftCondition_122 : LiftCondition_180 := by
  intro G G' hL hD hC hQ hF g S p hS hp hp0 hp1 hp2
  obtain ⟨hinj, hpS, hpd⟩ := hp
  have hd0Impl : ∀ i, RationalDistHeightLE g (p i) 0 := fun i => by rw [← hp0]; exact hpd i 0
  have hd1Impl : ∀ i, RationalDistHeightLE g (p i) 1 := fun i => by rw [← hp1]; exact hpd i 1
  have h0S : (0 : ℂ) ∈ S := by rw [← hp0]; exact hpS 0
  have hMatrixEqLeRfl : (1 : ℂ) ∈ S := by rw [← hp1]; exact hpS 1
  obtain ⟨F, _, _, τ, φ, modelInProof_49, hHasStrictFDerivAtIdentity, hHdist_4, hFinrankIdentity⟩ :=
    hQ g S (p 2) hS h0S hMatrixEqLeRfl (hpS 2) hp2 (hd0Impl 2) (hd1Impl 2)
  choose q hq using fun i => Set.mem_range.mp (hHdist_4 (hpS i))
  have hT : CorollariesCondition_61 τ (φ ⁻¹' S) := by
    intro x hx y hy
    obtain ⟨t, hdist⟩ := hS _ hx _ hy
    refine ⟨t, φ.injective ?_⟩
    rw [map_mul, hHasStrictFDerivAtIdentity, map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hdist]
    simp
  have hLogLePow_13 : ∀ i, q i ∈ φ ⁻¹' S := fun i => by
    rw [Set.mem_preimage, hq]
    exact hpS i
  have hInjectiveIdentity_22 : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have coeffInProof_59 : ∀ i, ht (q i) ≤ G g := fun i =>
    hFinrankIdentity _ (by rw [hq]; exact hd0Impl i) (by rw [hq]; exact hd1Impl i)
  have valuationAlgebraMap_5 : ∀ x ∈ φ ⁻¹' S, ht x ≤ G (G g) → ∀ i, RationalDistHeightLE (G' g) (φ x) (p i) := by
    intro x hx hxh i
    have hb : (G g : ℝ) ≤ G (G g) := by exact_mod_cast (hL.1.valuationStrictBound_2 _).le
    obtain ⟨t, hdist⟩ := hS _ hx _ (hpS i)
    rw [← hq i]
    refine (hD F τ φ hHasStrictFDerivAtIdentity _ x (q i) hxh ((coeffInProof_59 i).trans hb) ⟨t, ?_⟩).mono (powBoundInProof_84 hL g)
    rw [Complex.dist_eq, hq, hdist]
  rcases hF (G g) F τ (φ ⁻¹' S) q modelInProof_49 hT hInjectiveIdentity_22 hLogLePow_13 coeffInProof_59 with
    hallImpl | ⟨α, β, γ, δ, hNeInProof, ⟨e, he⟩, hoff⟩
  · left
    intro z hz i
    obtain ⟨x, rfl⟩ := hHdist_4 hz
    exact valuationAlgebraMap_5 x hz (hallImpl x hz) i
  right
  have aevalElim_16 : ∀ x, corollariesInProof_104 α β γ δ x (τ x) = 0 →
      corollariesInProof_104 (φ α) (φ β) (φ γ) (φ δ) (φ x) (starRingEnd ℂ (φ x)) = 0 := fun x h => by
    rw [← hHasStrictFDerivAtIdentity, ← corollariesIdentity_8, h, map_zero]
  have hne' : φ α ≠ 0 ∨ φ β ≠ 0 ∨ φ γ ≠ 0 ∨ φ δ ≠ 0 := by
    simpa only [map_ne_zero] using hNeInProof
  have h01Impl : φ (q (e 0)) ≠ φ (q (e 1)) := fun h => by
    simpa using e.injective (hInjectiveIdentity_22 (φ.injective h))
  obtain ⟨Γ, hΓ, hon⟩ := hC _ _ _ _ _ _ hne' h01Impl (aevalElim_16 _ (he 0)) (aevalElim_16 _ (he 1))
  refine ⟨Γ, hΓ, ⟨e, fun k => ?_⟩, ?_⟩
  · rw [← hq]
    exact hon _ (aevalElim_16 _ (he k))
  · rintro z ⟨hz, hZMembership_4⟩ i
    obtain ⟨x, rfl⟩ := hHdist_4 hz
    exact valuationAlgebraMap_5 x hz (hoff x hz fun h => hZMembership_4 (hon _ (aevalElim_16 x h))) i

end Corollaries.EffectiveNumberFieldBounds
