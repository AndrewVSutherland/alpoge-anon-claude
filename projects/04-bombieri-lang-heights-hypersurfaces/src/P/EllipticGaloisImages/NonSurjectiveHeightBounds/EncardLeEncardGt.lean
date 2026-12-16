module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement

theorem corollariesInProof_339 {B C : ℕ} (hr : NumberFieldWeierstrassCurveCondition_77) (ho : NumberFieldWeierstrassCurveCondition_43)
    (he : NumberFieldWeierstrassCurveCondition_104 B) (hc : NumberFieldPrimeCondition_25 B C) : NumberFieldWeierstrassCurveCondition_90 C := by
  intro F _ _ W p T hΔ hp h3 hT hst
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hc F p _ ρ hp h3 h0 hw (he F W p T ρ hΔ hp h3 hT hρ)

theorem corollariesInProof_233 {C : ℕ} (ho : NumberFieldWeierstrassCurveCondition_78) (hc : NumberFieldPrimeCondition_28 C) :
    NumberFieldWeierstrassCurveCondition_118 C := fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
  hc F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)

theorem corollariesInProof_205 (hs : RelativeInequalityAtCondition) (hl : NumberFieldHeightOneSpectrum_5)
    (hz : NumberFieldWeierstrassCurveCondition_9) (hj : NumberFieldWeierstrassCurveCondition_10) {A : ℕ → ℕ → ℕ} (hA : RelativeInequalityAtCondition_2 A) (d : ℕ) :
    NumberFieldFinrankCondition_155 d (1 / 3600) (A d 3599) := by
  refine hs d _ _ (by norm_num) (by norm_num) ?_ hl hz hj
  have h := hA d 3599
  norm_num at h ⊢
  exact h

theorem oneBound_175 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition_26 K) (n : ℕ) : 1 ≤ K n := by
  by_contra h
  have h0 : K n = 0 := by omega
  have h2 := hK n 1 1 2 one_pos one_pos (by norm_num) rfl
  rw [h0] at h2
  norm_num at h2

theorem oneBound_182 (hi : NaturalInequalityAtCondition_2) (hh : CorollariesCondition_15)
    (hm : WeierstrassCurveIsGloballyMinimal_2) (hg : CorollariesCondition_19) {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition_26 K) :
    WeierstrassCurveIsGloballyMinimal_4 (1 / 83) (K 82) := by
  have h1 : (1 : ℝ) ≤ K 82 := by exact_mod_cast oneBound_175 hK 82
  refine hg _ _ (by norm_num) (by norm_num) h1 hm
    (hh _ _ (by norm_num) (by norm_num) h1 (hi _ _ ?_))
  have h := hK 82
  norm_num at h ⊢
  exact h

theorem arithmeticGenusGt (he : NumberFieldFinrankCondition_250) {H : ℕ → ℕ → ℕ}
    (hH : SmoothModelIsProperCondition H) :
    NumberFieldHeightOneSpectrum_42 fun d g => arithmeticGenus d (H d g) := fun F _ _ S g hS j hj =>
  he F _ j (hH F S g hS j hj)

theorem encardLeEncardGt (hc : CharZeroEncardCondition) {c : ℕ → ℕ → ℕ}
    (he : NumberFieldHeightOneSpectrum_42 c) : NumberFieldHeightOneSpectrum_33 fun d g => corollariesInProof_5 d (c d g) :=
  fun F _ _ S g hS => (Set.encard_le_encard fun j hj => he F S g hS j hj).trans (hc F _ _)

end Corollaries.WeierstrassCurveBaseChangeTheory
