module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve

private theorem jInvEqAlgebraMap {F K : Type} [Field F] [Field K] [Algebra F K]
    (W : WeierstrassCurve F) : jInv (W.baseChange K) = algebraMap F K (jInv W) := by
  simp [jInv, baseChange, map_c₄, map_Δ]

private theorem absoluteValueInProof_10 {K : Type} [Field K] [DecidablePred fun x : K => x = 0] (x : K) :
    AbsoluteValue.trivial (S := ℝ) x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]

private theorem isNonarchimedeanAbsoluteValue {K : Type} [Field K] [DecidablePred fun x : K => x = 0] :
    IsNonarchimedean (AbsoluteValue.trivial (R := K) (S := ℝ)) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · exact (absoluteValueInProof_10 _).trans
      ((AbsoluteValue.trivial_apply (S := ℝ) hx).symm.le.trans (le_max_left _ _))

private theorem vAddEqZero_6 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    vAdd w (0 : F) = 0 := by
  simp [vAdd]

theorem fIdentityHclosed : CorollariesCondition_389 := by
  classical
  intro fIdentity hint hclosed F _ _ W p T ρ hΔ hp hp3 hT hρ
  have hCastRingHomIdentity : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have kInProof : ρ ≠ 0 := by
    rintro rfl
    have h := hint _ AbsoluteValue.trivial _ isNonarchimedeanAbsoluteValue hCastRingHomIdentity (absoluteValueInProof_10 _)
      (absoluteValueInProof_10 _) (absoluteValueInProof_10 _) (absoluteValueInProof_10 _) p T hp hp3 hT
    rw [← hρ, map_zero, map_zero, AbsoluteValue.trivial_apply hCastRingHomIdentity, one_pow] at h
    norm_num at h
  refine ⟨kInProof, fun w => ?_⟩
  obtain ⟨v, q, hvImpl, hq, hvx⟩ := fIdentity F w
  have hpowImpl (x : F) (n : ℕ) (hx : x ≠ 0) :
      v (algebraMap F _ x) ^ n = q ^ (-(n * vAdd w x)) := by
    rw [hvx x hx, ← zpow_natCast, ← zpow_mul]
    ring_nf
  have hle (m n : ℤ) : q ^ m ≤ q ^ n ↔ m ≤ n := zpow_le_zpow_iff_right₀ hq
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by have := hp.one_le; omega
  obtain ⟨finsuppSingle_53, expInProof_151⟩ := hclosed _ v _ hvImpl hCastRingHomIdentity p T hp hp3 hT
  rw [jInvEqAlgebraMap, ← hρ] at finsuppSingle_53 expInProof_151
  constructor
  · intro hj
    have hj1 : v (algebraMap F _ (jInv W)) ≤ 1 := by
      by_cases hj0 : jInv W = 0
      · simp [hj0]
      · rw [hvx _ hj0]
        exact zpow_le_one_of_nonpos₀ hq.le (by omega)
    have h := finsuppSingle_53 hj1
    rw [← map_ofNat (algebraMap F (AlgebraicClosure F)) 6, hpowImpl _ _ (by norm_num), hvx _ kInProof,
      hle] at h
    push_cast [hp1] at h
    linarith
  · intro hj
    have hj0 : jInv W ≠ 0 := fun h => by simp [h, vAddEqZero_6] at hj
    rcases expInProof_151 (by rw [hvx _ hj0]; exact one_lt_zpow₀ hq (by omega)) with h | h
    · left
      rw [hpowImpl _ _ hj0, hvx _ kInProof, hle, hp1] at h
      linarith
    · right
      rw [hpowImpl _ _ kInProof, hpowImpl _ _ hj0, ← zpow_add₀ (one_pos.trans hq).ne', ← zpow_zero q] at h
      have := zpow_right_injective₀ (one_pos.trans hq) hq.ne' h
      rw [hp1] at this
      linarith

end Corollaries
