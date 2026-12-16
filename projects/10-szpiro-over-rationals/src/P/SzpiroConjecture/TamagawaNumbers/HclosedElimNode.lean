module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private abbrev weierstrassCurve_10 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private theorem weierstrassCurveEqPow_5 (p : ℕ) [Fact p.Prime] :
    (weierstrassCurve_10.baseChange ℤ_[p]).Δ = ((-11 ^ 5 : ℤ) : ℤ_[p]) := by
  simp [baseChange, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem weierstrassCurveIdentity_3 (p : ℕ) [Fact p.Prime] :
    (weierstrassCurve_10.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [baseChange, c₄, b₂, b₄]
  norm_num

private theorem isTateFormWeierstrassCurve (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 11) :
    IsTateFormImpl (weierstrassCurve_10.baseChange ℤ_[p]) (.typeI 0) := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  rw [weierstrassCurveEqPow_5, zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_int_lt_one_iff_dvd, dvd_neg]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1
    (hp.out.dvd_of_dvd_pow (n := 5) (by exact_mod_cast hd)))

private theorem isTateFormWeierstrassCurve_2 [Fact (Nat.Prime 11)] :
    IsTateFormImpl (weierstrassCurve_10.baseChange ℤ_[11]) (.typeI 5) := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [weierstrassCurveEqPow_5, PadicInt.pow_p_dvd_int_iff]
    exact ⟨-1, by norm_num⟩
  · rw [weierstrassCurveEqPow_5, PadicInt.pow_p_dvd_int_iff]
    norm_num
  · rw [weierstrassCurveIdentity_3, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num

private theorem weierstrassCurveIdentity_25 [Fact (Nat.Prime 11)] :
    (weierstrassCurve_10.baseChange ℤ_[11]).baseChange ℚ_[11] = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [baseChange] <;> rfl

section Points

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}

private theorem toAffineNonsingular_5 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    W.toAffine.Nonsingular 5 5 := by
  subst hW
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

variable [DecidableEq F]

private theorem affineEqZero_2 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    5 • Affine.Point.some 5 5 (toAffineNonsingular_5 hW) = 0 := by
  subst hW
  have hQ : (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.Nonsingular 16 (-61) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num
  have hy₁ : (5 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 5 5 := by
    simp [Affine.negY]
    norm_num
  have hy₂ : (-61 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 16 (-61) := by
    simp [Affine.negY]
    norm_num
  have h₂ : Affine.Point.some 5 5 (toAffineNonsingular_5 rfl) +
      Affine.Point.some 5 5 (toAffineNonsingular_5 rfl) = Affine.Point.some 16 (-61) hQ := by
    rw [Affine.Point.add_self_of_Y_ne hy₁, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₁]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  have h₄ : Affine.Point.some 16 (-61) hQ + .some 16 (-61) hQ =
      -Affine.Point.some 5 5 (toAffineNonsingular_5 rfl) := by
    rw [Affine.Point.add_self_of_Y_ne hy₂, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₂]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  set P := Affine.Point.some 5 5 (toAffineNonsingular_5 (F := F) rfl)
  have h₅ : 5 • P = (P + P) + (P + P) + P := by abel
  rw [h₅, h₂, h₄, neg_add_cancel]

end Points

private theorem weierstrassCurveBaseChange [Fact (Nat.Prime 11)] :
    CorollariesCondition_33 (weierstrassCurve_10.baseChange ℤ_[11]) 5 5 := by
  have hdvd (n : ℕ) (h : 11 ∣ n) : ‖(n : ℚ_[11])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 h
  have h10Impl : ((10 : ℤ_[11]) : ℚ_[11]) = 10 := PadicInt.coe_natCast 10
  refine ⟨by simpa using Padic.norm_int_le_one (p := 11) 5, ?_, ?_⟩
  · convert hdvd 11 dvd_rfl using 2
    simp [baseChange]
    norm_num
  · rw [← norm_neg]
    convert hdvd 55 (by norm_num) using 2
    simp [baseChange, h10Impl]
    norm_num

private theorem localIndexIdentity_2 [Fact (Nat.Prime 11)] (hclosed : PrimeWeierstrassCurveCondition_6)
    (elimNode : PrimeWeierstrassCurveCondition) : localIndex (weierstrassCurve_10.baseChange ℤ_[11]) = 5 := by
  classical
  obtain ⟨h₁, h₅⟩ := elimNode 11 _ 5 isTateFormWeierstrassCurve_2
  set W := weierstrassCurve_10.baseChange ℤ_[11]
  set H := AddSubgroup.closure (nonsingularPoints W)
  have hΔ : W.Δ ≠ 0 := by simp [W, weierstrassCurveEqPow_5]
  set P := Affine.Point.some 5 5 (toAffineNonsingular_5 weierstrassCurveIdentity_25)
  have hP : P ∉ H := by
    rw [← SetLike.mem_coe, hclosed 11 W hΔ,
      affineIff W (toAffineNonsingular_5 weierstrassCurveIdentity_25)]
    exact not_not.2 weierstrassCurveBaseChange
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hordImpl : addOrderOf (P : _ ⧸ H) = 5 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, affineEqZero_2 weierstrassCurveIdentity_25,
        QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hdvd : 5 ∣ localIndex W := hordImpl ▸ addOrderOf_dvd_natCard _
  have := Nat.le_of_dvd h₁ hdvd
  simp only [le_max_iff] at h₅
  omega

theorem hclosedElimNode : CorollariesCondition_441 := by
  intro hclosed elimNode
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hNeInProof (p : ℕ) [Fact p.Prime] (h : p ≠ 11) :
      localIndex (weierstrassCurve_10.baseChange ℤ_[p]) = 1 := by
    have := elimNode p _ 0 (isTateFormWeierstrassCurve p h)
    simp only [le_max_iff] at this
    omega
  unfold TamagawaProductWeierstrassCurve tamagawaProduct
  rw [finprod_eq_single _ ⟨11, by norm_num⟩]
  · exact localIndexIdentity_2 hclosed elimNode
  · rintro ⟨q, hq⟩ affineInProof_2
    have : Fact q.Prime := ⟨hq⟩
    exact hNeInProof q fun h => affineInProof_2 (Subtype.ext h)

end Corollaries
