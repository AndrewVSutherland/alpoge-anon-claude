import P.MixedShimuraVarieties.MixedShimuraData.Datum

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}

def SubgroupConditionCondition_3 : Prop := ZilberPink → PureShimura.ZilberPink
def SubgroupConditionCondition_2 : Prop := ZilberPink → OptimalSubvarieties.SubgroupCondition_4 ∧ OptimalSubvarieties.SubgroupAevalIdentityCondition

theorem bEqZero (L : LieLattice n) (R : Type) [Field R] (k : ℕ) (x : Fin n → R) : x ∈ grImpl L 0 R k ↔ (k : R) • x = 0 := by
  simp [grImpl, ofRealIdentity_3, ad, eq_comm]

def degCen (L : LieLattice n) : Datum n where
  L := L
  w := 0
  u := ⊥
  deg := by simp [ad]
  cen := by
    intro x _ _ s hs
    have : s = 0 := by simpa using (bEqZero L ℚ 2 s).1 hs
    simp [this]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    exact (bEqZero L ℚ 2 x).2 (by simp [this])

theorem mulMemPts (L : LieLattice n) (J : Fin n → ℝ) (h : J ∈ PureShimura.pts L) : (fun i => -I * J i) ∈ pts (degCen L) := by
  refine ⟨J, 0, 0, ⟨(bEqZero L ℝ 0 J).2 (by simp), fun x _ => ⟨?_, fun hx _ => ?_⟩, ⟨0, fun v hvImpl => ?_⟩, fun s hs => ?_⟩,
    (bEqZero L ℝ 1 0).2 (by simp), (bEqZero L ℂ 2 0).2 (by simp), ?_⟩
  · show (ad L ℝ J ^ 3) *ᵥ x = -(ad L ℝ J *ᵥ x)
    rw [h.1, neg_mulVec]
  · have := h.2.dotProduct_mulVec_pos hx
    rw [neg_mulVec, dotProduct_neg, star_trivial] at this
    exact neg_pos.1 this
  · have : v = 0 := by simpa using (bEqZero L ℝ 1 v).1 hvImpl
    simp [this]
  · have : s = 0 := by simpa using (bEqZero L ℝ 2 s).1 hs
    simp [this]
  · simp [degCen, ad]

def heiImpl : LieLattice 5 where
  c := ![!![0,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,2], !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,1,0,0; 0,0,0,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; -1,0,0,0,0; 0,-1,0,0,0; 0,0,0,1,0], !![0,0,0,0,0; 0,0,0,0,0; 0,1,0,0,0; -1,0,0,0,0; 0,0,-1,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; -2,0,0,0,0]]
  alt := by decide
  jac := by decide +kernel

theorem addIdentity_1093 (R : Type) [CommRing R] (x y : Fin 5 → R) : ad heiImpl R x *ᵥ y = ![0, 0, -x 2 * y 0 + x 3 * y 1 + x 0 * y 2 - x 1 * y 3,
    -x 3 * y 0 - x 2 * y 1 + x 1 * y 2 + x 0 * y 3, -2 * x 4 * y 0 - x 3 * y 2 + x 2 * y 3 + 2 * x 0 * y 4] := by
  ext i; fin_cases i <;> simp [ad, heiImpl, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem mulIdentity_1451 (R : Type) [CommRing R] (x y : Fin 5 → R) : x ⬝ᵥ isKillingDistinct heiImpl R *ᵥ y = 6 * x 0 * y 0 - 2 * x 1 * y 1 := by
  have : ∀ i j : Fin 5, (heiImpl.c i * heiImpl.c j).trace = if i = 0 ∧ j = 0 then 6 else if i = 1 ∧ j = 1 then -2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [heiImpl, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [isKillingDistinct, this, mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem mulIff_43 (R : Type) [Field R] (k : ℕ) (x : Fin 5 → R) : x ∈ grImpl heiImpl ![1,0,0,0,0] R k ↔
    0 = k * x 0 ∧ 0 = k * x 1 ∧ x 2 = k * x 2 ∧ x 3 = k * x 3 ∧ 2 * x 4 = k * x 4 := by
  simp [grImpl, addIdentity_1093, ofRealIdentity_3, funext_iff, Fin.forall_fin_succ]

def degMatrixInProof : Datum 5 where
  L := heiImpl
  w := ![1,0,0,0,0]
  u := ⊥
  deg := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 : ∀ y : Fin 5 → ℚ, (2 : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ y = y + y := fun y => by
      rw [← one_add_one_eq_two, add_mulVec, one_mulVec]
    generalize (Pi.single i 1 : Fin 5 → ℚ) = y
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, h2, addIdentity_1093, zero_mulVec]
    ext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring
  cen := by
    intro x hx h0 s hs
    rw [mulIff_43] at hx hs; rw [mulIdentity_1451] at h0
    obtain ⟨-, -, a2, a3, a4Impl⟩ := hx; obtain ⟨b0Impl, b1Impl, b2Impl, b3Impl, -⟩ := hs
    have : x 0 = 0 := by simpa using h0
    have c0 : s 0 = 0 := by simpa using b0Impl
    have c1 : s 1 = 0 := by simpa using b1Impl
    have c2 : s 2 = 0 := by push_cast at b2Impl; linarith
    have c3Impl : s 3 = 0 := by push_cast at b3Impl; linarith
    simp [addIdentity_1093, this, c0, c1, c2, c3Impl]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this, grImpl]

theorem degMatrixInProof_2 : SubRelCondition degMatrixInProof ![0, 1 / 2, 0, 0, 0] := by
  refine ⟨(mulIff_43 ℝ 0 _).2 (by simp), fun x hx => ?_, ⟨![0,0,0,0,1], fun v hvImpl => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, -, a2, a3, a4Impl⟩ := (mulIff_43 ℝ 0 x).1 hx
    simp only [Nat.cast_zero, zero_mul] at a2 a3 a4Impl
    have h : ad heiImpl ℝ ![0, 1 / 2, 0, 0, 0] *ᵥ x = 0 := by simp [addIdentity_1093, a2, a3]
    refine ⟨?_, fun hNeInProof h0 => ?_⟩
    · show (ad heiImpl ℝ _ ^ 3) *ᵥ x = -(ad heiImpl ℝ _ *ᵥ x)
      rw [pow_succ, ← mulVec_mulVec, h]; simp
    · show x ⬝ᵥ (isKillingDistinct heiImpl ℝ * (1 + (2 : ℝ) • ad heiImpl ℝ _ ^ 2)) *ᵥ x < 0
      have h0Impl : x 0 = 0 := by
        have : x ⬝ᵥ isKillingDistinct heiImpl ℝ *ᵥ ofRealIdentity_3 ℝ ![1,0,0,0,0] = 0 := h0
        rw [mulIdentity_1451] at this; simpa [ofRealIdentity_3] using this
      have h1 : x 1 ≠ 0 := fun h1 => hNeInProof (by ext k; fin_cases k <;> simp [*]; linarith)
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero,
        mulIdentity_1451, h0Impl]
      have := mul_self_pos.2 h1
      nlinarith
  · obtain ⟨a0, a1, -, -, a4Impl⟩ := (mulIff_43 ℝ 1 v).1 hvImpl
    simp only [Nat.cast_one, one_mul] at a0 a1 a4Impl
    have hLogIdentity_220 : v 4 = 0 := by linarith
    refine ⟨?_, fun hNeInProof => ?_⟩
    · show ((4 : ℝ) • ad heiImpl ℝ _ ^ 2) *ᵥ v = -v
      rw [smul_mulVec, pow_two, ← mulVec_mulVec, addIdentity_1093, addIdentity_1093]
      ext k; fin_cases k <;> simp [← a0, ← a1, hLogIdentity_220] <;> ring
    · show 0 < _ ⬝ᵥ ad heiImpl ℝ v *ᵥ ad heiImpl ℝ _ *ᵥ v
      rw [addIdentity_1093, addIdentity_1093]
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hc; push_neg at hc
        exact hNeInProof (by ext k; fin_cases k <;> simp [← a0, ← a1, hLogIdentity_220, hc.1, hc.2])
      simp [dotProduct, Fin.sum_univ_succ]
      rcases this with h | h <;> have := mul_self_pos.2 h <;> nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
  · obtain ⟨-, -, b2Impl, b3Impl, -⟩ := (mulIff_43 ℝ 2 s).1 hs
    have c2 : s 2 = 0 := by push_cast at b2Impl; linarith
    have c3Impl : s 3 = 0 := by push_cast at b3Impl; linarith
    show ad heiImpl ℝ _ *ᵥ s = 0
    simp [addIdentity_1093, c2, c3Impl]

theorem ptsDegMatrix : (pts degMatrixInProof).Nonempty :=
  ⟨_, _, 0, 0, degMatrixInProof_2, by simp [grImpl], by simp [grImpl], rfl⟩

end MixedShimura
