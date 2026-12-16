module

public import P.Framework.TensorValuations.LiouvilleFlats.DistNonneg

@[expose] public section

open Set

namespace ArithmeticProofFramework

namespace AbsOfNonposIccTheory
variable {P : Type}

theorem powBoundInProof_296 (F : TensorValuation P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) (z : P) :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.valueNonneg_14 x c
  have hq := h₂ ▸ F.valueNonneg_14 c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.distBound_5 (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

structure SideData (F : TensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  differentiableOnIdentity : F.d A B = L
  toAffinePoint : F.d B C = L
  cd : F.d C D = L
  uniformPointsSucc : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  valuationLePow : F.d B D ^ 2 = 2 * L ^ 2

theorem valueNonnegDistBound (F : TensorValuation P) {L : ℝ} {A B C D : P} (differentiableOnIdentity : F.d A B ≤ L) (toAffinePoint : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (uniformPointsSucc : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    SideData F L A B C D := by
  have q := F.distBound_4 A B C D
  have n := F.valueNonneg_14
  have hL := (n A B).trans differentiableOnIdentity
  have h8Impl := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at h8Impl
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h => pow_le_pow_left₀ (n _ _) h 2
  have := s differentiableOnIdentity; have := s toAffinePoint; have := s cd; have := s uniformPointsSucc
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at h8Impl q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' => le_antisymm h (by nlinarith [n a b])
  exact ⟨t differentiableOnIdentity (by nlinarith), t toAffinePoint (by nlinarith), t cd (by nlinarith), t uniformPointsSucc (by nlinarith), ac,
    e ▸ ac⟩

namespace SideData
variable {F : TensorValuation P} {G : IccMaxData P} {L : ℝ} {A B C D : P}

theorem valueNonneg_3 (h : SideData F L A B C D) : 0 ≤ L := h.differentiableOnIdentity ▸ F.valueNonneg_14 A B

theorem toAffinePoint_22 (h : SideData F L A B C D) : SideData F L B C D A :=
  ⟨h.toAffinePoint, h.cd, h.uniformPointsSucc, h.differentiableOnIdentity, h.valuationLePow, F.orCommEq A C ▸ h.ac⟩

theorem aevalIdentity_74 (h : SideData F L A B C D) : SideData F L B A D C :=
  ⟨F.orCommEq A B ▸ h.differentiableOnIdentity, F.orCommEq D A ▸ h.uniformPointsSucc, F.orCommEq C D ▸ h.cd, F.orCommEq B C ▸ h.toAffinePoint, h.valuationLePow, h.ac⟩

private theorem mvPolynomialIsHomogeneous_2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem powBoundInProof_744 (h : SideData G.toTensorValuation L A B C D) : L ^ 2 / 2 ≤ G.d (G.aMemIntermediateField A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.hIccEqMul A C _ mvPolynomialIsHomogeneous_2
  have k := G.distBound_5 mvPolynomialIsHomogeneous_2 h₁ h₂ D
  rw [G.orCommEq A D, h.uniformPointsSucc, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.valueNonneg_14 _ _) (G.addBound_12 B (G.aMemIntermediateField A C (1 / 2)) D) 2
  rw [h.valuationLePow, G.orCommEq B] at t
  nlinarith [sq_nonneg (G.d (G.aMemIntermediateField A C (1 / 2)) B - G.d (G.aMemIntermediateField A C (1 / 2)) D)]

theorem mulBoundInProof_157 (h : SideData G.toTensorValuation L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.aMemIntermediateField A C t) B := by
  rcases h.valueNonneg_3.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.valueNonneg_14 _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.valueNonneg_14 A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.mulIdentity_52 A C ht mvPolynomialIsHomogeneous_2
  rw [abs_of_nonpos (by linarith)] at e
  have k := powBoundInProof_296 G.toTensorValuation e (G.hIccEqMul A C _ mvPolynomialIsHomogeneous_2).2 (by rw [(G.hIccEqMul A C t ht).2]; ring) B
  rw [G.orCommEq C B, h.toAffinePoint] at k
  have k' : (1 - t) * G.d (G.aMemIntermediateField A C (1 / 2)) B ^ 2 ≤ G.d (G.aMemIntermediateField A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.powBoundInProof_744 (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.aMemIntermediateField A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.valueNonneg_14 (G.aMemIntermediateField A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

theorem powBoundInProof_569 (h : SideData G.toTensorValuation L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.valueNonneg_3
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.hIccEqMul A C t ht
    have c := G.distBound_5 ht e₁ e₂ u
    rw [h₁, h.ac, G.orCommEq C u] at c
    have triImpl := G.addBound_12 (G.aMemIntermediateField A C t) u B
    rw [h₂] at triImpl
    have w := mul_le_mul_of_nonneg_left (by linarith [h.mulBoundInProof_157 t0.le t1] :
      (r - t) * L ≤ G.d (G.aMemIntermediateField A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.aMemIntermediateField A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

theorem lBound_6 (h : SideData G.toTensorValuation L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (lamSubmodule : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.aevalIdentity_74.powBoundInProof_569 (u := z) (r := 1 - r) (by linarith) (by rw [G.orCommEq, z₂])
    (by rw [G.orCommEq, z₁]; ring)
  have c₂ := h.toAffinePoint_22.toAffinePoint_22.powBoundInProof_569 (u := u) (r := 1 - r) (by linarith) (by rw [G.orCommEq, lamSubmodule])
    (by rw [G.orCommEq, u₁]; ring)
  have q := G.distBound_4 A z u D
  rw [z₁, G.orCommEq u D, u₁, h.uniformPointsSucc, G.orCommEq A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.valueNonneg_14 z u, h.valueNonneg_3]

end SideData

end AbsOfNonposIccTheory

end ArithmeticProofFramework
