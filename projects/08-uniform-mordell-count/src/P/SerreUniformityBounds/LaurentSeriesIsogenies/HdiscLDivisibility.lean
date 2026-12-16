module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private def CorollariesCondition_602 {F : Type} [Field F] (W : Affine F) (u : F) : Prop :=
  W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ u ≠ 0 ∧ u ^ 4 * W.a₄ = W.a₄ ∧ u ^ 6 * W.a₆ = W.a₆

private lemma nonsingularInProof_3 {F : Type} [Field F] {W : Affine F} {u : F}
    (hW : CorollariesCondition_602 W u) {x y : F} (h : W.Nonsingular x y) :
    W.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  obtain ⟨h₁, h₂, h₃, hu, h₄, h₆⟩ := hW
  rw [nonsingular_iff', equation_iff'] at h ⊢
  obtain ⟨he, hd⟩ := h
  rw [h₁, h₂, h₃] at he hd ⊢
  refine ⟨by linear_combination u ^ 6 * he + u ^ 2 * x * h₄ + h₆, ?_⟩
  rcases hd with hd | hd
  · left
    have : 0 * (u ^ 3 * y) - (3 * (u ^ 2 * x) ^ 2 + 2 * 0 * (u ^ 2 * x) + W.a₄) =
        u ^ 4 * (0 * y - (3 * x ^ 2 + 2 * 0 * x + W.a₄)) := by linear_combination h₄
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hd
  · right
    have : 2 * (u ^ 3 * y) + 0 * (u ^ 2 * x) + 0 = u ^ 3 * (2 * y + 0 * x + 0) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hd

private noncomputable def weierstrassCurveToAffine_3 {F : Type} [Field F] {W : Affine F} {u : F}
    (hW : CorollariesCondition_602 W u) : W.Point → W.Point
  | .zero => 0
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (nonsingularInProof_3 hW h)

private lemma slopeIdentity {F : Type} [Field F] {W : Affine F} {u : F} (hW : CorollariesCondition_602 W u)
    (x₁ x₂ y₁ y₂ : F) :
    W.slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) = u * W.slope x₁ x₂ y₁ y₂ := by
  obtain ⟨h₁, h₂, h₃, hu, h₄, h₆⟩ := hW
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
  have ex : (u ^ 2 * x₁ = u ^ 2 * x₂) ↔ x₁ = x₂ := mul_right_inj' hu2
  have eyImpl : (u ^ 3 * y₁ = -(u ^ 3 * y₂)) ↔ y₁ = -y₂ := by
    rw [← mul_neg]; exact mul_right_inj' hu3
  simp only [Affine.slope, negY, h₁, h₂, h₃, zero_mul, mul_zero, sub_zero, add_zero, ex, eyImpl]
  split_ifs with hx hy
  · simp
  · have hn : 3 * (u ^ 2 * x₁) ^ 2 + W.a₄ = u ^ 4 * (3 * x₁ ^ 2 + W.a₄) := by
      linear_combination -h₄
    have hd : u ^ 3 * y₁ - -(u ^ 3 * y₁) = u ^ 3 * (y₁ - -y₁) := by ring
    rw [hn, hd, mul_div_mul_comm, show u ^ 4 / u ^ 3 = u by field_simp]
  · have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [show u ^ 3 * y₁ - u ^ 3 * y₂ = u ^ 3 * (y₁ - y₂) by ring,
      show u ^ 2 * x₁ - u ^ 2 * x₂ = u ^ 2 * (x₁ - x₂) by ring]
    field_simp

private lemma addIdentity_359 {F : Type} [Field F] {W : Affine F} {u : F} (hW : CorollariesCondition_602 W u)
    (P Q : W.Point) : weierstrassCurveToAffine_3 hW (P + Q) = weierstrassCurveToAffine_3 hW P + weierstrassCurveToAffine_3 hW Q := by
  have hW' := hW
  obtain ⟨h₁, h₂, h₃, hu, h₄, h₆⟩ := hW'
  rcases P with _ | ⟨x₁, y₁, hP⟩ <;> rcases Q with _ | ⟨x₂, y₂, hQ⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      refine (Point.add_of_Y_eq (by rw [hxy.1]) ?_).symm
      rw [hxy.2]
      simp only [negY, h₁, h₃]
      ring
    · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧ u ^ 3 * y₁ = W.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
        rintro ⟨hx, hy⟩
        refine hxy ⟨mul_left_cancel₀ (pow_ne_zero _ hu) hx, mul_left_cancel₀ (pow_ne_zero 3 hu) ?_⟩
        rw [hy]
        simp only [negY, h₁, h₃]
        ring
      rw [Point.add_some hxy]
      simp only [weierstrassCurveToAffine_3]
      rw [Point.add_some hxy']
      simp only [Point.some.injEq, slopeIdentity hW]
      constructor
      · simp only [addX, h₁, h₂]
        ring
      · simp only [addY, negAddY, addX, negY, h₁, h₂, h₃]
        ring

private noncomputable def toAffinePoint_24 {F : Type} [Field F] {W : Affine F} {u : F}
    (hW : CorollariesCondition_602 W u) : W.Point →+ W.Point :=
  AddMonoidHom.mk' (weierstrassCurveToAffine_3 hW) (addIdentity_359 hW)

private lemma xRepIdentity_27 {F : Type} [Field F] {W : Affine F} {u : F} (hW : CorollariesCondition_602 W u)
    (P : W.Point) (hP : P ≠ 0) : (toAffinePoint_24 hW P).xRep 0 = u ^ 2 * P.xRep 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · simp [toAffinePoint_24, weierstrassCurveToAffine_3]

private lemma xRepIdentity_21 {F : Type} [Field F] {W : Affine F} {u : F} (hW : CorollariesCondition_602 W u)
    (T S : W.Point) (hT : T ≠ 0) (hS : S ≠ 0) (hx : S.xRep 0 = u ^ 2 * T.xRep 0) (k : ℕ)
    (hk : k • T ≠ 0) : (k • S).xRep 0 = u ^ 2 * (k • T).xRep 0 := by
  have hrep : S.xRep = (toAffinePoint_24 hW T).xRep := by
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl hT
    rcases S with _ | ⟨x', y', h'⟩
    · exact absurd rfl hS
    simp only [toAffinePoint_24, AddMonoidHom.mk'_apply, weierstrassCurveToAffine_3, Point.xRep_some] at hx ⊢
    simp only [Matrix.cons_val_zero] at hx
    rw [hx]
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hrep with h | h
  · rw [h, ← map_nsmul, xRepIdentity_27 hW _ hk]
  · rw [h, smul_neg, ← map_nsmul, Point.xRep_neg, xRepIdentity_27 hW _ hk]

private lemma icoIdentity_13 {G M : Type} [AddCommGroup G] [AddCommMonoid M] (T : G)
    (p l : ℕ) (hp : p.Prime) (hT : addOrderOf T = p) (hl : ¬ p ∣ l) (f : G → M) :
    ∑ k ∈ Finset.Ico 1 p, f (k • (l • T)) = ∑ k ∈ Finset.Ico 1 p, f (k • T) := by
  have : Fact p.Prime := ⟨hp⟩
  have hAlgebraMapNeZero : (l : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hvalImpl : ∀ n : ℕ, (n : ZMod p).val • T = n • T := by
    intro n
    rw [ZMod.val_natCast, ← hT, mod_addOrderOf_nsmul]
  have hmem : ∀ n : ℕ, n ∈ Finset.Ico 1 p ↔ (n : ZMod p) ≠ 0 ∧ n < p := by
    intro n
    rw [Finset.mem_Ico, Ne, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => absurd (Nat.le_of_dvd h1 h) (not_le.mpr h2), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.one_le_iff_ne_zero.mpr fun h => h1 (h ▸ dvd_zero p), h2⟩
  refine Finset.sum_nbij' (fun k => ((k : ZMod p) * l).val)
    (fun k => ((k : ZMod p) * (l : ZMod p)⁻¹).val) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := (hmem k).mp hk
    rw [hmem, ZMod.natCast_zmod_val]
    exact ⟨mul_ne_zero hk'.1 hAlgebraMapNeZero, ZMod.val_lt _⟩
  · intro k hk
    have hk' := (hmem k).mp hk
    rw [hmem, ZMod.natCast_zmod_val]
    exact ⟨mul_ne_zero hk'.1 (inv_ne_zero hAlgebraMapNeZero), ZMod.val_lt _⟩
  · intro k hk
    have hk' := (hmem k).mp hk
    simp only [ZMod.natCast_zmod_val, mul_assoc, mul_inv_cancel₀ hAlgebraMapNeZero, mul_one, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hk'.2
  · intro k hk
    have hk' := (hmem k).mp hk
    simp only [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hAlgebraMapNeZero, mul_one, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hk'.2
  · intro k _
    rw [show ((k : ZMod p) * l) = ((k * l : ℕ) : ZMod p) by push_cast; rfl, hvalImpl, mul_smul]

private lemma icoEqZero_3 {F : Type} [Field F] {W : Affine F} {u : F} (hW : CorollariesCondition_602 W u)
    (T : W.Point) (p l : ℕ) (hp : p.Prime) (hT : addOrderOf T = p) (hl : ¬ p ∣ l)
    (hx : (l • T).xRep 0 = u ^ 2 * T.xRep 0) (n : ℕ) :
    ((u ^ 2) ^ n - 1) * ∑ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ^ n = 0 := by
  have hT0Impl : T ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hT
    exact hp.one_lt.ne hT
  have hLogBound_42 : l • T ≠ 0 := by
    rwa [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
  have hsum := icoIdentity_13 T p l hp hT hl (fun P => P.xRep 0 ^ n)
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • (l • T)).xRep 0 ^ n = (u ^ 2) ^ n * (k • T).xRep 0 ^ n := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkT : k • T ≠ 0 := by
      rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    rw [xRepIdentity_21 hW T (l • T) hT0Impl hLogBound_42 hx k hkT, mul_pow]
  rw [Finset.sum_congr rfl hk, ← Finset.mul_sum] at hsum
  rw [sub_mul, one_mul, hsum, sub_self]

private lemma icoIdentity_5 {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : W.toAffine.Point) :
    (weierstrassCurve_4 W p T).c₄ = W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) := by
  simp only [weierstrassCurve_4, icoXRep_2, c₄, b₂, b₄]
  field_simp
  ring

private lemma lDivisibility_3 {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem hdiscLDivisibility : CorollariesCondition_431 := by
  intro hdisc K _ _ p j₀ a b l θ T₀ hp hPBound lmulCharpoly_4 hordImpl matrixZMod_46
  rcases lmulCharpoly_4 with ⟨⟨rfl, hθ, -, hdvd⟩ | ⟨rfl, hθ, -, hdvd⟩, -⟩
  ·
    have hl : ¬ p ∣ l := lDivisibility_3 hp l (by rw [← sq]; exact hdvd)
    have hW : CorollariesCondition_602 (weierstrassCurve_2 (1728 : ℤ) (0 : K)).toAffine θ := by
      refine ⟨by simp [weierstrassCurve_2], by simp [weierstrassCurve_2], by simp [weierstrassCurve_2], ?_, ?_, ?_⟩
      · rintro rfl
        norm_num at hθ
      · have : θ ^ 4 = 1 := by linear_combination (θ ^ 2 - 1) * hθ
        rw [this, one_mul]
      · simp [weierstrassCurve_2]
    have hx : (l • T₀).xRep 0 = θ ^ 2 * T₀.xRep 0 := by
      rw [matrixZMod_46]
      simp only [corollariesInProof_9, ↓reduceIte]
      linear_combination -(T₀.xRep 0) * hθ
    have s1 := icoEqZero_3 hW T₀ p l hp hordImpl hl hx 1
    have s3Impl := icoEqZero_3 hW T₀ p l hp hordImpl hl hx 3
    have hS1 : ∑ k ∈ Finset.Ico 1 p, (k • T₀).xRep 0 = 0 := by
      have h2 : (θ ^ 2) ^ 1 - 1 = -2 := by linear_combination hθ
      rw [h2] at s1
      simpa using s1
    have frameInProof_2 : ∑ k ∈ Finset.Ico 1 p, (k • T₀).xRep 0 ^ 3 = 0 := by
      have h2 : (θ ^ 2) ^ 3 - 1 = -2 := by linear_combination (θ ^ 4 - θ ^ 2 + 1) * hθ
      rw [h2] at s3Impl
      simpa using s3Impl
    have hA₁ : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).a₁ = 0 := by simp [weierstrassCurve_2]
    have hA₂ : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).a₂ = 0 := by simp [weierstrassCurve_2]
    have hSumIdentity_5 : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).a₃ = 0 := by simp [weierstrassCurve_2]
    have hKaehlerDifferentialIdentity_2 : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).a₄ = -27 := by simp [weierstrassCurve_2]
    have hMulEqMapMul_4 : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).a₆ = 0 := by simp [weierstrassCurve_2]
    have finrankInProof_23 : icoXRep_3 (weierstrassCurve_2 (1728 : ℤ) (0 : K)) p T₀ = 0 := by
      have : icoXRep_3 (weierstrassCurve_2 (1728 : ℤ) (0 : K)) p T₀ =
          10 * ∑ k ∈ Finset.Ico 1 p, (k • T₀).xRep 0 ^ 3 +
          (-162) * ∑ k ∈ Finset.Ico 1 p, (k • T₀).xRep 0 := by
        rw [icoXRep_3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [b₂, b₄, b₆, hA₁, hA₂, hSumIdentity_5, hKaehlerDifferentialIdentity_2, hMulEqMapMul_4]
        ring
      rw [this, hS1, frameInProof_2]
      ring
    have hc6Impl : (weierstrassCurve_4 (weierstrassCurve_2 (1728 : ℤ) (0 : K)) p T₀).c₆ = 0 := by
      simp only [weierstrassCurve_4, c₆, b₂, b₄, b₆, finrankInProof_23, hA₁, hA₂, hSumIdentity_5, hMulEqMapMul_4]
      ring
    have hΔ : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).Δ ≠ 0 := by
      simp only [Δ, b₂, b₄, b₆, b₈, hA₁, hA₂, hSumIdentity_5, hKaehlerDifferentialIdentity_2, hMulEqMapMul_4]
      norm_num
    have hrel := (weierstrassCurve_4 (weierstrassCurve_2 (1728 : ℤ) (0 : K)) p T₀).c_relation
    rw [hc6Impl] at hrel
    have hd := hdisc K (weierstrassCurve_2 (1728 : ℤ) (0 : K)) p T₀ hΔ hp hPBound hordImpl
    unfold icoXRep icoTwoCubic
    rw [← icoIdentity_5]
    have hp1 : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).Δ ^ p =
        (weierstrassCurve_2 (1728 : ℤ) (0 : K)).Δ ^ (p - 1) * (weierstrassCurve_2 (1728 : ℤ) (0 : K)).Δ := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    rw [hp1] at hd
    have hMvPolynomialIdentity_20 : (weierstrassCurve_2 (1728 : ℤ) (0 : K)).Δ ^ (p - 1) ≠ 0 := pow_ne_zero _ hΔ
    field_simp
    push_cast
    linear_combination 1728 * hd - (∏ k ∈ Finset.Ico 1 p,
      twoCubic (weierstrassCurve_2 (1728 : ℤ) (0 : K)) ((k • T₀).xRep 0)) ^ 2 * hrel
  ·
    have hl : ¬ p ∣ l := lDivisibility_3 hp (l + 1) (by convert hdvd using 1; ring)
    have hPowEqPowMul_2 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hW : CorollariesCondition_602 (weierstrassCurve_2 (0 : ℤ) (0 : K)).toAffine (θ ^ 2) := by
      refine ⟨by simp [weierstrassCurve_2], by simp [weierstrassCurve_2], by simp [weierstrassCurve_2], ?_, ?_, ?_⟩
      · refine pow_ne_zero _ ?_
        rintro rfl
        norm_num at hθ
      · simp [weierstrassCurve_2]
      · have : (θ ^ 2) ^ 6 = 1 := by
          rw [← pow_mul, show 2 * 6 = 3 * 4 by norm_num, pow_mul, hPowEqPowMul_2, one_pow]
        rw [this, one_mul]
    have hx : (l • T₀).xRep 0 = (θ ^ 2) ^ 2 * T₀.xRep 0 := by
      rw [matrixZMod_46]
      simp only [corollariesInProof_9, show ((0 : ℤ) = 1728) ↔ False by norm_num, ite_false]
      linear_combination (-(θ * T₀.xRep 0)) * hPowEqPowMul_2
    have s2 := icoEqZero_3 hW T₀ p l hp hordImpl hl hx 2
    have hNeInProof : ((θ ^ 2) ^ 2) ^ 2 - 1 ≠ 0 := by
      have : ((θ ^ 2) ^ 2) ^ 2 - 1 = θ ^ 2 - 1 := by
        linear_combination (θ ^ 5 + θ ^ 2) * hPowEqPowMul_2
      rw [this]
      intro h
      have h3 : (3 : K) = 0 := by linear_combination (2 - θ) * hθ + (θ - 1) * h
      norm_num at h3
    have hS2 : ∑ k ∈ Finset.Ico 1 p, (k • T₀).xRep 0 ^ 2 = 0 :=
      (mul_eq_zero.mp s2).resolve_left hNeInProof
    unfold icoXRep
    have htrImpl : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T₀).xRep 0 ^ 2 +
        (weierstrassCurve_2 (0 : ℤ) (0 : K)).b₂ * (k • T₀).xRep 0 + (weierstrassCurve_2 (0 : ℤ) (0 : K)).b₄) =
        6 * ∑ k ∈ Finset.Ico 1 p, (k • T₀).xRep 0 ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [weierstrassCurve_2, b₂, b₄]
    rw [htrImpl, hS2]
    simp [weierstrassCurve_2, c₄, b₂, b₄]

end Corollaries
