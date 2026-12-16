module

public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition3

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

private lemma mulLeOne_38 {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

private lemma mulLtOne_18 {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) :
    a * b < 1 := by
  nlinarith

private lemma mulLtOne_24 {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) :
    a * b < 1 := by
  nlinarith

private def subringInProof_152 {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (hvImpl : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    change v (a * b) ≤ 1
    rw [map_mul]
    exact mulLeOne_38 ha (v.nonneg b) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (hvImpl a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private lemma subringWeierstrassCurve {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (hvImpl : IsNonarchimedean v) (A B z₀ z₁ : L) (hA : v A ≤ 1) (hB : v B ≤ 1)
    (hΔ : v (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = 1) (hz₀ : v z₀ ≤ 1) (hz₁ : v z₁ ≤ 1)
    (h₀ : v (z₀ ^ 2 - 2 * A * z₀ - 4 * B * z₁ + A ^ 2) < 1)
    (h₁ : v (2 * z₁ * z₀ + 2 * A * z₁ + 4 * B) < 1) (h₂ : v (z₁ ^ 2 - 4 * z₀) < 1) : False := by
  let O := subringInProof_152 v hvImpl
  let W' : WeierstrassCurve O := ⟨0, 0, 0, ⟨A, hA⟩, ⟨B, hB⟩⟩
  have c₂ : ((2 : O) : L) = 2 := map_ofNat O.subtype 2
  have c₄ : ((4 : O) : L) = 4 := map_ofNat O.subtype 4
  have hMapOfNatIdentity : ((8 : O) : L) = 8 := map_ofNat O.subtype 8
  have hMapOfNatIdentity_4 : ((27 : O) : L) = 27 := map_ofNat O.subtype 27
  have hValueNonneg_71 : ((W'.Δ : O) : L) = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, c₂, c₄, hMapOfNatIdentity, hMapOfNatIdentity_4]
    ring
  have hNeInProof : ((W'.Δ : O) : L) ≠ 0 := by
    intro h
    rw [hValueNonneg_71] at h
    rw [h, map_zero] at hΔ
    exact zero_ne_one hΔ
  have hinv : ((W'.Δ : O) : L)⁻¹ ∈ O := by
    change v _ ≤ 1
    rw [map_inv₀, hValueNonneg_71, hΔ, inv_one]
  have : W'.IsElliptic := ⟨⟨⟨W'.Δ, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hNeInProof),
    Subtype.ext (inv_mul_cancel₀ hNeInProof)⟩, rfl⟩⟩
  have key := congrArg Subtype.val
    (W'.addSubMapCoeff_condition ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] 2)
  rw [Fin.sum_univ_three] at key
  have e₀ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 0) : O) : L) =
      z₀ ^ 2 - 2 * A * z₀ - 4 * B * z₁ + A ^ 2 := by
    simp [addSubMap, W', WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, c₂, c₄]
  have e₁ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 1) : O) : L) =
      2 * z₁ * z₀ + 2 * A * z₁ + 4 * B := by
    simp [addSubMap, W', WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, c₂, c₄]
  have e₂ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 2) : O) : L) = z₁ ^ 2 - 4 * z₀ := by
    simp [addSubMap, c₄]
  simp only [Subring.coe_add, Subring.coe_mul, e₀, e₁, e₂] at key
  have hc : ∀ c : O, v (c : L) ≤ 1 := fun c => c.2
  have small : ∀ (c : O) (f : L), v f < 1 → v ((c : L) * f) < 1 := fun c f hf => by
    rw [map_mul]
    exact mulLtOne_18 (hc c) (v.nonneg f) hf
  have : v (1 : L) < 1 := by
    simp only [Fin.isValue, Matrix.cons_val, OneMemClass.coe_one, one_pow] at key
    rw [← key]
    refine lt_of_le_of_lt (hvImpl _ _) (max_lt (lt_of_le_of_lt (hvImpl _ _) (max_lt ?_ ?_)) ?_)
    · exact small _ _ h₀
    · exact small _ _ h₁
    · exact small _ _ h₂
  simp at this

private lemma existsIco_2 {G : Type*} [AddGroup G] {T : G} {p : ℕ}
    (hT : addOrderOf T = p) (hp : 0 < p) (c : ℤ) (hc : c • T ≠ 0) :
    ∃ k ∈ Finset.Ico 1 p, c • T = k • T := by
  have h0 : 0 ≤ c % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : c % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  have hk : ((c % p).toNat : ℤ) = c % p := Int.toNat_of_nonneg h0
  have heq : c • T = (c % p).toNat • T := by
    rw [← natCast_zsmul, hk, ← mod_addOrderOf_zsmul T c, hT]
  refine ⟨(c % p).toNat, Finset.mem_Ico.2 ⟨?_, by omega⟩, heq⟩
  rcases Nat.eq_zero_or_pos (c % p).toNat with h | h
  · rw [h, zero_smul] at heq
    exact absurd heq hc
  · exact h

private lemma submoduleLeOne {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (hvImpl : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  hvImpl.apply_natCast_le_one (by simp) (by simp)

private lemma oneIdentity_251 {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (hvImpl : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) (hvp : v (p : L) < 1) :
    v (6 : L) = 1 := by
  have h6Impl : v (6 : L) ≤ 1 := by exact_mod_cast submoduleLeOne v hvImpl 6
  refine le_antisymm h6Impl (not_lt.1 fun hlt => ?_)
  have hnd : ¬ p ∣ 6 := fun hd => by
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  have hcop : Nat.Coprime 6 p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hL : (s : L) * 6 + (t : L) * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → L) hst
  have hint : ∀ n : ℤ, v (n : L) ≤ 1 := fun n =>
    hvImpl.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  have : v (1 : L) < 1 := by
    rw [← hL]
    refine lt_of_le_of_lt (hvImpl _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact mulLtOne_18 (hint s) (v.nonneg _) hlt
    · exact mulLtOne_18 (hint t) (v.nonneg _) hvp
  simp at this

private lemma qEqAffine {L : Type} [Field L] {W : WeierstrassCurve L}
    {P : W.toAffine.Point} (hP : P ≠ 0) : ∃ x y h, P = Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

private lemma xRepEqPow {L : Type} [Field L] (W : WeierstrassCurve L) (δ x y : L)
    (h : W.toAffine.Nonsingular x y) :
    xRepInProof W δ (Point.some x y h) = (36 * x + 3 * W.b₂) / δ ^ 2 := by
  simp [xRepInProof, Point.xRep]

theorem notOrXRep : AbsoluteValueWeierstrassCurve_5 := by
  intro L _ v W δ p T hvImpl hΔ hp hPBound hvp hc₄ hδ hT hint a b ha hb finsuppSingle_53
  classical
  by_contra hNeInProof
  rw [not_or] at hNeInProof
  obtain ⟨hValueNeZero_31, hCenterNeTop⟩ := hNeInProof
  have hX : ∀ c : ℤ, c • T ≠ 0 → v (xRepInProof W δ (c • T)) ≤ 1 := by
    intro c hc
    obtain ⟨k, hk, hTotalDegreeLePow⟩ := existsIco_2 hT hp.pos c hc
    rw [hTotalDegreeLePow]
    exact hint k hk
  have haddImpl : a • T + b • T ≠ 0 := fun h => hCenterNeTop (eq_neg_of_add_eq_zero_left h)
  have hsub : a • T - b • T ≠ 0 := fun h => hValueNeZero_31 (sub_eq_zero.mp h)
  have hX₃ := hX (a + b) (by rwa [add_zsmul])
  have hSubZsmulIdentity := hX (a - b) (by rwa [sub_zsmul])
  rw [add_zsmul] at hX₃
  rw [sub_zsmul, ← sub_eq_add_neg] at hSubZsmulIdentity
  have hX₁ := hX a ha
  have hX₂ := hX b hb
  obtain ⟨t, -, htsImpl⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (a • T) (b • T)
  obtain ⟨x₁, y₁, h₁, e₁⟩ := qEqAffine ha
  obtain ⟨x₂, y₂, h₂, e₂⟩ := qEqAffine hb
  obtain ⟨x₃, y₃, h₃, e₃⟩ := qEqAffine haddImpl
  obtain ⟨x₄, y₄, h₄, e₄⟩ := qEqAffine hsub
  rw [e₃, e₄, e₁, e₂, Point.sym2x_some_some, Point.addSubMap_sym2x_some_some] at htsImpl
  rw [e₁, xRepEqPow] at hX₁ finsuppSingle_53
  rw [e₂, xRepEqPow] at hX₂ finsuppSingle_53
  rw [e₃, xRepEqPow] at hX₃
  rw [e₄, xRepEqPow] at hSubZsmulIdentity
  have q₀ := congrFun htsImpl 0
  have q₁ := congrFun htsImpl 1
  have q₂ := congrFun htsImpl 2
  simp only [Fin.isValue, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at q₀ q₁ q₂
  rw [mul_one] at q₂
  subst q₂
  have hValueNonneg : δ ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hδ]; ring)
  have hValuationEqWithZero : 0 < v W.Δ := v.pos hΔ
  have hPowEqMapPow_4 : v δ ^ 12 = v W.Δ := by rw [← map_pow, hδ]
  have hnatImpl : ∀ n : ℕ, v (n : L) ≤ 1 := submoduleLeOne v hvImpl
  set X₁ := (36 * x₁ + 3 * W.b₂) / δ ^ 2 with addSubMapInProof_2
  set X₂ := (36 * x₂ + 3 * W.b₂) / δ ^ 2 with addSubMapInProof
  set X₃ := (36 * x₃ + 3 * W.b₂) / δ ^ 2 with addSubMapInProof_4
  set X₄ := (36 * x₄ + 3 * W.b₂) / δ ^ 2 with addSubMapInProof_3
  set A := -27 * W.c₄ / δ ^ 4 with hAEqAdd
  set B := -54 * W.c₆ / δ ^ 6 with hBdefImpl
  have hA : v A ≤ 1 := by
    have memComplSingletonIff_3 : v (27 : L) ≤ 1 := by exact_mod_cast hnatImpl 27
    have : v A ^ 3 ≤ 1 := by
      rw [hAEqAdd, map_div₀, map_mul, v.map_neg, div_pow, map_pow, ← pow_mul, mul_pow,
        show 4 * 3 = 12 by rfl, hPowEqMapPow_4, div_le_one hValuationEqWithZero]
      calc v 27 ^ 3 * v W.c₄ ^ 3 ≤ 1 * v W.Δ :=
            mul_le_mul (pow_le_one₀ (v.nonneg _) memComplSingletonIff_3) hc₄ (by positivity) zero_le_one
        _ = v W.Δ := one_mul _
    exact (pow_le_one_iff_of_nonneg (v.nonneg A) (by norm_num)).1 this
  have hB : v B ≤ 1 := by
    have hLogEqLogLeSubOneOfPos : v (54 : L) ≤ 1 := by exact_mod_cast hnatImpl 54
    have h1728 : v (1728 : L) ≤ 1 := by exact_mod_cast hnatImpl 1728
    have hValueNeZero_19 : v W.c₆ ^ 2 ≤ v W.Δ := by
      have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 + -(1728 * W.Δ) := by linear_combination W.c_relation
      rw [← map_pow, hrel]
      refine (hvImpl _ _).trans (max_le ?_ ?_)
      · rw [map_pow]; exact hc₄
      · rw [v.map_neg, map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) h1728)
    have : v B ^ 2 ≤ 1 := by
      rw [hBdefImpl, map_div₀, map_mul, v.map_neg, div_pow, map_pow, ← pow_mul, mul_pow,
        show 6 * 2 = 12 by rfl, hPowEqMapPow_4, div_le_one hValuationEqWithZero]
      calc v 54 ^ 2 * v W.c₆ ^ 2 ≤ 1 * v W.Δ :=
            mul_le_mul (pow_le_one₀ (v.nonneg _) hLogEqLogLeSubOneOfPos) hValueNeZero_19 (by positivity) zero_le_one
        _ = v W.Δ := one_mul _
    exact (pow_le_one_iff_of_nonneg (v.nonneg B) (by norm_num)).1 this
  have hdisc : v (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = 1 := by
    have hu : δ ^ 12 * (δ ^ 12)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hValueNonneg)
    have : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 6 ^ 12 := by
      rw [hAEqAdd, hBdefImpl]
      linear_combination (-1259712 / δ ^ 12) * W.c_relation - (6 ^ 12 / δ ^ 12) * hδ +
        6 ^ 12 * hu
    rw [this, map_pow, oneIdentity_251 v hvImpl hp hPBound hvp, one_pow]
  have id₂ : (X₁ + X₂) ^ 2 - 4 * (X₁ * X₂) = (X₁ - X₂) ^ 2 := by ring
  have hPowIdentity_843 : (X₁ * X₂) ^ 2 - 2 * A * (X₁ * X₂) - 4 * B * (X₁ + X₂) + A ^ 2 =
      (X₁ - X₂) ^ 2 * (X₃ * X₄) := by
    rw [addSubMapInProof_2, addSubMapInProof, addSubMapInProof_4, addSubMapInProof_3, hAEqAdd, hBdefImpl, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    linear_combination (-(36 ^ 4 / δ ^ 8)) * q₀ - (36 ^ 3 * 3 * W.b₂ / δ ^ 8) * q₁ +
      (419904 / δ ^ 8) * W.b_relation
  have id₁ : 2 * (X₁ + X₂) * (X₁ * X₂) + 2 * A * (X₁ + X₂) + 4 * B =
      (X₁ - X₂) ^ 2 * (X₃ + X₄) := by
    rw [addSubMapInProof_2, addSubMapInProof, addSubMapInProof_4, addSubMapInProof_3, hAEqAdd, hBdefImpl, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    linear_combination (-(36 ^ 3 / δ ^ 6)) * q₁
  have hsq : v ((X₁ - X₂) ^ 2) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ (v.nonneg _) finsuppSingle_53 two_ne_zero
  refine subringWeierstrassCurve v hvImpl A B (X₁ * X₂) (X₁ + X₂) hA hB hdisc ?_ ?_ ?_ ?_ ?_
  · rw [map_mul]; exact mulLeOne_38 hX₁ (v.nonneg _) hX₂
  · exact (hvImpl _ _).trans (max_le hX₁ hX₂)
  · rw [hPowIdentity_843, map_mul, map_mul]
    exact mulLtOne_24 (v.nonneg _) hsq
      (mulLeOne_38 hX₃ (v.nonneg _) hSubZsmulIdentity)
  · rw [id₁, map_mul]
    exact mulLtOne_24 (v.nonneg _) hsq ((hvImpl _ _).trans (max_le hX₃ hSubZsmulIdentity))
  · rw [id₂]; exact hsq

end Corollaries
