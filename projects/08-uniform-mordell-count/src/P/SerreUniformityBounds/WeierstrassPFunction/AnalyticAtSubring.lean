module
public import P.SerreUniformityBounds.WeierstrassPFunction.CorollariesCondition2
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.WeierstrassCurveAffine
public import P.SerreUniformityBounds.WeierstrassPFunction.Subring

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology
open scoped Classical
open IteratedDerivFunIdZeroIteratedTheory

private theorem unfoldEqInProof_61 {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (weierstrassCurve_2 j₀ t).a₁ = 0 ∧ (weierstrassCurve_2 j₀ t).a₂ = 0 ∧ (weierstrassCurve_2 j₀ t).a₃ = 0 := by
  unfold weierstrassCurve_2
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem powIdentity_309 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem mulIdentity_626 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h₁, h₂, h₃]
  ring

private def icoInProof_11 {R : Type} [CommRing R] (a b : R) (x : ℕ → R) (e : R) (p : ℕ) : R :=
  (-48 * a + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + 2 * a)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, (4 * (x k ^ 3 + a * x k + b))) ^ 2 * e ^ p

private theorem icoIdentity_30 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (x : ℕ → R) (e : R) (p : ℕ) :
    φ (icoInProof_11 a b x e p) = icoInProof_11 (φ a) (φ b) (fun k ↦ φ (x k)) (φ e) p := by
  simp [icoInProof_11, map_sum, map_prod, map_ofNat]

private theorem icoXRepEqIco {K : Type} [Field K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {p : ℕ} (hp : 1 ≤ p) (T : W.toAffine.Point) :
    icoXRep W p T = icoInProof_11 W.a₄ W.a₆ (fun k ↦ (k • T).xRep 0) W.Δ⁻¹ p := by
  have hb₂ : W.b₂ = 0 := by simp [b₂, h₁, h₂]
  have hNormLtOne : W.b₄ = 2 * W.a₄ := by simp [b₄, h₁, h₃]
  have hNormLtOne_2 : W.b₆ = 4 * W.a₆ := by simp [b₆, h₃]
  have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) =
      ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hb₂, hNormLtOne]; ring
  have hq : ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, (4 * ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [twoCubic, hb₂, hNormLtOne, hNormLtOne_2]; ring
  rw [icoXRep, icoTwoCubic, hs, hq, mulIdentity_626 h₁ h₂ h₃, icoInProof_11, mul_div_assoc, div_div,
    ← pow_succ, Nat.sub_add_cancel hp, div_eq_mul_inv, ← inv_pow, mul_assoc]

private def corollariesInProof_386 {R : Type} [CommRing R] (a b x₁ x₂ : R) : R :=
  x₂ * (4 * (x₁ ^ 3 + a * x₁ + b)) - (x₁ ^ 4 - 2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2)

private def corollariesInProof_368 {R : Type} [CommRing R] (a b u v w z : R) : R :=
  (w + z) * (u - v) ^ 2 - (2 * (u ^ 3 + v ^ 3 + a * (u + v) + 2 * b) - 2 * (u + v) * (u - v) ^ 2)

private theorem mapOfNatEq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) : φ (corollariesInProof_386 a b x₁ x₂) = corollariesInProof_386 (φ a) (φ b) (φ x₁) (φ x₂) := by
  simp [corollariesInProof_386, map_ofNat]

private theorem mapOfNatEq_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v w z : R) :
    φ (corollariesInProof_368 a b u v w z) = corollariesInProof_368 (φ a) (φ b) (φ u) (φ v) (φ w) (φ z) := by
  simp [corollariesInProof_368, map_ofNat]

private theorem addNeXRep {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 ≠ Q.xRep 0) :
    P + Q ≠ 0 ∧ corollariesInProof_368 W.a₄ W.a₆ (P.xRep 0) (Q.xRep 0) ((P + Q).xRep 0) ((P - Q).xRep 0) = 0 := by
  classical
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  refine ⟨by rw [Affine.Point.add_of_X_ne hx]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx, Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]
  have e₁ := (W.toAffine.equation_iff x₁ y₁).1 hP'.1
  have e₂ := (W.toAffine.equation_iff x₂ y₂).1 hQ'.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hx)
  simp only [Matrix.cons_val_zero, corollariesInProof_368]
  rw [← add_div, div_mul_cancel₀ _ hd]
  simp only [h₁, h₂, h₃] at e₁ e₂ ⊢
  linear_combination 2 * e₁ + 2 * e₂

private theorem affineDistinct_2 {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • Affine.Point.some x y h ≠ 0 ∧
      corollariesInProof_386 W.a₄ W.a₆ x ((2 • Affine.Point.some x y h).xRep 0) = 0 := by
  classical
  have hNeInProof : y ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro e
    apply hy
    have isUnitInProof_124 : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 isUnitInProof_124).resolve_left h2
  have e := (W.toAffine.equation_iff x y).1 h.1
  simp only [h₁, h₃, h₂] at e
  have hc : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
    simp only [b₂, b₄, b₆, h₁, h₂, h₃]
    ring
  have hc0 : 4 * (x ^ 3 + W.a₄ * x + W.a₆) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine mul_ne_zero h4 ?_
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [two_nsmul]
  refine ⟨by rw [Affine.Point.add_self_of_Y_ne hNeInProof]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_self_of_Y_ne h hNeInProof]
  simp only [Matrix.cons_val_zero, corollariesInProof_386]
  rw [hc, div_mul_cancel₀ _ hc0]
  simp only [b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem xRepIdentity_7 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

private theorem xRepDistinct_5 {F : Type} [Field F] {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {p k : ℕ} (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    (k • P).xRep 0 ≠ P.xRep 0 := by
  intro h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have coreInProof : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rcases (Affine.Point.xRep_eq_xRep_iff.1 (xRepIdentity_7 coreInProof hP0 h)) with h' | h'
  · have : (k - 1) • P = 0 := by
      have : k • P = (k - 1) • P + P := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [this] at h'
      simpa using h'
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have : (k + 1) • P = 0 := by rw [succ_nsmul, h', neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

private theorem affineIdentity_11 {W : WeierstrassCurve ℂ} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) (x : ℕ → ℂ) {y : ℂ}
    (hS : W.toAffine.Nonsingular (x 1) y) (hy : y ≠ 0)
    (hd : corollariesInProof_386 W.a₄ W.a₆ (x 1) (x 2) = 0)
    (hs : ∀ k ∈ Finset.Icc 2 (p - 2), corollariesInProof_368 W.a₄ W.a₆ (x k) (x 1) (x (k + 1)) (x (k - 1)) = 0)
    (hNeInProof : ∀ k ∈ Finset.Icc 2 (p - 2), x k ≠ x 1) (hlast : x (p - 1) = x 1) :
    addOrderOf (Affine.Point.some _ _ hS) = p ∧
      ∀ k, 0 < k → k < p → (k • Affine.Point.some _ _ hS).xRep 0 = x k := by
  have := Fact.mk hp
  set S := Affine.Point.some _ _ hS with hSdef
  have hS0 : S ≠ 0 := Affine.Point.some_ne_zero _
  have hSLeStep : S.xRep 0 = x 1 := by simp [hSdef]
  have key : ∀ k, 1 ≤ k → k + 1 ≤ p - 1 → (k • S ≠ 0 ∧ (k • S).xRep 0 = x k) ∧
      ((k + 1) • S ≠ 0 ∧ ((k + 1) • S).xRep 0 = x (k + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨by simpa using hS0, by simp [hSLeStep]⟩, ?_⟩
      obtain ⟨hPowEqLeRfl, hdSImpl⟩ := affineDistinct_2 h₁ h₂ h₃ two_ne_zero hS hy
      refine ⟨hPowEqLeRfl, ?_⟩
      have e := (W.toAffine.equation_iff (x 1) y).1 hS.1
      simp only [h₁, h₂, h₃] at e
      have hc0 : 4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0
        apply hy
        have : y ^ 2 = 0 := by linear_combination e + h0
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp only [corollariesInProof_386] at hd hdSImpl
      have : ((2 • S).xRep 0 - x 2) * (4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆)) = 0 := by
        linear_combination hdSImpl - hd
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hc0
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨hk0Impl, hkx⟩, ⟨hPowEqLeSelfPow_5, hXRep_22⟩⟩ := ih (by omega)
      refine ⟨⟨hPowEqLeSelfPow_5, hXRep_22⟩, ?_⟩
      have hmem : k + 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hxneImpl : ((k + 1) • S).xRep 0 ≠ S.xRep 0 := by rw [hXRep_22, hSLeStep]; exact hNeInProof _ hmem
      obtain ⟨hRangeEqSumNonneg, hsum⟩ := addNeXRep h₁ h₂ h₃ hPowEqLeSelfPow_5 hS0 hxneImpl
      have haddImpl : (k + 1) • S + S = (k + 1 + 1) • S := (succ_nsmul S (k + 1)).symm
      have hsub : (k + 1) • S - S = k • S := by rw [succ_nsmul, add_sub_cancel_right]
      rw [haddImpl, hsub, hXRep_22, hSLeStep, hkx] at hsum
      rw [haddImpl] at hRangeEqSumNonneg
      refine ⟨hRangeEqSumNonneg, ?_⟩
      have h' := hs _ hmem
      simp only [Nat.add_sub_cancel] at h'
      simp only [corollariesInProof_368] at hsum h'
      have hd2Impl : (x (k + 1) - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (hNeInProof _ hmem))
      have : (((k + 1 + 1) • S).xRep 0 - x (k + 1 + 1)) * (x (k + 1) - x 1) ^ 2 = 0 := by
        linear_combination hsum - h'
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hd2Impl
  have hallImpl : ∀ k, 0 < k → k < p → k • S ≠ 0 ∧ (k • S).xRep 0 = x k := by
    intro k hk hkp
    by_cases hk2Impl : k + 1 ≤ p - 1
    · exact (key k hk hk2Impl).1
    · have h := (key (p - 2) (by omega) (by omega)).2
      have hk' : p - 2 + 1 = k := by omega
      rw [hk'] at h
      exact h
  refine ⟨?_, fun k hk hkp ↦ (hallImpl k hk hkp).2⟩
  obtain ⟨hAlgebraMapNeZero, hLogLeLx⟩ := hallImpl (p - 1) (by omega) (by omega)
  have hxr : ((p - 1) • S).xRep = S.xRep :=
    xRepIdentity_7 hAlgebraMapNeZero hS0 (by rw [hLogLeLx, hlast, hSLeStep])
  have hsplit : (p - 1) • S = (p - 2) • S + S := by
    rw [← succ_nsmul]
    congr 1
    omega
  have hpS : p • S = 0 := by
    rcases Affine.Point.xRep_eq_xRep_iff.1 hxr with h | h
    · exfalso
      rw [hsplit, add_eq_right] at h
      exact (hallImpl (p - 2) (by omega) (by omega)).1 h
    · have : p • S = (p - 1) • S + S := by
        rw [← succ_nsmul]
        congr 1
        omega
      rw [this, h, neg_add_cancel]
  exact addOrderOf_eq_prime hpS hS0

private noncomputable def subringInProof_349 (j₀ : ℤ) : subringInProof_317 :=
  if j₀ = 1728 then -27 else -27 * subringInProof_221

private noncomputable def subringInProof_403 (j₀ : ℤ) : subringInProof_317 :=
  if j₀ = 1728 then -54 * subringInProof_221 else -54

private theorem subringEqT (t : ℂ) : subringInProof_260 t subringInProof_221 = t := rfl

private theorem subringIdentity_52 (j₀ : ℤ) (t : ℂ) :
    subringInProof_260 t (subringInProof_349 j₀) = (weierstrassCurve_2 j₀ t).a₄ := by
  unfold subringInProof_349 weierstrassCurve_2
  split_ifs <;> simp [subringEqT, map_ofNat]

private theorem subringIdentity_41 (j₀ : ℤ) (t : ℂ) :
    subringInProof_260 t (subringInProof_403 j₀) = (weierstrassCurve_2 j₀ t).a₆ := by
  unfold subringInProof_403 weierstrassCurve_2
  split_ifs <;> simp [subringEqT, map_ofNat]

private theorem subringIdentity_50 (j₀ : ℤ) :
    subringLaurentSeries_2 (subringInProof_349 j₀) = (weierstrassCurveLaurentSeries ℂ j₀).a₄ := by
  unfold subringInProof_349 weierstrassCurveLaurentSeries weierstrassCurve_2
  split_ifs <;> simp [subringEqHahnSeries, map_ofNat]

private theorem subringIdentity_44 (j₀ : ℤ) :
    subringLaurentSeries_2 (subringInProof_403 j₀) = (weierstrassCurveLaurentSeries ℂ j₀).a₆ := by
  unfold subringInProof_403 weierstrassCurveLaurentSeries weierstrassCurve_2
  split_ifs <;> simp [subringEqHahnSeries, map_ofNat]

private noncomputable def subringInProof_381 (f : ℕ → ℂ → ℂ) (p : ℕ)
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) (k : ℕ) : subringInProof_317 :=
  ⟨if 0 < k ∧ k < p then f k else 0, by
    show AnalyticAt ℂ _ 0
    split_ifs with h
    exacts [hf k h.1 h.2, analyticAt_const]⟩

private theorem subringIdentity_54 {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) (t : ℂ) :
    subringInProof_260 t (subringInProof_381 f p hf k) = f k t := by
  show (if 0 < k ∧ k < p then f k else 0) t = f k t
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem subringEqHahnSeries_2 {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) :
    subringLaurentSeries_2 (subringInProof_381 f p hf k) = HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 (f k)) := by
  show HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 (if 0 < k ∧ k < p then f k else 0)) = _
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem icoIdentity_27 {R : Type} [CommRing R] (a b e : R) {x x' : ℕ → R} {p : ℕ}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = x' k) :
    icoInProof_11 a b x e p = icoInProof_11 a b x' e p := by
  unfold icoInProof_11
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k hk], Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]]

private theorem yNeZero_8 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : F} (h : W.toAffine.Nonsingular x y) {p : ℕ}
    (hP : addOrderOf (Affine.Point.some x y h) = p) (hp : 3 ≤ p) : y ≠ 0 := by
  intro hy0
  have hneg : y = W.toAffine.negY x y := by simp [Affine.negY, h₁, h₃, hy0]
  have h2 : 2 • Affine.Point.some x y h = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hneg]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hP] at hd
  have := Nat.le_of_dvd two_pos hd
  omega

private theorem xRepEqZero {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    corollariesInProof_386 W.a₄ W.a₆ (P.xRep 0) ((2 • P).xRep 0) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have := (affineDistinct_2 h₁ h₂ h₃ h2 h (yNeZero_8 h₁ h₃ h hP hp)).2
    simpa only [Affine.Point.xRep_some, Matrix.cons_val_zero] using this

private theorem xRepNeZero_2 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    P.xRep 0 ^ 3 + W.a₄ * P.xRep 0 + W.a₆ ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have hy := yNeZero_8 h₁ h₃ h hP hp
    have e := (W.toAffine.equation_iff x y).1 h.1
    simp only [h₁, h₂, h₃] at e
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this

private theorem xRepEqZero_2 {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point} {p k : ℕ}
    (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    corollariesInProof_368 W.a₄ W.a₆ ((k • P).xRep 0) (P.xRep 0) (((k + 1) • P).xRep 0)
      (((k - 1) • P).xRep 0) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have coreInProof : k • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h := (addNeXRep h₁ h₂ h₃ coreInProof hP0 (xRepDistinct_5 hP hk hkp)).2
  have hs : k • P = (k - 1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [← succ_nsmul] at h
  rwa [show k • P - P = (k - 1) • P by rw [hs, add_sub_cancel_right]] at h

private theorem xRepIdentity_23 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} {p : ℕ} (hP : addOrderOf P = p) (hp : 1 ≤ p) :
    ((p - 1) • P).xRep 0 = P.xRep 0 := by
  have h : (p - 1) • P + P = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, ← hP, addOrderOf_nsmul_eq_zero]
  rw [eq_neg_of_add_eq_zero_left h, Affine.Point.xRep_neg]

theorem analyticAtSubring_2 : ToAffinePointCondition_2 := by
  intro j₀ p T f hMulLeAdd hp hPBound hT hf
  have hfaImpl : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0 := fun k h1 h2 ↦ (hf k h1 h2).1
  set X := subringInProof_381 f p hfaImpl with hAlgebraMapEqEval
  set A := subringInProof_349 j₀ with hAEqAdd
  set B := subringInProof_403 j₀ with hBdefImpl
  set D : subringInProof_317 := -16 * (4 * A ^ 3 + 27 * B ^ 2) with denInProof_12
  have hsL := unfoldEqInProof_61 j₀ (HahnSeries.single 1 1 : LaurentSeries ℂ)
  have hs := fun t : ℂ ↦ unfoldEqInProof_61 j₀ t
  have isIntegralInProof_181 : ∀ t, subringInProof_260 t A = (weierstrassCurve_2 j₀ t).a₄ := subringIdentity_52 j₀
  have hBt : ∀ t, subringInProof_260 t B = (weierstrassCurve_2 j₀ t).a₆ := subringIdentity_41 j₀
  have hDt : ∀ t, subringInProof_260 t D = (weierstrassCurve_2 j₀ t).Δ := by
    intro t
    rw [powIdentity_309 (hs t).1 (hs t).2.1 (hs t).2.2, ← isIntegralInProof_181, ← hBt]
    simp [denInProof_12, map_ofNat]
  have hD0 : subringInProof_260 0 D ≠ 0 := by
    rw [hDt, powIdentity_309 (hs 0).1 (hs 0).2.1 (hs 0).2.2]
    rcases hMulLeAdd with h | h <;> simp [h, weierstrassCurve_2]
  set E := subringInProof_286 D hD0 with hBallIdentity_2
  have derivInProof_3 : ∀ k, 0 < k → k < p → subringLaurentSeries_2 (X k) = (k • T).xRep 0 := fun k h1 h2 ↦ by
    rw [hAlgebraMapEqEval, subringEqHahnSeries_2 hfaImpl h1 h2, (hf k h1 h2).2]
  have algebraicClosureInProof_18 : ∀ k, 0 < k → k < p → ∀ t, subringInProof_260 t (X k) = f k t := fun k h1 h2 t ↦
    subringIdentity_54 hfaImpl h1 h2 t
  have hCoeffMemL : subringLaurentSeries_2 A = (weierstrassCurveLaurentSeries ℂ j₀).a₄ := subringIdentity_50 j₀
  have hAlgebraMapIdentity_8 : subringLaurentSeries_2 B = (weierstrassCurveLaurentSeries ℂ j₀).a₆ := subringIdentity_44 j₀
  have hDL : subringLaurentSeries_2 D = (weierstrassCurveLaurentSeries ℂ j₀).Δ := by
    rw [powIdentity_309 hsL.1 hsL.2.1 hsL.2.2]
    simp [denInProof_12, hCoeffMemL, hAlgebraMapIdentity_8, map_ofNat]
  have liminfInProof : subringLaurentSeries_2 E = (weierstrassCurveLaurentSeries ℂ j₀).Δ⁻¹ := by rw [hBallIdentity_2, subringIdentity_27, hDL]
  have hp1 : 0 < 1 := one_pos
  have hIcoEqLeRfl : 1 < p := by omega
  have hEncardEqLtOfLeOfLt : T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (powerSeries_3 (f 1)) := by
    have := (hf 1 hp1 hIcoEqLeRfl).2
    rwa [one_nsmul] at this
  obtain ⟨T₀, hT₀, hPowerSeriesHPBound⟩ := weierstrassCurveAffine_2 ℂ j₀ p T (powerSeries_3 (f 1)) hp hPBound hT hEncardEqLtOfLeOfLt
  have hx0 : ∀ k, 0 < k → k < p → (k • T₀).xRep 0 = f k 0 := by
    intro k h1 h2
    obtain ⟨x, hx, hc⟩ := hPowerSeriesHPBound k h1 h2
    rw [(hf k h1 h2).2] at hx
    rw [← hc, ← HahnSeries.ofPowerSeries_injective hx, constantCoeffIdentity_6]
  have hL2 : (2 : LaurentSeries ℂ) ≠ 0 := by
    have h := (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := ℂ)) HahnSeries.C_injective).2
      (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at h
  have hDLeCard : ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t (corollariesInProof_386 A B (X 1) (X 2)) = 0 := by
    refine subringEqZero_2 ?_
    rw [mapOfNatEq, hCoeffMemL, hAlgebraMapIdentity_8, derivInProof_3 1 hp1 hIcoEqLeRfl, derivInProof_3 2 two_pos (by omega), one_nsmul]
    exact xRepEqZero hsL.1 hsL.2.1 hsL.2.2 hL2 hT (by omega)
  have hsG : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2),
      subringInProof_260 t (corollariesInProof_368 A B (X k) (X 1) (X (k + 1)) (X (k - 1))) = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ subringEqZero_2 ?_
    obtain ⟨hk1Impl, hk2Impl⟩ := Finset.mem_Icc.1 hk
    rw [mapOfNatEq_2, hCoeffMemL, hAlgebraMapIdentity_8, derivInProof_3 k (by omega) (by omega), derivInProof_3 1 hp1 hIcoEqLeRfl,
      derivInProof_3 (k + 1) (by omega) (by omega), derivInProof_3 (k - 1) (by omega) (by omega), one_nsmul]
    exact xRepEqZero_2 hsL.1 hsL.2.1 hsL.2.2 hT hk1Impl (by omega)
  have hPowLeG_3 : ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t (X (p - 1) - X 1) = 0 := by
    refine subringEqZero_2 ?_
    rw [map_sub, derivInProof_3 (p - 1) (by omega) (by omega), derivInProof_3 1 hp1 hIcoEqLeRfl, one_nsmul,
      xRepIdentity_23 hT (by omega), sub_self]
  have valuationAlgebraMap_5 : ∀ g : subringInProof_317, subringInProof_260 0 g ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t g ≠ 0 :=
    fun g hg ↦ (analyticAtInProof_35 g).continuousAt.eventually_ne hg
  have hZMod_6 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2), subringInProof_260 t (X k - X 1) ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ valuationAlgebraMap_5 _ ?_
    obtain ⟨hk1Impl, hk2Impl⟩ := Finset.mem_Icc.1 hk
    rw [map_sub, algebraicClosureInProof_18 k (by omega) (by omega), algebraicClosureInProof_18 1 hp1 hIcoEqLeRfl, ← hx0 k (by omega) (by omega),
      ← hx0 1 hp1 hIcoEqLeRfl, one_nsmul, sub_ne_zero]
    exact xRepDistinct_5 hT₀ hk1Impl (by omega)
  have rangeConst : ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t (X 1 ^ 3 + A * X 1 + B) ≠ 0 := by
    refine valuationAlgebraMap_5 _ ?_
    have hs0 := hs 0
    simp only [map_add, map_mul, map_pow, algebraicClosureInProof_18 1 hp1 hIcoEqLeRfl, isIntegralInProof_181, hBt, ← hx0 1 hp1 hIcoEqLeRfl, one_nsmul]
    exact xRepNeZero_2 hs0.1 hs0.2.1 hs0.2.2 hT₀ (by omega)
  have hcompG : ∀ᶠ t in 𝓝 (0 : ℂ), subringInProof_260 t D ≠ 0 := valuationAlgebraMap_5 D hD0
  let y : ℂ → ℂ := fun t ↦ Classical.choose
    (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (weierstrassCurve_2 j₀ t).a₄ * f 1 t + (weierstrassCurve_2 j₀ t).a₆))
  have hy : ∀ t, f 1 t ^ 3 + (weierstrassCurve_2 j₀ t).a₄ * f 1 t + (weierstrassCurve_2 j₀ t).a₆ = y t * y t :=
    fun t ↦ Classical.choose_spec
      (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (weierstrassCurve_2 j₀ t).a₄ * f 1 t + (weierstrassCurve_2 j₀ t).a₆))
  let S : (t : ℂ) → (weierstrassCurve_2 j₀ t).toAffine.Point := fun t ↦
    if h : (weierstrassCurve_2 j₀ t).toAffine.Nonsingular (f 1 t) (y t) then Affine.Point.some _ _ h else 0
  set J : subringInProof_317 := (-48 * A) ^ 3 * E with hJdef
  have hJImpl : (fun t : ℂ ↦ jInv (weierstrassCurve_2 j₀ t)) = (J : ℂ → ℂ) := by
    funext t
    show _ = subringInProof_260 t J
    rw [jInv, mulIdentity_626 (hs t).1 (hs t).2.1 (hs t).2.2, div_eq_mul_inv, hJdef, map_mul, map_pow,
      map_mul, hBallIdentity_2, subringIdentity_21, hDt, isIntegralInProof_181]
    simp [map_ofNat]
  refine ⟨(icoInProof_11 A B X E p : subringInProof_317), S, analyticAtInProof_35 _, ?_, ?_, ?_, ?_,
    ?_⟩
  · show subringLaurentSeries_2 _ = _
    rw [icoIdentity_30, hCoeffMemL, hAlgebraMapIdentity_8, liminfInProof, icoXRepEqIco hsL.1 hsL.2.1 hsL.2.2 (by omega) T]
    refine icoIdentity_27 _ _ _ fun k hk ↦ ?_
    obtain ⟨hk1Impl, hk2Impl⟩ := Finset.mem_Ico.1 hk
    exact derivInProof_3 k (by omega) hk2Impl
  · rw [hJImpl]
    exact analyticAtInProof_35 J
  · rw [hJImpl]
    show subringLaurentSeries_2 J = _
    rw [hJdef, map_mul, map_pow, map_mul, liminfInProof, hCoeffMemL, jInv, mulIdentity_626 hsL.1 hsL.2.1 hsL.2.2,
      div_eq_mul_inv]
    simp [map_ofNat]
  · filter_upwards [nhdsWithin_le_nhds hcompG, self_mem_nhdsWithin] with t hΔ ht
    rw [hDt] at hΔ
    have ht0Impl : t ≠ 0 := ht
    intro h
    rw [jInv, div_eq_iff hΔ, mulIdentity_626 (hs t).1 (hs t).2.1 (hs t).2.2,
      powIdentity_309 (hs t).1 (hs t).2.1 (hs t).2.2] at h
    rcases hMulLeAdd with hj | hj <;> simp [hj, weierstrassCurve_2] at h
    · exact ht0Impl h
    · exact ht0Impl (pow_eq_zero_iff two_ne_zero |>.1
        (by linear_combination (1 / 2176782336 : ℂ) * h))
  · filter_upwards [hDLeCard, hsG, hPowLeG_3, hZMod_6, rangeConst, hcompG] with t h1 h2 h3 h4 h5 h6Impl
    rw [mapOfNatEq, isIntegralInProof_181, hBt, algebraicClosureInProof_18 1 hp1 hIcoEqLeRfl, algebraicClosureInProof_18 2 two_pos (by omega)] at h1
    have h2' : ∀ k ∈ Finset.Icc 2 (p - 2), corollariesInProof_368 (weierstrassCurve_2 j₀ t).a₄ (weierstrassCurve_2 j₀ t).a₆
        (f k t) (f 1 t) (f (k + 1) t) (f (k - 1) t) = 0 := fun k hk ↦ by
      obtain ⟨hk1Impl, hk2Impl⟩ := Finset.mem_Icc.1 hk
      have := h2 k hk
      rwa [mapOfNatEq_2, isIntegralInProof_181, hBt, algebraicClosureInProof_18 k (by omega) (by omega), algebraicClosureInProof_18 1 hp1 hIcoEqLeRfl,
        algebraicClosureInProof_18 (k + 1) (by omega) (by omega), algebraicClosureInProof_18 (k - 1) (by omega) (by omega)] at this
    rw [map_sub, algebraicClosureInProof_18 (p - 1) (by omega) (by omega), algebraicClosureInProof_18 1 hp1 hIcoEqLeRfl, sub_eq_zero] at h3
    have h4Impl : ∀ k ∈ Finset.Icc 2 (p - 2), f k t ≠ f 1 t := fun k hk ↦ by
      obtain ⟨hk1Impl, hk2Impl⟩ := Finset.mem_Icc.1 hk
      have := h4 k hk
      rwa [map_sub, algebraicClosureInProof_18 k (by omega) (by omega), algebraicClosureInProof_18 1 hp1 hIcoEqLeRfl, sub_ne_zero] at this
    rw [map_add, map_add, map_mul, map_pow, algebraicClosureInProof_18 1 hp1 hIcoEqLeRfl, isIntegralInProof_181, hBt] at h5
    rw [hDt] at h6Impl
    have hytImpl : y t ≠ 0 := by
      intro h0
      apply h5
      rw [hy t, h0, mul_zero]
    have hns : (weierstrassCurve_2 j₀ t).toAffine.Nonsingular (f 1 t) (y t) := by
      refine ((weierstrassCurve_2 j₀ t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero h6Impl).1 ?_
      rw [Affine.equation_iff]
      simp only [(hs t).1, (hs t).2.1, (hs t).2.2]
      linear_combination (-1 : ℂ) * hy t
    have hSt : S t = Affine.Point.some _ _ hns := by simp [S, hns]
    obtain ⟨hordImpl, hmul⟩ := affineIdentity_11 (hs t).1 (hs t).2.1 (hs t).2.2 hp hPBound
      (fun k ↦ f k t) hns hytImpl h1 h2' h4Impl h3
    rw [hSt]
    refine ⟨hordImpl, ?_, hmul⟩
    show subringInProof_260 t (icoInProof_11 A B X E p) = _
    rw [icoIdentity_30, icoXRepEqIco (hs t).1 (hs t).2.1 (hs t).2.2 (by omega), hBallIdentity_2,
      subringIdentity_21, hDt, isIntegralInProof_181, hBt]
    refine icoIdentity_27 _ _ _ fun k hk ↦ ?_
    obtain ⟨hk1Impl, hk2Impl⟩ := Finset.mem_Ico.1 hk
    rw [algebraicClosureInProof_18 k (by omega) hk2Impl, hmul k (by omega) hk2Impl]

end Corollaries
