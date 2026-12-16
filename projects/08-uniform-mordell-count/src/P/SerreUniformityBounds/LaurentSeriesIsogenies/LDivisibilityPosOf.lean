module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private noncomputable def toAffinePoint_20 {R : Type} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → R
  | .zero => 0
  | .some _ y _ => y

private lemma pEqAffine {F : Type} [Field F] {W : WeierstrassCurve.Affine F} (P : W.Point)
    (hP : P ≠ 0) : ∃ h : W.Nonsingular (P.xRep 0) (toAffinePoint_20 P), P = .some _ _ h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨h, rfl⟩

private lemma affineIdentity_3 {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

section Transfer

variable {A K L : Type} [CommRing A] [Field K] [Field L] (τ : A →+* K) (σ : A →+* L)
  (W : WeierstrassCurve A)

private lemma toAffineEquation (hτ : Function.Injective τ) {x y : A}
    (h : (W.map τ).toAffine.Equation (τ x) (τ y)) : (W.map σ).toAffine.Equation (σ x) (σ y) :=
  ((map_equation (W := W.toAffine) (hf := hτ) x y).mp h).map σ

private lemma valueNeZero_24 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    (h₁ : (W.map τ).toAffine.Equation (τ x₁) (τ y₁))
    (h₂ : (W.map τ).toAffine.Equation (τ x₂) (τ y₂))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂))) :
    ∃ ℓ : A, (W.map τ).toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) = τ ℓ ∧
      (W.map σ).toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ ℓ ∧
      ¬(σ x₁ = σ x₂ ∧ σ y₁ = (W.map σ).toAffine.negY (σ x₂) (σ y₂)) := by
  classical
  by_cases hx : τ x₁ = τ x₂
  · have hy : τ y₁ ≠ (W.map τ).toAffine.negY (τ x₂) (τ y₂) := fun hy => hxy ⟨hx, hy⟩
    have hyyImpl : τ y₁ = τ y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    obtain rfl : x₁ = x₂ := hτ hx
    obtain rfl : y₁ = y₂ := hτ hyyImpl
    have hNeInProof : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [map_sub, ← map_negY]
      exact sub_ne_zero.mpr hy
    obtain ⟨u, hu⟩ := hu₂ hNeInProof
    have hσ : σ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    refine ⟨(3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * ↑u⁻¹, ?_, ?_, ?_⟩
    · rw [slope_of_Y_ne rfl hy, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat τ]
    · have powersInProof : σ y₁ ≠ (W.map σ).toAffine.negY (σ x₁) (σ y₁) := by
        rw [map_negY]
        exact fun h => hσ (by rw [map_sub, h, sub_self])
      rw [slope_of_Y_ne rfl powersInProof, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat σ]
    · rintro ⟨-, h⟩
      exact hσ (by rw [map_sub, h, map_negY, sub_self])
  · have hNeInProof : τ (x₁ - x₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hx
    obtain ⟨u, hu⟩ := hu₁ hNeInProof
    have hσ : σ (x₁ - x₂) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    have hOneLeAlgebraMap : σ x₁ ≠ σ x₂ := fun h => hσ (by rw [map_sub, h, sub_self])
    refine ⟨(y₁ - y₂) * ↑u⁻¹, ?_, ?_, fun h => hOneLeAlgebraMap h.1⟩
    · rw [slope_of_X_ne hx, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]
    · rw [slope_of_X_ne hOneLeAlgebraMap, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]

private lemma pointIdentity_6 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ x₃ y₃ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    {h₃ : (W.map τ).toAffine.Nonsingular (τ x₃) (τ y₃)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (h₃' : (W.map σ).toAffine.Nonsingular (σ x₃) (σ y₃))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = Point.some _ _ h₃' := by
  classical
  have hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂)) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy] at hsum
    exact Point.some_ne_zero h₃ hsum.symm
  obtain ⟨ℓ, hHxy, hAddIdentity_80, hxy'⟩ := valueNeZero_24 τ σ W hτ h₁.1 h₂.1 hu₁ hu₂ hxy
  rw [Point.add_some hxy] at hsum
  rw [Point.add_some hxy']
  obtain ⟨hx₃, hOneStrictBound_7⟩ := Point.some.inj hsum
  rw [hHxy, map_addX] at hx₃
  rw [hHxy, map_addY] at hOneStrictBound_7
  have ex : x₃ = W.toAffine.addX x₁ x₂ ℓ := (hτ hx₃).symm
  have eyImpl : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ := (hτ hOneStrictBound_7).symm
  exact affineIdentity_3 (by rw [hAddIdentity_80, map_addX, ex]) (by rw [hAddIdentity_80, map_addY, eyImpl])

private lemma pointEqZero (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = 0 := by
  classical
  have hxy : τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂) := by
    by_contra hxy
    rw [Point.add_some hxy] at hsum
    exact Point.some_ne_zero _ hsum
  obtain ⟨hx, hy⟩ := hxy
  rw [map_negY] at hy
  obtain rfl : x₁ = x₂ := hτ hx
  obtain rfl : y₁ = W.toAffine.negY x₁ y₂ := hτ hy
  exact Point.add_of_Y_eq rfl (by rw [map_negY])

private lemma toAffineIsUnit (hτ : Function.Injective τ) (p : ℕ) (hp : p.Prime)
    (weierstrassCurve_30 : WeierstrassCurve K) (hW : W.map τ = weierstrassCurve_30) (ValFrameCondition_2 : WeierstrassCurve L) (withTopInProof_6 : W.map σ = ValFrameCondition_2)
    (T : weierstrassCurve_30.toAffine.Point) (hordImpl : addOrderOf T = p) (x y : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p → ∃ h, k • T = Point.some (W' := weierstrassCurve_30.toAffine) (τ (x k)) (τ (y k)) h)
    (hΔ : IsUnit W.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (x k - x 1) ≠ 0 → IsUnit (x k - x 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (y k - W.toAffine.negY (x k) (y k)) ≠ 0 →
      IsUnit (y k - W.toAffine.negY (x k) (y k))) :
    ∃ T' : ValFrameCondition_2.toAffine.Point, addOrderOf T' = p ∧
      ∀ k, 0 < k → k < p → (k • T').xRep 0 = σ (x k) := by
  subst hW withTopInProof_6
  have hMulDivAssoc : (W.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map σ).ne_zero
  have hns : ∀ k, 0 < k → k < p → (W.map σ).toAffine.Nonsingular (σ (x k)) (σ (y k)) := by
    intro k hk hkp
    obtain ⟨h, -⟩ := hxy k hk hkp
    exact (equation_iff_nonsingular_of_Δ_ne_zero hMulDivAssoc).mp (toAffineEquation τ σ W hτ h.1)
  have hp1 : 1 < p := hp.one_lt
  have hmul : ∀ k (hk : 0 < k) (hkp : k < p), k • Point.some _ _ (hns 1 one_pos hp1) =
      Point.some _ _ (hns k hk hkp) := by
    intro k hk hkp
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [succ_nsmul, ih hn (by omega)]
        obtain ⟨h₁, e₁⟩ := hxy n hn (by omega)
        obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
        obtain ⟨h₃, e₃⟩ := hxy (n + 1) hk hkp
        have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
          rw [← e₁, ← e₂, ← e₃, one_nsmul, succ_nsmul]
        exact pointIdentity_6 τ σ W hτ _ _ _ (hu₁ n hn (by omega)) (hu₂ n hn (by omega)) hsum
  refine ⟨Point.some _ _ (hns 1 one_pos hp1), ?_, fun k hk hkp => by rw [hmul k hk hkp]; rfl⟩
  have := Fact.mk hp
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero _)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  rw [succ_nsmul, hmul q hq (by omega)]
  obtain ⟨h₁, e₁⟩ := hxy q hq (by omega)
  obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
    rw [← e₁, ← e₂, one_nsmul, ← succ_nsmul, ← hordImpl, addOrderOf_nsmul_eq_zero]
  exact pointEqZero τ σ W hτ _ _ hsum

end Transfer

private noncomputable def weierstrassCurve_13 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : WeierstrassCurve R where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h
  a₆ := W.a₆ - W.b₂ * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h -
    7 * (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) * h

private lemma weierstrassCurveIdentity_10 {R F : Type} [CommRing R] [Field F] (σ : R →+* F)
    (W : WeierstrassCurve R) (WF : WeierstrassCurve F) (hW : W.map σ = WF) (x : ℕ → R) (h : R)
    (hh : h * 2 = 1) (p : ℕ) (T : WF.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = σ (x k)) :
    weierstrassCurve_4 WF p T = (weierstrassCurve_13 W x h p).map σ := by
  subst hW
  have hEqInvOfMulEqOneLeftIdentity : σ h = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat σ] using congrArg σ hh)
  have ht : icoXRep_2 (W.map σ) p T =
      σ (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) := by
    rw [icoXRep_2, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_ofNat σ]
  have hw : icoXRep_3 (W.map σ) p T = σ (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) := by
    rw [icoXRep_3, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_b₆, map_ofNat σ]
  ext <;> simp only [weierstrassCurve_4, weierstrassCurve_13, ht, hw, hEqInvOfMulEqOneLeftIdentity, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_b₂, map_sub, map_mul, map_ofNat σ] <;> ring

private lemma unfoldWeierstrassCurveEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ) :
    (weierstrassCurve_2 j₀ (0 : R)).map f = weierstrassCurve_2 j₀ (0 : S) := by
  unfold weierstrassCurve_2
  split_ifs <;> ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg,
    map_mul, map_ofNat]

private lemma valueNeZero_262 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrassCurve_2 j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrassCurve_2
  split_ifs <;> simp only [Δ, b₂, b₄, b₆, b₈] <;> norm_num

private lemma hwEqZero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (T : (weierstrassCurve_2 j₀ (0 : K)).toAffine.Point) (hordImpl : addOrderOf T = p)
    (θ e : K) (he : e ≠ 0) :
    ∃ (A : Subalgebra ℚ K) (ρ : A →+* ℂ) (T' : (weierstrassCurve_2 j₀ (0 : ℂ)).toAffine.Point)
      (xA : ℕ → A) (mapNegY eA : A), addOrderOf T' = p ∧ (mapNegY : K) = θ ∧ (eA : K) = e ∧ ρ eA ≠ 0 ∧
      ∀ k, 0 < k → k < p → ((xA k : A) : K) = (k • T).xRep 0 ∧ (k • T').xRep 0 = ρ (xA k) := by
  have hΔ : (weierstrassCurve_2 j₀ (0 : K)).Δ ≠ 0 := valueNeZero_262 j₀
  set X : ℕ → K := fun k => (k • T).xRep 0 with hX
  set Y : ℕ → K := fun k => toAffinePoint_20 (k • T) with hY
  set S₀ : Set K := {θ, e, e⁻¹, (weierstrassCurve_2 j₀ (0 : K)).Δ⁻¹} with hCardIdentity_4
  set S : Set K := S₀ ∪ X '' Set.Iio p ∪ Y '' Set.Iio p ∪ (fun k => (X k - X 1)⁻¹) '' Set.Iio p ∪
    (fun k => (Y k - (weierstrassCurve_2 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹) '' Set.Iio p with hS
  have hSfinImpl : S.Finite :=
    ((((Set.toFinite S₀).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)
  set A := Algebra.adjoin ℚ S with hA
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite hSfinImpl
  have m₀ : ∀ c ∈ S₀, c ∈ A := fun c hc => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc))))
  have gMemIdeal : ∀ k < p, X k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))))
  have divisorsImageInr : ∀ k < p, Y k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩)))
  have hSubEqSubsetAdjoin : ∀ k < p, (X k - X 1)⁻¹ ∈ A := fun k hk => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))
  have hToAffineIdentity : ∀ k < p, (Y k - (weierstrassCurve_2 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ ∈ A := fun k hk =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨k, hk, rfl⟩)
  let τ : A →+* K := A.val.toRingHom
  have hτ : Function.Injective τ := Subtype.val_injective
  let elimInProof_16 : WeierstrassCurve A := weierstrassCurve_2 j₀ (0 : A)
  have hAMembership : elimInProof_16.map τ = weierstrassCurve_2 j₀ (0 : K) := unfoldWeierstrassCurveEq τ j₀
  have hIndepIdentity_19 : elimInProof_16.toAffine.map τ = (weierstrassCurve_2 j₀ (0 : K)).toAffine := hAMembership
  let xA : ℕ → A := fun k => if h : k < p then ⟨X k, gMemIdeal k h⟩ else 0
  let submoduleSubfield_4 : ℕ → A := fun k => if h : k < p then ⟨Y k, divisorsImageInr k h⟩ else 0
  have hxA : ∀ k < p, τ (xA k) = X k := fun k hk => by simp [xA, hk, τ]
  have hyA : ∀ k < p, τ (submoduleSubfield_4 k) = Y k := fun k hk => by simp [submoduleSubfield_4, hk, τ]
  have hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := (weierstrassCurve_2 j₀ (0 : K)).toAffine) (τ (xA k)) (τ (submoduleSubfield_4 k)) h := by
    intro k hk hkp
    have hNeInProof : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [hordImpl]; exact hkp)
    obtain ⟨h, e⟩ := pEqAffine _ hNeInProof
    rw [hxA k hkp, hyA k hkp]
    exact ⟨h, e⟩
  have hp1 : 1 < p := hp.one_lt
  have hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1) := by
    intro k _ hkp hNeInProof
    rw [map_sub, hxA k hkp, hxA 1 hp1] at hNeInProof
    refine IsUnit.of_mul_eq_one ⟨_, hSubEqSubsetAdjoin k hkp⟩ (Subtype.ext ?_)
    change τ (xA k - xA 1) * (X k - X 1)⁻¹ = 1
    rw [map_sub, hxA k hkp, hxA 1 hp1]
    exact mul_inv_cancel₀ hNeInProof
  have hu₂ : ∀ k, 0 < k → k < p → τ (submoduleSubfield_4 k - elimInProof_16.toAffine.negY (xA k) (submoduleSubfield_4 k)) ≠ 0 →
      IsUnit (submoduleSubfield_4 k - elimInProof_16.toAffine.negY (xA k) (submoduleSubfield_4 k)) := by
    intro k _ hkp hNeInProof
    rw [map_sub, ← map_negY, hIndepIdentity_19, hxA k hkp, hyA k hkp] at hNeInProof
    refine IsUnit.of_mul_eq_one ⟨_, hToAffineIdentity k hkp⟩ (Subtype.ext ?_)
    change τ (submoduleSubfield_4 k - elimInProof_16.toAffine.negY (xA k) (submoduleSubfield_4 k)) *
      (Y k - (weierstrassCurve_2 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ = 1
    rw [map_sub, ← map_negY, hIndepIdentity_19, hxA k hkp, hyA k hkp]
    exact mul_inv_cancel₀ hNeInProof
  have isUnitElim : IsUnit elimInProof_16.Δ := by
    refine IsUnit.of_mul_eq_one ⟨(weierstrassCurve_2 j₀ (0 : K)).Δ⁻¹, m₀ _ (by simp [hCardIdentity_4])⟩ (Subtype.ext ?_)
    change τ elimInProof_16.Δ * (weierstrassCurve_2 j₀ (0 : K)).Δ⁻¹ = 1
    rw [← map_Δ, hAMembership]
    exact mul_inv_cancel₀ hΔ
  let eA : A := ⟨e, m₀ _ (by simp [hCardIdentity_4])⟩
  have germInProof_15 : IsUnit eA := by
    refine IsUnit.of_mul_eq_one ⟨e⁻¹, m₀ _ (by simp [hCardIdentity_4])⟩ (Subtype.ext ?_)
    change e * e⁻¹ = 1
    exact mul_inv_cancel₀ he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℚ (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) (Ideal.Quotient.mkₐ_surjective ℚ M)
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  have : NumberField (A ⧸ M) := NumberField.of_module_finite ℚ (A ⧸ M)
  let ρ : A →+* ℂ := (Classical.arbitrary ((A ⧸ M) →+* ℂ)).comp (Ideal.Quotient.mk M)
  obtain ⟨T', hT', hHaIdentity_2⟩ := toAffineIsUnit τ ρ elimInProof_16 hτ p hp _ hAMembership
    (weierstrassCurve_2 j₀ (0 : ℂ)) (unfoldWeierstrassCurveEq ρ j₀) T hordImpl xA submoduleSubfield_4 hxy isUnitElim hu₁ hu₂
  exact ⟨A, ρ, T', xA, ⟨θ, m₀ _ (by simp [hCardIdentity_4])⟩, eA, hT', rfl, rfl, (germInProof_15.map ρ).ne_zero,
    fun k hk hkp => ⟨hxA k hkp, hHaIdentity_2 k hk hkp⟩⟩

private lemma lDivisibility_3 {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem lDivisibilityPosOf
    (hC : ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T₀ : (weierstrassCurve_2 j₀ (0 : ℂ)).toAffine.Point),
      p.Prime → 5 ≤ p → CorollariesCondition_11 p j₀ a b l θ → addOrderOf T₀ = p →
      (l • T₀).xRep 0 = corollariesInProof_9 j₀ θ (T₀.xRep 0) →
      ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
          (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)) :
    CharZeroToAffineCondition_2 := by
  intro K _ _ p j₀ a b l θ T₀ hp hPBound lmulCharpoly_4 hordImpl matrixZMod_46
  have hl : ¬ p ∣ l := by
    rcases lmulCharpoly_4 with ⟨⟨-, -, -, hdvd⟩ | ⟨-, -, -, hdvd⟩, -⟩
    · exact lDivisibility_3 hp l (by rw [← sq]; exact hdvd)
    · exact lDivisibility_3 hp (l + 1) (by convert hdvd using 1; ring)
  set r := l % p with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hl (Nat.dvd_of_mod_eq_zero h)
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hlr : ∀ {G : Type} [AddCommGroup G] (P : G), addOrderOf P = p → l • P = r • P := by
    intro G _ P hP
    rw [hr, ← hP, mod_addOrderOf_nsmul]
  have key : ∀ (E : ∀ (F : Type) [CommRing F], F → F → F → F),
      (∀ (F G : Type) [CommRing F] [CommRing G] (f : F →+* G) (u v w : F),
        f (E F u v w) = E G (f u) (f v) (f w)) →
      (∀ (realInProof_69 : ℂ) (T' : (weierstrassCurve_2 j₀ (0 : ℂ)).toAffine.Point), CorollariesCondition_11 p j₀ a b l realInProof_69 →
        addOrderOf T' = p → (l • T').xRep 0 = corollariesInProof_9 j₀ realInProof_69 (T'.xRep 0) →
        E ℂ realInProof_69 (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : ℂ)) p T').c₄
          (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : ℂ)) p T').c₆ = 0) →
      E K θ (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₄
        (weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀).c₆ = 0 := by
    intro E hE hz
    by_contra hNeInProof
    obtain ⟨A, ρ, T', xA, mapNegY, eA, hT', hLamMembership_3, germInProof_15, hErrEqMulLeMulOfNonnegRight, hx⟩ :=
      hwEqZero j₀ p hp T₀ hordImpl θ _ hNeInProof
    let τ : A →+* K := A.val.toRingHom
    have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    set V := weierstrassCurve_13 (weierstrassCurve_2 j₀ (0 : A)) xA (algebraMap ℚ A 2⁻¹) p with hV
    have hVK : weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : K)) p T₀ = V.map τ :=
      weierstrassCurveIdentity_10 τ _ _ (unfoldWeierstrassCurveEq τ j₀) xA _ hh p T₀ fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).1.symm
    have hVC : weierstrassCurve_4 (weierstrassCurve_2 j₀ (0 : ℂ)) p T' = V.map ρ :=
      weierstrassCurveIdentity_10 ρ _ _ (unfoldWeierstrassCurveEq ρ j₀) xA _ hh p T' fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).2
    have heq : eA = E A mapNegY V.c₄ V.c₆ := by
      apply Subtype.val_injective
      change (eA : K) = τ (E A mapNegY V.c₄ V.c₆)
      rw [germInProof_15, hE A K τ, ← map_c₄, ← map_c₆, ← hVK, show τ mapNegY = θ from hLamMembership_3]
    apply hErrEqMulLeMulOfNonnegRight
    rw [heq, hE A ℂ ρ, ← map_c₄, ← map_c₆, ← hVC]
    have hx1 := hx 1 one_pos hp.one_lt
    have hxr := hx r hr0 hrp
    have hXRepIdentity : ((xA r : A) : K) = corollariesInProof_9 j₀ θ ((xA 1 : A) : K) := by
      rw [hxr.1, hx1.1, one_nsmul, ← matrixZMod_46, hlr T₀ hordImpl]
    apply hz
    · rcases lmulCharpoly_4 with ⟨⟨hj, hθ, h1, h2⟩ | ⟨hj, hθ, h1, h2⟩, h3⟩
      · have hPowEqSubtype : mapNegY ^ 2 + 1 = 0 := Subtype.val_injective (by
          change (mapNegY : K) ^ 2 + 1 = 0
          rw [hLamMembership_3, hθ])
        refine ⟨Or.inl ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ hPowEqSubtype
      · have hPowEqSubtype : mapNegY ^ 2 + mapNegY + 1 = 0 := Subtype.val_injective (by
          change (mapNegY : K) ^ 2 + (mapNegY : K) + 1 = 0
          rw [hLamMembership_3, hθ])
        refine ⟨Or.inr ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ hPowEqSubtype
    · exact hT'
    · have h1Impl : T'.xRep 0 = ρ (xA 1) := by simpa using hx1.2
      simp only [hlr T' hT', hxr.2, h1Impl]
      unfold corollariesInProof_9 at hXRepIdentity ⊢
      split_ifs at hXRepIdentity ⊢ with hj
      · have : xA r = -xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = -((xA 1 :    A) : K)
          exact hXRepIdentity)
        rw [this, map_neg]
      · have : xA r = mapNegY * xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = (mapNegY : K) * ((xA 1 : A) : K)
          rw [hLamMembership_3]
          exact hXRepIdentity)
        rw [this, map_mul]
  rcases lmulCharpoly_4 with ⟨⟨rfl, hθ, -, -⟩ | ⟨rfl, hθ, -, -⟩, -⟩
  · have e6 := key (fun F _ _ _ w => w) (fun _ _ _ _ _ _ _ _ => rfl) fun realInProof_69 T' mapNegY_2 hT' hXRepIdentity => by
      obtain ⟨θ', h⟩ := hC p 1728 a b l realInProof_69 T' hp hPBound mapNegY_2 hT' hXRepIdentity
      rcases h with ⟨-, -, -, h6Impl⟩ | ⟨h0, -⟩
      · exact h6Impl
      · norm_num at h0
    have e4 := key (fun F _ u v _ => (v - ((a : F) + (b : F) * u) ^ 4 * 1296) *
        (v - ((a : F) - (b : F) * u) ^ 4 * 1296))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat]) fun realInProof_69 T' mapNegY_2 hT' hXRepIdentity => by
        obtain ⟨θ', h⟩ := hC p 1728 a b l realInProof_69 T' hp hPBound mapNegY_2 hT' hXRepIdentity
        have hPolynomialEqZero_3 : realInProof_69 ^ 2 + 1 = 0 := by
          rcases mapNegY_2 with ⟨⟨-, h, -⟩ | ⟨h0, -⟩, -⟩
          · exact h
          · norm_num at h0
        rcases h with ⟨-, hIcoMembership, h4, -⟩ | ⟨h0, -⟩
        · have hm : (θ' - realInProof_69) * (θ' + realInProof_69) = 0 := by linear_combination hIcoMembership - hPolynomialEqZero_3
          rcases mul_eq_zero.mp hm with h | h
          · rw [h4, show θ' = realInProof_69 by linear_combination    h]
            ring
          · rw [h4, show θ' = -realInProof_69 by linear_combination   h]
            ring
        · norm_num at h0
    rcases mul_eq_zero.mp e4 with h | h
    · exact ⟨θ, Or.inl ⟨rfl, hθ, by linear_combination h, e6⟩⟩
    · exact ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, by linear_combination h, e6⟩⟩
  · have e4 := key (fun F _ _ v _ => v) (fun _ _ _ _ _ _ _ _ => rfl) fun realInProof_69 T' mapNegY_2 hT' hXRepIdentity => by
      obtain ⟨θ', h⟩ := hC p 0 a b l realInProof_69 T' hp hPBound mapNegY_2 hT' hXRepIdentity
      rcases h with ⟨h0, -⟩ | ⟨-, -, h4, -⟩
      · norm_num at h0
      · exact h4
    have e6 := key (fun F _ u _ w => (w - ((a : F) + (b : F) * u) ^ 6 * 46656) *
        (w - ((a : F) + (b : F) * (-1 - u)) ^ 6 * 46656))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat, map_neg, map_one]) fun realInProof_69 T' mapNegY_2 hT' hXRepIdentity => by
        obtain ⟨θ', h⟩ := hC p 0 a b l realInProof_69 T' hp hPBound mapNegY_2 hT' hXRepIdentity
        have hPolynomialEqZero_3 : realInProof_69 ^ 2 + realInProof_69 + 1 = 0 := by
          rcases mapNegY_2 with ⟨⟨h0, -⟩ | ⟨-, h, -⟩, -⟩
          · norm_num at h0
          · exact h
        rcases h with ⟨h0, -⟩ | ⟨-, hIcoMembership, -, h6Impl⟩
        · norm_num at h0
        · have hm : (θ' - realInProof_69) * (θ' + realInProof_69 + 1) = 0 := by linear_combination hIcoMembership - hPolynomialEqZero_3
          rcases mul_eq_zero.mp hm with h | h
          · rw [h6Impl, show θ' = realInProof_69 by linear_combination h]
            ring
          · rw [h6Impl, show θ' = -1 - realInProof_69 by linear_combination h]
            ring
    rcases mul_eq_zero.mp e6 with h | h
    · exact ⟨θ, Or.inr ⟨rfl, hθ, e4, by linear_combination h⟩⟩
    · exact ⟨-1 - θ, Or.inr ⟨rfl, by linear_combination hθ, e4, by linear_combination h⟩⟩

end Corollaries
