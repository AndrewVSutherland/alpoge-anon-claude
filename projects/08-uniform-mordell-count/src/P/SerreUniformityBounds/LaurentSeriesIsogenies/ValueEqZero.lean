module
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.RatFunc

@[expose] public section

namespace Corollaries

open Polynomial

variable {L : Type} [Field L]

private def AlgebraMapRatFuncCondition (Ψ : L[X]) (r : RatFunc L) : Prop :=
  ∃ n : ℕ, ∃ q : L[X], r * algebraMap L[X] (RatFunc L) (Ψ ^ n) = algebraMap L[X] (RatFunc L) q

private lemma algebraMapRatFunc_4 (Ψ q : L[X]) : AlgebraMapRatFuncCondition Ψ (algebraMap L[X] (RatFunc L) q) :=
  ⟨0, q, by simp⟩

private lemma AlgebraMapRatFuncCondition.add {Ψ : L[X]} {r s : RatFunc L} (hr : AlgebraMapRatFuncCondition Ψ r) (hs : AlgebraMapRatFuncCondition Ψ s) :
    AlgebraMapRatFuncCondition Ψ (r + s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * Ψ ^ b + q₂ * Ψ ^ a, ?_⟩
  simp only [pow_add, map_mul, map_add, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma AlgebraMapRatFuncCondition.mul {Ψ : L[X]} {r s : RatFunc L} (hr : AlgebraMapRatFuncCondition Ψ r) (hs : AlgebraMapRatFuncCondition Ψ s) :
    AlgebraMapRatFuncCondition Ψ (r * s) := by
  obtain ⟨a, q₁, h₁⟩ := hr
  obtain ⟨b, q₂, h₂⟩ := hs
  refine ⟨a + b, q₁ * q₂, ?_⟩
  simp only [pow_add, map_mul, map_pow] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  ring

private lemma AlgebraMapRatFuncCondition.existsCharZeroIsAlgClosed {Ψ : L[X]} {r : RatFunc L} (hr : AlgebraMapRatFuncCondition Ψ r) : AlgebraMapRatFuncCondition Ψ (-r) := by
  obtain ⟨a, q, h⟩ := hr
  exact ⟨a, -q, by rw [map_neg, ← h]; ring⟩

private lemma AlgebraMapRatFuncCondition.intermediateFieldGt {Ψ : L[X]} {r s : RatFunc L} (hr : AlgebraMapRatFuncCondition Ψ r) (hs : AlgebraMapRatFuncCondition Ψ s) :
    AlgebraMapRatFuncCondition Ψ (r - s) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.existsCharZeroIsAlgClosed

private lemma AlgebraMapRatFuncCondition.pow {Ψ : L[X]} {r : RatFunc L} (hr : AlgebraMapRatFuncCondition Ψ r) (m : ℕ) :
    AlgebraMapRatFuncCondition Ψ (r ^ m) := by
  induction m with
  | zero => simpa using algebraMapRatFunc_4 Ψ 1
  | succ m ih => rw [pow_succ]; exact ih.mul hr

private lemma ratFunc_75 (Ψ : L[X]) (c : L) : AlgebraMapRatFuncCondition Ψ (RatFunc.C c) := by
  rw [← RatFunc.algebraMap_C]
  exact algebraMapRatFunc_4 Ψ _

private lemma ratFunc_70 (Ψ : L[X]) : AlgebraMapRatFuncCondition Ψ (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X]
  exact algebraMapRatFunc_4 Ψ _

private lemma ratFunc_76 {Ψ R : L[X]} {e : L} (h : Ψ = (X - C e) * R) :
    AlgebraMapRatFuncCondition Ψ (RatFunc.X - RatFunc.C e)⁻¹ := by
  refine ⟨1, R, ?_⟩
  have hNeInProof : (RatFunc.X - RatFunc.C e : RatFunc L) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr (X_sub_C_ne_zero e)
  rw [pow_one, h, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← mul_assoc,
    inv_mul_cancel₀ hNeInProof, one_mul]

private lemma sumMembership_84 {Ψ : L[X]} (s : Finset ℕ) (f : ℕ → RatFunc L)
    (h : ∀ k ∈ s, AlgebraMapRatFuncCondition Ψ (f k)) : AlgebraMapRatFuncCondition Ψ (∑ k ∈ s, f k) :=
  Finset.sum_induction f (AlgebraMapRatFuncCondition Ψ) (fun _ _ ha hb => ha.add hb)
    (by simpa using algebraMapRatFunc_4 Ψ 0) h

private lemma AlgebraMapRatFuncCondition.of_eqImpl {Ψ : L[X]} {r s : RatFunc L} (hr : AlgebraMapRatFuncCondition Ψ r) (h : r = s) :
    AlgebraMapRatFuncCondition Ψ s :=
  h ▸ hr

private lemma ofNatOfNat_2 (Ψ : L[X]) (m : ℕ) [m.AtLeastTwo] :
    AlgebraMapRatFuncCondition Ψ (OfNat.ofNat m : RatFunc L) :=
  (algebraMapRatFunc_4 Ψ (OfNat.ofNat m : L[X])).of_eqImpl (map_ofNat _ m)

private lemma prodMemIco (A B : L) (p : ℕ) (x : ℕ → L) :
    AlgebraMapRatFuncCondition (∏ k ∈ Finset.Ico 1 p, (X - C (x k))) (ratFunc_41 A B p x) := by
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  have hinv : ∀ k ∈ Finset.Ico 1 p, AlgebraMapRatFuncCondition Ψ (RatFunc.X - RatFunc.C (x k))⁻¹ := by
    intro k hk
    exact ratFunc_76 (R := ∏ i ∈ (Finset.Ico 1 p).erase k, (X - C (x i)))
      (Finset.mul_prod_erase _ (fun i => X - C (x i)) hk).symm
  have hdivImpl : ∀ k ∈ Finset.Ico 1 p, ∀ (c : RatFunc L) (m : ℕ), AlgebraMapRatFuncCondition Ψ c →
      AlgebraMapRatFuncCondition Ψ (c / (RatFunc.X - RatFunc.C (x k)) ^ m) := by
    intro k hk c m hc
    rw [div_eq_mul_inv, ← inv_pow]
    exact hc.mul ((hinv k hk).pow m)
  have hI : AlgebraMapRatFuncCondition Ψ (ratFunc_29 A B p x) := by
    unfold ratFunc_29
    refine (ratFunc_70 Ψ).add (sumMembership_84 _ _ fun k hk => ?_)
    exact ((hdivImpl k hk _ 1 (ratFunc_75 Ψ _)).of_eqImpl (by rw [pow_one])).add
      (hdivImpl k hk _ 2 ((ofNatOfNat_2 Ψ 2).mul (ratFunc_75 Ψ _)))
  have hI' : AlgebraMapRatFuncCondition Ψ (ratFunc_22 (ratFunc_29 A B p x)) := by
    rw [ratFuncEqIco]
    refine (algebraMapRatFunc_4 Ψ 1 |>.of_eqImpl (by simp)).add (sumMembership_84 _ _ fun k hk => ?_)
    exact (hdivImpl k hk _ 2 (ratFunc_75 Ψ _).existsCharZeroIsAlgClosed).intermediateFieldGt
      (hdivImpl k hk _ 3 ((ofNatOfNat_2 Ψ 4).mul (ratFunc_75 Ψ _)))
  have hf : AlgebraMapRatFuncCondition Ψ (ratFunc_24 A B) := by
    unfold ratFunc_24
    exact (((ratFunc_70 Ψ).pow 3).add ((ratFunc_75 Ψ A).mul (ratFunc_70 Ψ))).add (ratFunc_75 Ψ B)
  unfold ratFunc_41
  exact (hf.mul (hI'.pow 2)).intermediateFieldGt ((((hI.pow 3).add ((ratFunc_75 Ψ _).mul hI))).add
    (ratFunc_75 Ψ _))

theorem valueEqZero_763 (A B : L) (p : ℕ) (x : ℕ → L)
    (valuationWithZero_4 : ∀ k ∈ Finset.Ico 1 p, (ratFunc_41 A B p x).denom.eval (x k) ≠ 0)
    (hdegImpl : (ratFunc_41 A B p x).num.degree < (ratFunc_41 A B p x).denom.degree) :
    ratFunc_41 A B p x = 0 := by
  set D := ratFunc_41 A B p x with hD
  set Ψ := ∏ k ∈ Finset.Ico 1 p, (X - C (x k)) with hΨ
  obtain ⟨n, q, hq⟩ := prodMemIco A B p x
  have hXIdentity_4 : Ψ ^ n ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => X_sub_C_ne_zero (x k))
  have hMinpolyNePolynomial : algebraMap L[X] (RatFunc L) (Ψ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hXIdentity_4
  have hdvd : D.denom ∣ Ψ ^ n :=
    (RatFunc.denom_dvd hXIdentity_4).mpr ⟨q, (eq_div_iff hMinpolyNePolynomial).mpr hq⟩
  have hcop : IsCoprime D.denom (Ψ ^ n) := by
    refine IsCoprime.pow_right (IsCoprime.prod_right fun k hk => ?_)
    refine ((Polynomial.irreducible_X_sub_C (x k)).coprime_iff_not_dvd.mpr ?_).symm
    rw [Polynomial.dvd_iff_isRoot]
    exact valuationWithZero_4 k hk
  have hunit : IsUnit D.denom := hcop.isUnit_of_dvd' dvd_rfl hdvd
  have h1 : D.denom = 1 := (RatFunc.monic_denom D).isUnit_iff.mp hunit
  rw [h1, Polynomial.degree_one] at hdegImpl
  have hnum : D.num = 0 := by
    by_contra hNeInProof
    exact absurd (Polynomial.zero_le_degree_iff.mpr hNeInProof) (not_le.mpr hdegImpl)
  exact RatFunc.num_eq_zero_iff.mp hnum

end Corollaries
