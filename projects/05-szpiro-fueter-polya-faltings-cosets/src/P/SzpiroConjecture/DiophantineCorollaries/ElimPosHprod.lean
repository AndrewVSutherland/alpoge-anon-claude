module
public import P.SzpiroConjecture.DiophantineCorollaries.XDen

namespace Corollaries

open AbcStatement

private theorem denEqZero_2 {A B : ℤ} : xDen (0 : ShortWeierstrassPoint A B) = 0 := rfl

private theorem pDvdDen (argumentInProof_10 : PrimeDenCondition_5) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    {P : ShortWeierstrassPoint A B} {p r : ℕ} (hp : p.Prime) (hr : p ∣ xDen (r • P)) (j : ℕ) :
    p ∣ xDen ((j * r) • P) := by
  induction j with
  | zero => simp [denEqZero_2]
  | succ j ih =>
    rw [Nat.succ_mul, add_smul]
    exact (argumentInProof_10 A B hD p hp _ _ ih hr).2

private theorem pDvdDen_2 (argumentInProof_10 : PrimeDenCondition_5) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    {P : ShortWeierstrassPoint A B} {p a b : ℕ} (hp : p.Prime) (hab : b ≤ a) (ha : p ∣ xDen (a • P))
    (hb : p ∣ xDen (b • P)) : p ∣ xDen ((a - b) • P) := by
  have hneg := (argumentInProof_10 A B hD p hp _ _ hb hb).1
  have h := (argumentInProof_10 A B hD p hp _ _ ha hneg).2
  have he : a • P + -(b • P) = (a - b) • P := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, add_smul]
    exact add_neg_cancel_right _ _
  rwa [he] at h

private theorem rDvdK (argumentInProof_10 : PrimeDenCondition_5) {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    {P : ShortWeierstrassPoint A B} {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : p ∣ xDen (r • P))
    (hminImpl : ∀ k, 0 < k → k < r → ¬ p ∣ xDen (k • P)) :
    ∀ k, 0 < k → p ∣ xDen (k • P) → r ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hpk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact absurd hpk (hminImpl k hk hlt)
    · exact heq ▸ dvd_refl r
    · have hsub := pDvdDen_2 argumentInProof_10 hD hp hgt.le hpk hr
      have hr' := ih (k - r) (by omega) (by omega) hsub
      have := Nat.dvd_add hr' (dvd_refl r)
      rwa [Nat.sub_add_cancel hgt.le] at this

private theorem powDvdDen (hSqImpl : DenCondition) {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : ShortWeierstrassPoint A B) (hpQ : p ∣ xDen Q) : p ^ 2 ∣ xDen Q := by
  cases Q with
  | zero => exact dvd_zero _
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at h1
      simpa [shortWeierstrass] using h1
    obtain ⟨b, hb, -⟩ := hSqImpl A B x y heq
    change p ∣ x.den at hpQ
    change p ^ 2 ∣ x.den
    rw [hb] at hpQ ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpQ) 2

private theorem prodMemPow_2 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ)
    (h : ∀ p ∈ s, p ^ 2 ∣ X) : ∏ p ∈ s, p ^ 2 ∣ X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hspImpl : ∀ p ∈ s, p.Prime := fun p hp' => hs p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow 2 2 ?_
      rw [Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (hspImpl q hq)]
      rintro rfl
      exact ha hq
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih hspImpl fun p hp' => h p (Finset.mem_insert_of_mem hp'))

public theorem elimPosHprod : DenConditionCondition_2 := by
  intro argumentInProof_10 hSqImpl A B hD P _ n hn elimPos
  have hprodImpl : naturalRadical (xDen (n • P)) ^ 2 =
      ∏ p ∈ (xDen (n • P)).primeFactors, p ^ 2 := by
    unfold naturalRadical
    exact (Finset.prod_pow _ _ _).symm
  rw [hprodImpl]
  refine prodMemPow_2 _ (fun p hp => (Nat.mem_primeFactors.mp hp).1) _ ?_
  intro p hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hex : ∃ m, 0 < m ∧ p ∣ xDen (m • P) := by
    obtain ⟨m, hm0, -, hm⟩ := elimPos p hpp hpn
    exact ⟨m, hm0, hm⟩
  classical
  let r := Nat.find hex
  have hr : 0 < r ∧ p ∣ xDen (r • P) := Nat.find_spec hex
  have hminImpl : ∀ k, 0 < k → k < r → ¬ p ∣ xDen (k • P) :=
    fun k hk hMulNonneg hpk => Nat.find_min hex hMulNonneg ⟨hk, hpk⟩
  have hdivImpl := rDvdK argumentInProof_10 hD hpp hr.1 hr.2 hminImpl
  have hrn : r ∣ n := hdivImpl n (by omega) hpn
  have hrltImpl : r < n := by
    obtain ⟨m, hm0, hmn, hm⟩ := elimPos p hpp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd hm0 (hdivImpl m hm0 hm)) hmn
  obtain ⟨t, ht⟩ := hrn
  have ht2Impl : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp_all
    · exact h
  set l := t.minFac with hl
  have hlpImpl : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hlpImpl, ht ▸ dvd_mul_of_dvd_right hlt r, by omega⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hln)
  apply powDvdDen hSqImpl hpp
  obtain ⟨u, hu⟩ := hlt
  have hnl : n / l = u * r := by
    rw [ht, hu, mul_comm l u, ← mul_assoc, Nat.mul_div_cancel _ hlpImpl.pos, mul_comm]
  rw [hnl]
  exact pDvdDen argumentInProof_10 hD hpp hr.2 u

end Corollaries
