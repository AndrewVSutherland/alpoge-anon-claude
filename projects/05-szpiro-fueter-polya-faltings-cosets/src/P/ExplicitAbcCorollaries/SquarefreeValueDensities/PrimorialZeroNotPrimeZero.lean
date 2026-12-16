module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldCardProduct

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace CardTotientRangeCondition

theorem coprimeIff (x n : ℕ) : (x % n).Coprime n ↔ x.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem rangeIdentity_254 {a b : ℕ} (h : a.Coprime b) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ x, P x ↔ P (x % a)) (hR : ∀ x, R x ↔ R (x % b)) :
    {x ∈ Finset.range (a * b) | P x ∧ R x}.card =
      {x ∈ Finset.range a | P x}.card * {x ∈ Finset.range b | R x}.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨hValuationEqLtOfLeOfNe, hPx, castAddInProof_7⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hValuationEqLtOfLeOfNe)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hValuationEqLtOfLeOfNe)
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (hP x).mp hPx⟩, ⟨Nat.mod_lt _ hb, (hR x).mp castAddInProof_7⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hOneNeZeroIdentity_2, h1⟩, ⟨hSmallIdentity_2, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at hOneNeZeroIdentity_2
    have hb : b ≠ 0 := by rintro rfl; simp at hSmallIdentity_2
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, (hP _).mpr ?_, (hR _).mpr ?_⟩
    · rw [hc.1, Nat.mod_eq_of_lt hOneNeZeroIdentity_2]
      exact h1
    · rw [hc.2, Nat.mod_eq_of_lt hSmallIdentity_2]
      exact h2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have hmodImpl : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact hmodImpl.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

theorem evalIff_75 (f : ℤ[X]) {n m : ℕ} (hnm : n ^ 2 ∣ m) (x : ℕ) :
    (n : ℤ) ^ 2 ∣ f.eval (x : ℤ) ↔ (n : ℤ) ^ 2 ∣ f.eval ((x % m : ℕ) : ℤ) := by
  have key := CoprimeCondition_2.evalIff_44 f (n ^ 2)
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, key x, key (x % m), Nat.mod_mod_of_dvd x hnm]

theorem primorialIdentity {z : ℕ} (hp : (z + 1).Prime) : primorial (z + 1) = primorial z * (z + 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp,
    Finset.prod_insert (by simp), mul_comm]

theorem primorialIdentity_2 {z : ℕ} (hp : ¬ (z + 1).Prime) : primorial (z + 1) = primorial z := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp]

theorem addEqPow_20 {z : ℕ} (hp : (z + 1).Prime) : primorialInProof (z + 1) = primorialInProof z * (z + 1) ^ 2 := by
  unfold primorialInProof
  rw [primorialIdentity hp, mul_pow]

theorem coprimeInProof_10 {z : ℕ} (hp : (z + 1).Prime) : (primorialInProof z).Coprime ((z + 1) ^ 2) := by
  unfold primorialInProof
  refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
  rw [hp.dvd_primorial_iff]
  omega

theorem cardIdentity_180 (f : ℤ[X]) {z : ℕ} (hp : (z + 1).Prime) :
    (linearMapGt f (z + 1)).card = (linearMapGt f z).card * rangeCoprime f (z + 1) := by
  have hcop := coprimeInProof_10 hp
  set l := z + 1 with hl
  unfold linearMapGt rangeCoprime
  rw [addEqPow_20 hp, ← rangeIdentity_254 hcop
    (fun x => x.Coprime (primorialInProof z) ∧
      ∀ l' ∈ Finset.range (z + 1), l'.Prime → ¬ (l' : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))
    (fun x => x.Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))]
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff two_pos, hl, Finset.range_add_one (n := z + 1),
      Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hQx, hLogLeLx⟩, hlast, hrestImpl⟩
      exact ⟨⟨hQx, hrestImpl⟩, hLogLeLx, hlast hp⟩
    · rintro ⟨⟨hQx, hrestImpl⟩, hLogLeLx, hlast⟩
      exact ⟨⟨hQx, hLogLeLx⟩, fun _ => hlast, hrestImpl⟩
  · intro x
    refine and_congr (coprimeIff x _).symm (forall₂_congr fun l' hl' => imp_congr_right fun hGt_55 => ?_)
    refine not_congr (evalIff_75 f ?_ x)
    unfold primorialInProof
    refine pow_dvd_pow_of_dvd ((hGt_55.dvd_primorial_iff).mpr ?_) 2
    simpa [Nat.lt_succ_iff] using hl'
  · intro x
    refine and_congr ?_ (not_congr (evalIff_75 f dvd_rfl x))
    rw [← Nat.coprime_pow_right_iff two_pos x l, ← Nat.coprime_pow_right_iff two_pos (x % l ^ 2) l,
      coprimeIff]

theorem addIdentity_538 (f : ℤ[X]) {z : ℕ} (hp : ¬ (z + 1).Prime) :
    linearMapGt f (z + 1) = linearMapGt f z := by
  unfold linearMapGt
  rw [primorialInProof, primorialIdentity_2 hp, ← primorialInProof]
  refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
  rw [Finset.range_add_one (n := z + 1), Finset.forall_mem_insert]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' hp, h⟩⟩

end CardTotientRangeCondition

open CardTotientRangeCondition in
theorem primorialZeroNotPrimeZero : CardTotientRangeCondition := by
  intro f z
  induction z with
  | zero =>
    have hadm : linearMapGt f 0 = {0} := by
      ext x
      simp [linearMapGt, primorialInProof, primorial_zero, Nat.not_prime_zero]
    simp [cardTotient, hadm, primorialInProof, primorial_zero, Finset.filter_singleton, Nat.not_prime_zero]
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp), ← ih]
      unfold cardTotient
      rw [cardIdentity_180 f hp, addEqPow_20 hp, Nat.totient_mul (coprimeInProof_10 hp)]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp, ← ih]
      unfold cardTotient
      rw [addIdentity_538 f hp, primorialInProof, primorialIdentity_2 hp, ← primorialInProof]

end Arithmetic.PolynomialAbcCorollaries
