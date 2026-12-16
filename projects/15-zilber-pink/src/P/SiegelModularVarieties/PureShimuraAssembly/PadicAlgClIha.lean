import Mathlib
import P.PadicFrobeniusMethod.SenTheory.MvPowerSeriesX

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius

open Polynomial IsLocalRing

section padicAlgCl_46
variable {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p)

theorem subLeMax_11 (a b : ℂ) : v.ν (a - b) ≤ max (v.ν a) (v.ν b) := by
  have := v.sumLeMul a (-b)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at this

theorem addIdentity_770 {a b : ℂ} (h : v.ν a < v.ν b) : v.ν (a + b) = v.ν b := by
  apply le_antisymm
  · exact (v.sumLeMul a b).trans (max_le h.le le_rfl)
  · have h1 := subLeMax_11 v (a + b) a
    rw [add_sub_cancel_left] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)

theorem addIdentityAbsoluteValueEq {a b : ℂ} (h : v.ν (a - b) < v.ν a) : v.ν b = v.ν a := by
  have e : b = -(a - b) + a := by ring
  rw [e, addIdentity_770 v (by rwa [AbsoluteValue.map_neg])]

include v in
theorem primeInProof_28 : p.Prime := v.hp.1

include v in
theorem pStrictBound_6 : (0 : ℝ) < p := by exact_mod_cast (primeInProof_28 v).pos

include v in
theorem pStrictBound_7 : (1 : ℝ) < p := by exact_mod_cast (primeInProof_28 v).one_lt

theorem oneBound_484 (n : ℕ) : v.ν n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.sumLeMul _ _).trans (max_le ih (by rw [AbsoluteValue.map_one]))

theorem oneBound_411 (n : ℤ) : v.ν n ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact_mod_cast oneBound_484 v m
  · push_cast; rw [AbsoluteValue.map_neg]; exact oneBound_484 v m

def subringInProof_359 : Subring ℂ where
  carrier := {x | v.ν x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun ha hb => (v.sumLeMul _ _).trans (max_le ha hb)
  neg_mem' := fun ha => by simpa using ha
  mul_mem' := fun {a b} ha hb => by
    show v.ν (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one₀ ha (by positivity) hb

theorem oneIdentity_241 {ζ : ℂ} {j : ℕ} (hj : j ≠ 0) (h : ζ ^ j = 1) : v.ν ζ = 1 := by
  have : v.ν ζ ^ j = 1 := by rw [← map_pow, h, AbsoluteValue.map_one]
  exact (pow_eq_one_iff_of_nonneg (by positivity) hj).1 this

abbrev coprimeInProof_8 (p : ℕ) : Set ℂ := {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}

theorem oneIdentity_283 {ζ : ℂ} (h : ζ ∈ coprimeInProof_8 p) : v.ν ζ = 1 := by
  obtain ⟨j, hj, hz⟩ := h
  refine oneIdentity_241 v ?_ hz
  rintro rfl
  exact (primeInProof_28 v).one_lt.ne' (by simpa using hj)

theorem oneBound_354 {x : ℂ} (hx : x ∈ Subring.closure (coprimeInProof_8 p)) : v.ν x ≤ 1 := by
  have : Subring.closure (coprimeInProof_8 p) ≤ subringInProof_359 v := Subring.closure_le.2 fun ζ h => by
    show v.ν ζ ≤ 1
    rw [oneIdentity_283 v h]
  exact this hx

theorem powEqA_7 {Q : Type} [CommRing Q] {a : Q} {q : ℕ} (h : a ^ q = a) : ∀ k, a ^ (q ^ k) = a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

include v in
theorem powIdentity_605 {ζ : ℂ} (h : ζ ∈ coprimeInProof_8 p) : ∃ f, 1 ≤ f ∧ ζ ^ (p ^ f) = ζ := by
  obtain ⟨j, hj, hz⟩ := h
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact (primeInProof_28 v).one_lt.ne' (by simpa using hj)
  refine ⟨j.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero hj0), ?_⟩
  have hm : p ^ j.totient ≡ 1 [MOD j] := Nat.ModEq.pow_totient hj.symm
  have key : ∀ n, ζ ^ n = ζ ^ (n % j) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n j, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [key, hm, ← key, pow_one]

end padicAlgCl_46

section padicAlgCl_35
variable {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p)

include v in
theorem subringMemNonunits : ((p : Subring.closure (coprimeInProof_8 p))) ∈ nonunits (Subring.closure (coprimeInProof_8 p)) := by
  intro hu
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  have h3 : (u : ℂ) * p = 1 := by simpa using congrArg Subtype.val hu
  have h4 := congrArg v.ν h3
  rw [map_mul, v.hp.2, AbsoluteValue.map_one] at h4
  have h1 : v.ν u ≤ 1 := oneBound_354 v u.2
  have hp := pStrictBound_7 v
  have : v.ν u * (p : ℝ)⁻¹ < 1 := by
    calc v.ν u * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hp
  linarith

include v in
theorem subringEqMul_8 (x : ℂ) (hx : x ∈ Subring.closure (coprimeInProof_8 p)) :
    ∃ f, 1 ≤ f ∧ ∃ z ∈ Subring.closure (coprimeInProof_8 p), x ^ (p ^ f) - x = p * z := by
  haveI : Fact p.Prime := ⟨primeInProof_28 v⟩
  have hp0 : p ≠ 0 := (primeInProof_28 v).ne_zero
  haveI := CharP.quotient (Subring.closure (coprimeInProof_8 p)) p (subringMemNonunits v)
  let π := Ideal.Quotient.mk (Ideal.span {((p : ℕ) : Subring.closure (coprimeInProof_8 p))})
  have it : ∀ {c : Subring.closure (coprimeInProof_8 p) ⧸ Ideal.span {((p : ℕ) : Subring.closure (coprimeInProof_8 p))}} {f g : ℕ},
      c ^ (p ^ f) = c → c ^ (p ^ (f * g)) = c := fun h => by rw [pow_mul]; exact powEqA_7 h _
  have key : ∀ y (hy : y ∈ Subring.closure (coprimeInProof_8 p)), ∃ f, 1 ≤ f ∧ π ⟨y, hy⟩ ^ (p ^ f) = π ⟨y, hy⟩ := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem ζ hζ =>
      obtain ⟨f, hf, h⟩ := powIdentity_605 v hζ
      exact ⟨f, hf, by rw [← map_pow]; congr 1; exact Subtype.ext (by simpa using h)⟩
    | zero => exact ⟨1, le_rfl, by show π 0 ^ (p ^ 1) = π 0; rw [map_zero, zero_pow (pow_ne_zero _ hp0)]⟩
    | one => exact ⟨1, le_rfl, by show π 1 ^ (p ^ 1) = π 1; rw [map_one, one_pow]⟩
    | add a b ha hb iha ihb =>
      obtain ⟨f, hf, h1⟩ := iha
      obtain ⟨g, hg, h2⟩ := ihb
      refine ⟨f * g, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      show π (⟨a, ha⟩ + ⟨b, hb⟩) ^ _ = π (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, add_pow_char_pow, it h1, mul_comm, it h2]
    | neg a ha ih =>
      obtain ⟨f, hf, h⟩ := ih
      refine ⟨f, hf, ?_⟩
      show π (-⟨a, ha⟩) ^ _ = π (-⟨a, ha⟩)
      rw [map_neg, neg_eq_zero_sub, sub_pow_char_pow, h, zero_pow (pow_ne_zero _ hp0)]
    | mul a b ha hb iha ihb =>
      obtain ⟨f, hf, h1⟩ := iha
      obtain ⟨g, hg, h2⟩ := ihb
      refine ⟨f * g, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      show π (⟨a, ha⟩ * ⟨b, hb⟩) ^ _ = π (⟨a, ha⟩ * ⟨b, hb⟩)
      rw [map_mul, mul_pow, it h1, mul_comm f g, it h2]
  obtain ⟨f, hf, h⟩ := key x hx
  have h0 : π (⟨x, hx⟩ ^ (p ^ f) - ⟨x, hx⟩) = 0 := by rw [map_sub, map_pow, h, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  refine ⟨f, hf, z, z.2, ?_⟩
  have := congrArg Subtype.val hz
  push_cast at this
  linear_combination -this

theorem powIdentity_1103 (N : ℕ) : ∀ x ∈ Subring.closure (coprimeInProof_8 p), ((p : ℝ)⁻¹) ^ N < v.ν x →
    ∃ k : ℕ, v.ν x = ((p : ℝ)⁻¹) ^ k := by
  induction N with
  | zero =>
    intro x hx h
    rw [pow_zero] at h
    exact absurd (oneBound_354 v hx) (not_le.2 h)
  | succ N ih =>
    intro x hx h
    rcases (oneBound_354 v hx).lt_or_eq with hlt | heq
    · obtain ⟨f, hf, z, hz, he⟩ := subringEqMul_8 v x hx
      have hp1 := pStrictBound_7 v
      have hpp := pStrictBound_6 v
      have hpos : 0 < v.ν x := lt_of_le_of_lt (by positivity) h
      have hq : 1 < p ^ f := lt_of_lt_of_le (primeInProof_28 v).one_lt (Nat.le_self_pow (by omega) p)
      have finsuppSingle_53 : v.ν (x ^ (p ^ f)) < v.ν (-x) := by
        rw [map_pow, AbsoluteValue.map_neg]; exact pow_lt_self_of_lt_one₀ hpos hlt hq
      have h1 : v.ν (x ^ (p ^ f) - x) = v.ν x := by
        rw [sub_eq_add_neg, addIdentity_770 v finsuppSingle_53, AbsoluteValue.map_neg]
      rw [he, map_mul, v.hp.2] at h1
      have hz' : v.ν z = p * v.ν x := by rw [← h1]; field_simp
      have hlt2 : ((p : ℝ)⁻¹) ^ N < v.ν z := by
        rw [hz']
        calc ((p : ℝ)⁻¹) ^ N = p * ((p : ℝ)⁻¹) ^ (N + 1) := by rw [pow_succ]; field_simp
          _ < p * v.ν x := by gcongr
      obtain ⟨k, hk⟩ := ih z hz hlt2
      exact ⟨k + 1, by rw [← h1, hk, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [heq, pow_zero]⟩

theorem powIdentity_481 (x : ℂ) (hx : x ∈ Subring.closure (coprimeInProof_8 p)) (h0 : x ≠ 0) :
    ∃ k : ℕ, v.ν x = ((p : ℝ)⁻¹) ^ k := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (v.ν.pos h0) (inv_lt_one_of_one_lt₀ (pStrictBound_7 v))
  exact powIdentity_1103 v N x hx hN

theorem powIdentity_1123 (x : ℂ) (hx : x ∈ Subfield.closure (coprimeInProof_8 p)) (h0 : x ≠ 0) :
    ∃ k : ℤ, v.ν x = (p : ℝ) ^ k := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hy0 : y ≠ 0 := by rintro rfl; simp at h0
  have hz0Impl : z ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨a, ha⟩ := powIdentity_481 v y hy hy0
  obtain ⟨b, hb⟩ := powIdentity_481 v z hz hz0Impl
  refine ⟨(b : ℤ) - a, ?_⟩
  rw [map_div₀, ha, hb, zpow_sub₀ (pStrictBound_6 v).ne', zpow_natCast, zpow_natCast, inv_pow, inv_pow, inv_div_inv]

end padicAlgCl_35

section ContainsSpecialLinearElimCard
variable {p : ℕ} (e : Loc p)

theorem powIdentity_1179 (x : ℂ) (hx : x ∈ e.K) (h0 : x ≠ 0) : ∃ k : ℤ, e.v.ν x = (p : ℝ) ^ k := by
  obtain ⟨b, hb, hxb⟩ := (e.hK.2 x).1 hx (e.v.ν x) (e.v.ν.pos h0)
  have := addIdentityAbsoluteValueEq e.v hxb
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at this
    exact h0 ((AbsoluteValue.eq_zero _).1 this.symm)
  obtain ⟨k, hk⟩ := powIdentity_1123 e.v b hb hb0Impl
  exact ⟨k, by rw [← this, hk]⟩

theorem eqOrNeMapZeroLe_2 (x : ℂ) (hx : x ∈ e.K) (h : e.v.ν x < 1) : e.v.ν x ≤ (p : ℝ)⁻¹ := by
  have hp1 := pStrictBound_7 e.v
  rcases eq_or_ne x 0 with rfl | h0
  · rw [map_zero]; positivity
  obtain ⟨k, hk⟩ := powIdentity_1179 e x hx h0
  rw [hk] at h ⊢
  have : k < 0 := by
    by_contra hc; push_neg at hc; exact absurd h (not_lt.2 (one_le_zpow₀ hp1.le hc))
  calc (p : ℝ) ^ k ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1.le (by omega)
    _ = _ := zpow_neg_one _

theorem iffPadicAlgCl (a : e.K) : a ∈ e.W ↔ e.v.ν a ≤ 1 := (e.valuationLePow_2 _)

end ContainsSpecialLinearElimCard

section padicAlgCl_41
variable {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p)

theorem powLeSub_5 {x y : ℂ} (hx : v.ν x ≤ 1) (hy : v.ν y ≤ 1) (n : ℕ) :
    v.ν (x ^ n - y ^ n) ≤ v.ν (x - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (v.sumLeMul _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) hx).trans ih
    · rw [map_mul, map_pow]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hy)

theorem aevalLeSub (g : ℤ[X]) {x y : ℂ} (hx : v.ν x ≤ 1) (hy : v.ν y ≤ 1) :
    v.ν (aeval x g - aeval y g) ≤ v.ν (x - y) := by
  refine Polynomial.induction_on' g ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact (v.sumLeMul _ _).trans (max_le ha hb)
  · intro n a
    rw [aeval_monomial, aeval_monomial, ← mul_sub, map_mul]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans (powLeSub_5 v hx hy n)
    rw [algebraMap_int_eq, eq_intCast]; exact oneBound_411 v a

theorem aevalIdentity_606 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (g : ℤ[X]) (a : A) :
    φ (aeval a g) = aeval (φ a) g := by
  refine Polynomial.induction_on' g ?_ ?_
  · intro q r hq hr; rw [map_add, map_add, map_add, hq, hr]
  · intro n c; simp [aeval_monomial, eq_intCast]

theorem sumLtOne_17 {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem oneLeProd_8 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIff_15 (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (o : O) : IsUnit o ↔ v.ν o = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : v.ν ((u : O) : ℂ) ≤ 1 := (hO _).1 (u : O).2
    have h2 : v.ν (((u⁻¹ : Oˣ) : O) : ℂ) ≤ 1 := (hO _).1 ((u⁻¹ : Oˣ) : O).2
    have h3 : ((u : O) : ℂ) * (((u⁻¹ : Oˣ) : O) : ℂ) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have h4 := congrArg v.ν h3
    rw [map_mul, AbsoluteValue.map_one] at h4
    nlinarith [v.ν.nonneg ((u : O) : ℂ), v.ν.nonneg (((u⁻¹ : Oˣ) : O) : ℂ)]
  · intro h
    have h0 : (o : ℂ) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    have hi : (o : ℂ)⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, h, inv_one])
    refine ⟨⟨o, ⟨_, hi⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show (o : ℂ) * (o : ℂ)⁻¹ = 1; exact mul_inv_cancel₀ h0
    · show (o : ℂ)⁻¹ * (o : ℂ) = 1; exact inv_mul_cancel₀ h0

theorem isLocalRingIff_9 (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (o : O) :
    o ∈ IsLocalRing.maximalIdeal O ↔ v.ν o < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnitIff_15 v O hO]
  exact ⟨fun h => lt_of_le_of_ne ((hO _).1 o.2) h, fun h => h.ne⟩

end padicAlgCl_41

section padicAlgCl_39
variable {p : ℕ} [Fact p.Prime]

theorem monicLtOne_2 (t : PadicAlgCl p) (ht : ‖t‖ ≤ 1) : ∃ g : ℤ[X], g.Monic ∧ ‖aeval t g‖ < 1 := by
  classical
  have hint : IsIntegral ℚ_[p] t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
  have hmonImpl : (minpoly ℚ_[p] t).Monic := minpoly.monic hint
  have hsvImpl : spectralValue (minpoly ℚ_[p] t) ≤ 1 := ht
  have hc : ∀ n, ‖(minpoly ℚ_[p] t).coeff n‖ ≤ 1 := (spectralValue_le_one_iff hmonImpl).1 hsvImpl
  let c : ℕ → ℤ_[p] := fun n => ⟨(minpoly ℚ_[p] t).coeff n, hc n⟩
  choose k _ hk2Impl using fun n => PadicInt.exists_mem_range (c n)
  set d := (minpoly ℚ_[p] t).natDegree
  let g : ℤ[X] := X ^ d + ∑ i ∈ Finset.range d, C ((k i : ℤ)) * X ^ i
  have hdegImpl : (∑ i ∈ Finset.range d, C ((k i : ℤ)) * X ^ i).degree < (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow]
    have : (∑ i ∈ Finset.range d, C ((k i : ℤ)) * X ^ i) ∈ degreeLT ℤ d :=
      Submodule.sum_mem _ fun i hi => mem_degreeLT.2
        (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Finset.mem_range.1 hi))
    exact mem_degreeLT.1 this
  refine ⟨g, (monic_X_pow d).add_of_left hdegImpl, ?_⟩
  have hm0 : aeval t (minpoly ℚ_[p] t) = 0 := minpoly.aeval _ _
  have h2 : aeval t (minpoly ℚ_[p] t) = t ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℚ_[p] (PadicAlgCl p) ((minpoly ℚ_[p] t).coeff i) * t ^ i := by
    conv_lhs => rw [hmonImpl.as_sum]
    simp [map_sum, d]
  have h3 : aeval t g = t ^ d + ∑ i ∈ Finset.range d, algebraMap ℚ_[p] (PadicAlgCl p) ((k i : ℚ_[p])) * t ^ i := by
    simp [g, map_sum]
  have h4 : aeval t g = ∑ i ∈ Finset.range d,
      algebraMap ℚ_[p] (PadicAlgCl p) ((k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i) * t ^ i := by
    rw [← sub_zero (aeval t g), ← hm0, h3, h2]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h4]
  apply sumLtOne_17
  intro i _
  rw [norm_mul, norm_pow]
  have e1 : ‖algebraMap ℚ_[p] (PadicAlgCl p) ((k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i)‖ =
      ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ := spectralNorm_extends _
  have e2 : ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ < 1 := by
    have h := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 (hk2Impl i))
    rw [PadicInt.norm_def] at h
    have e : ((c i - (k i : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = (minpoly ℚ_[p] t).coeff i - (k i : ℚ_[p]) := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [e, norm_sub_rev] at h
    exact h
  rw [e1]
  calc ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ * ‖t‖ ^ i ≤ ‖(k i : ℚ_[p]) - (minpoly ℚ_[p] t).coeff i‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) ht
    _ < 1 := by rwa [mul_one]

theorem uniformSpaceLtOne (y : ℂ_[p]) :
    ∃ t : PadicAlgCl p, ‖y - (UniformSpace.Completion.coeRingHom : PadicAlgCl p →+* ℂ_[p]) t‖ < 1 := by
  obtain ⟨t, ht⟩ := (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))) y 1 one_pos
  exact ⟨t, by rw [dist_eq_norm] at ht; exact ht⟩

end padicAlgCl_39

section padicAlgCl_38
variable {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p)

theorem monicLtOne (hvImpl : ToMonoidHomUnderTheory.affineHeightIdeal v) (x : ℂ) (hx : v.ν x ≤ 1) : ∃ g : ℤ[X], g.Monic ∧ v.ν (aeval x g) < 1 := by
  obtain ⟨hF, j, hj⟩ := hvImpl
  obtain ⟨t, ht⟩ := uniformSpaceLtOne (j x)
  set cc : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  have hnorm : ∀ s : PadicAlgCl p, ‖cc s‖ = ‖s‖ := fun s => UniformSpace.Completion.norm_coe s
  have hAlgebraMapIdentity_12 : ‖j x‖ ≤ 1 := by rw [← hj]; exact hx
  have ht1Impl : ‖t‖ ≤ 1 := by
    rw [← hnorm]
    have e : cc t = j x - (j x - cc t) := by ring
    rw [e]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le hAlgebraMapIdentity_12 ht.le)
  obtain ⟨g, hg, hgt⟩ := monicLtOne_2 t ht1Impl
  set t' := j.symm (cc t)
  have hRingEquivIdentity : v.ν t' = ‖t‖ := by rw [hj, RingEquiv.apply_symm_apply, hnorm]
  have hxt : v.ν (x - t') < 1 := by rw [hj, map_sub, RingEquiv.apply_symm_apply]; exact ht
  have hgtImpl : v.ν (aeval t' g) < 1 := by
    have h1 : j (aeval t' g) = aeval (cc t) g := by
      rw [show j (aeval t' g) = j.toRingHom (aeval t' g) from rfl, aevalIdentity_606 j.toRingHom g t']
      show aeval (j (j.symm (cc t))) g = _
      rw [RingEquiv.apply_symm_apply]
    rw [hj, h1, ← aevalIdentity_606 cc g t, hnorm]
    exact hgt
  refine ⟨g, hg, ?_⟩
  have e : aeval x g = (aeval x g - aeval t' g) + aeval t' g := by ring
  rw [e]
  exact lt_of_le_of_lt (v.sumLeMul _ _) (max_lt (lt_of_le_of_lt (aevalLeSub v g hx (by rw [hRingEquivIdentity]; exact ht1Impl)) hxt) hgtImpl)

theorem oneLePow_25 (hvImpl : ToMonoidHomUnderTheory.affineHeightIdeal v) (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (x : ℂ)
    (hx : v.ν x ≤ 1) : ∃ f, 1 ≤ f ∧ v.ν (x ^ (p ^ f) - x) < 1 := by
  classical
  obtain ⟨g, hg, hgx⟩ := monicLtOne v hvImpl x hx
  have hpr := primeInProof_28 v
  haveI : Fact p.Prime := ⟨hpr⟩
  let sigInProof : O := ⟨x, (hO x).2 hx⟩
  let r := IsLocalRing.residue O
  have hres : ∀ o : O, r o = 0 ↔ v.ν o < 1 := fun o => by
    rw [IsLocalRing.residue_eq_zero_iff, isLocalRingIff_9 v O hO]
  haveI : CharP (IsLocalRing.ResidueField O) p := by
    apply (CharP.charP_iff_prime_eq_zero hpr).2
    rw [← map_natCast r, hres]
    show v.ν (p : ℂ) < 1
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (pStrictBound_7 v)
  set u := r sigInProof
  have hcoImpl : ∀ o : O, ((aeval o g : O) : ℂ) = aeval (o : ℂ) g := fun o => aevalIdentity_606 O.subtype g o
  have hu : aeval u g = 0 := by
    show aeval (r sigInProof) g = 0
    rw [← aevalIdentity_606 r g sigInProof, hres, hcoImpl]; exact hgx
  set G := g.map (Int.castRingHom (IsLocalRing.ResidueField O))
  have hG : G ≠ 0 := (hg.map _).ne_zero
  have oneLeExpExp : ∀ i, u ^ (p ^ i) ∈ G.roots.toFinset := fun i => by
    rw [Multiset.mem_toFinset, mem_roots hG, IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def,
      ← iterateFrobenius_def, ← aevalIdentity_606, hu, map_zero]
  have hcard : G.roots.toFinset.card < (Finset.range (G.natDegree + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le _).trans (card_roots' G))
  obtain ⟨i, _, i', _, hNeInProof, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun i => u ^ (p ^ i)) (fun i _ => oneLeExpExp i)
  have key : ∀ a b, a < b → u ^ (p ^ a) = u ^ (p ^ b) → u ^ (p ^ (b - a)) = u := by
    intro a b hab h
    apply (iterateFrobenius (IsLocalRing.ResidueField O) p a).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le]
    exact h.symm
  have hf : ∃ f, 1 ≤ f ∧ u ^ (p ^ f) = u := by
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · exact ⟨i' - i, by omega, key i i' h heq⟩
    · exact ⟨i - i', by omega, key i' i h heq.symm⟩
  obtain ⟨f, hf1, hfu⟩ := hf
  refine ⟨f, hf1, ?_⟩
  have : r (sigInProof ^ (p ^ f) - sigInProof) = 0 := by rw [map_sub, map_pow, hfu, sub_self]
  rw [hres] at this
  exact this

theorem coprimeLtOne (hvImpl : ToMonoidHomUnderTheory.affineHeightIdeal v) (O : ValuationSubring ℂ) (hO : ∀ x, x ∈ O ↔ v.ν x ≤ 1) (x : ℂ)
    (hx : v.ν x ≤ 1) : ∃ ζ : ℂ, (ζ = 0 ∨ ζ ∈ coprimeInProof_8 p) ∧ v.ν (x - ζ) < 1 := by
  classical
  obtain ⟨f, hf, h⟩ := oneLePow_25 v hvImpl O hO x hx
  rcases hx.lt_or_eq with hlt | heq
  · exact ⟨0, Or.inl rfl, by rw [sub_zero]; exact hlt⟩
  have hpr := primeInProof_28 v
  have hp1 : 1 < p ^ f := lt_of_lt_of_le hpr.one_lt (Nat.le_self_pow (by omega) p)
  set m := p ^ f - 1 with hMEqAdd
  have hm : 0 < m := by omega
  have hpf : p ^ f = m + 1 := by omega
  have hcop : m.Coprime p := by
    have h1 : Nat.gcd m p ∣ p ^ f := (Nat.gcd_dvd_right m p).trans (dvd_pow_self p (by omega))
    have h2 := Nat.gcd_dvd_left m p
    have h3 : Nat.gcd m p ∣ p ^ f - m := Nat.dvd_sub h1 h2
    rw [show p ^ f - m = 1 by omega] at h3
    exact Nat.dvd_one.1 h3
  have h2 : v.ν (x ^ m - 1) < 1 := by
    have e : x ^ (p ^ f) - x = x * (x ^ m - 1) := by rw [hpf]; ring
    rwa [e, map_mul, heq, one_mul] at h
  have hprim := Complex.isPrimitiveRoot_exp m hm.ne'
  have hprodImpl := X_pow_sub_one_eq_prod hm hprim
  have logHeightLeFinrank := congrArg (Polynomial.eval x) hprodImpl
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at logHeightLeFinrank
  by_contra hNeInProof
  push_neg at hNeInProof
  have : 1 ≤ v.ν (x ^ m - 1) := by
    rw [logHeightLeFinrank, map_prod]
    exact oneLeProd_8 _ _ fun ζ hζ => hNeInProof ζ (Or.inr ⟨m, hcop, (mem_nthRootsFinset hm 1).1 hζ⟩)
  linarith

end padicAlgCl_38

section padicAlgCl_45
variable {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p)

theorem subLePow_4 (hvImpl : ToMonoidHomUnderTheory.affineHeightIdeal v) (f : ℕ → ℂ) (hf : ∀ m n, m ≤ n → v.ν (f m - f n) ≤ ((p : ℝ)⁻¹) ^ m) :
    ∃ L, ∀ n, v.ν (f n - L) ≤ ((p : ℝ)⁻¹) ^ n := by
  obtain ⟨hF, j, hj⟩ := hvImpl
  have hp1 := pStrictBound_7 v
  have hq0Impl : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hq1Impl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hc : CauchySeq fun n => j (f n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hq1Impl
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← map_sub, ← hj, ← AbsoluteValue.map_neg, neg_sub]
    exact lt_of_le_of_lt (hf N n hn) hN
  obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨j.symm M, fun n => ?_⟩
  rw [hj, map_sub, RingEquiv.apply_symm_apply]
  have ht : Filter.Tendsto (fun k => ‖j (f n) - j (f k)‖) Filter.atTop (nhds ‖j (f n) - M‖) :=
    (tendsto_const_nhds.sub hM).norm
  refine le_of_tendsto ht (Filter.eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
  rw [← map_sub, ← hj]
  exact hf n k hk

theorem idealIffPow_3 {O : Type} [CommRing O] (n : ℕ) (x : O) :
    x ∈ ((Ideal.span {(p : O)}) ^ n • (⊤ : Submodule O O)) ↔ ∃ a : O, x = (p : O) ^ n * a := by
  rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton']
  exact ⟨fun ⟨a, h⟩ => ⟨a, by rw [← h, mul_comm]⟩, fun ⟨a, h⟩ => ⟨a, by rw [h, mul_comm]⟩⟩

theorem invLtOneOfOneLtPrime (hvImpl : ToMonoidHomUnderTheory.affineHeightIdeal v) {O : Type} [CommRing O] (ι : O →+* ℂ) (hinj : Function.Injective ι)
    (hle : ∀ o, v.ν (ι o) ≤ 1)
    (hdivImpl : ∀ o n, v.ν (ι o) ≤ ((p : ℝ)⁻¹) ^ n → ∃ o', o = (p : O) ^ n * o')
    (hclo : ∀ (f : ℕ → O) (L : ℂ), (∀ n, v.ν (ι (f n) - L) ≤ ((p : ℝ)⁻¹) ^ n) → ∃ o, ι o = L) :
    IsRegularIsAdicCompleteCondition p O := by
  have hp1 := pStrictBound_7 v
  have hq1Impl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (primeInProof_28 v).ne_zero
  have hvalImpl : ∀ (n : ℕ) (a : O), v.ν (ι ((p : O) ^ n * a)) ≤ ((p : ℝ)⁻¹) ^ n := fun n a => by
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, v.hp.2]
    exact mul_le_of_le_one_right (by positivity) (hle a)
  refine ⟨⟨fun a b h => hinj ?_, fun a b h => hinj ?_⟩, ?_⟩
  · have := congrArg ι h
    simp only [map_mul, map_natCast] at this
    exact mul_left_cancel₀ hp0 this
  · have := congrArg ι h
    simp only [map_mul, map_natCast] at this
    exact mul_right_cancel₀ hp0 this
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have h1 : ∀ n, v.ν (ι x) ≤ ((p : ℝ)⁻¹) ^ n := fun n => by
      obtain ⟨a, ha⟩ := (idealIffPow_3 n x).1 (by simpa [SModEq.sub_mem] using hx n)
      rw [ha]; exact hvalImpl n a
    apply hinj
    rw [map_zero]
    by_contra h0
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (v.ν.pos h0) hq1Impl
    exact absurd (h1 N) (not_le.2 hN)
  · intro f hf
    have hf' : ∀ m n, m ≤ n → v.ν (ι (f m) - ι (f n)) ≤ ((p : ℝ)⁻¹) ^ m := fun m n hmn => by
      obtain ⟨a, ha⟩ := (idealIffPow_3 m (f m - f n)).1 (SModEq.sub_mem.1 (hf hmn))
      rw [← map_sub, ha]; exact hvalImpl m a
    obtain ⟨L, hL⟩ := subLePow_4 v hvImpl (fun n => ι (f n)) hf'
    obtain ⟨o, ho⟩ := hclo f L hL
    refine ⟨o, fun n => SModEq.sub_mem.2 ((idealIffPow_3 n _).2 ?_)⟩
    apply hdivImpl
    rw [map_sub, ho]; exact hL n

end padicAlgCl_45

section padicAlgCl_43
variable {p : ℕ} (e : Loc p)

theorem subfieldSubsetClosureMem_3 {ζ : ℂ} (h : ζ ∈ coprimeInProof_8 p) : ζ ∈ e.K :=
  (e.hK.2 ζ).2 fun ε hε => ⟨ζ, Subfield.subset_closure h, by rw [sub_self, map_zero]; exact hε⟩

theorem lMembership_9 (f : ℕ → ℂ) (hf : ∀ n, f n ∈ e.K) (L : ℂ)
    (hL : ∀ n, e.v.ν (f n - L) ≤ ((p : ℝ)⁻¹) ^ n) : L ∈ e.K := by
  refine (e.hK.2 L).2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (pStrictBound_7 e.v))
  obtain ⟨b, hb, hfb⟩ := (e.hK.2 (f N)).1 (hf N) ε hε
  refine ⟨b, hb, ?_⟩
  have e1 : L - b = -(f N - L) + (f N - b) := by ring
  rw [e1]
  refine lt_of_le_of_lt (e.v.sumLeMul _ _) (max_lt ?_ hfb)
  rw [AbsoluteValue.map_neg]; exact lt_of_le_of_lt (hL N) hN

theorem primeNeZero_2 : IsRegularIsAdicCompleteCondition p e.w.V := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (primeInProof_28 e.v).ne_zero
  refine invLtOneOfOneLtPrime e.v e.cp e.w.V.subtype Subtype.val_injective (fun o => (e.valuationLePow_2 o).1 o.2) ?_ ?_
  · intro o n h
    have hm : (o : ℂ) / (p : ℂ) ^ n ∈ e.w.V := by
      rw [e.valuationLePow_2, map_div₀, map_pow, e.v.hp.2, div_le_one (pow_pos (inv_pos.2 (pStrictBound_6 e.v)) n)]; exact h
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    show (o : ℂ) = (p : ℂ) ^ n * ((o : ℂ) / (p : ℂ) ^ n)
    field_simp
  · intro f L hL
    refine ⟨⟨L, (e.valuationLePow_2 L).2 ?_⟩, rfl⟩
    have e1 : L = f 0 - (f 0 - L) := by ring
    rw [e1]
    exact (subLeMax_11 e.v _ _).trans (max_le ((e.valuationLePow_2 _).1 (f 0).2) (by simpa using hL 0))

theorem primeNeZero : IsRegularIsAdicCompleteCondition p e.W := by
  have hp0 : (p : e.K) ≠ 0 := by exact_mod_cast (primeInProof_28 e.v).ne_zero
  refine invLtOneOfOneLtPrime e.v e.cp (e.K.subtype.comp e.W.subtype)
    (e.K.subtype_injective.comp Subtype.val_injective) (fun o => (iffPadicAlgCl e _).1 o.2) ?_ ?_
  · intro o n h
    have hm : (o : e.K) / (p : e.K) ^ n ∈ e.W := by
      rw [iffPadicAlgCl, Subfield.coe_div, map_div₀, SubmonoidClass.coe_pow, map_pow]
      rw [show ((p : e.K) : ℂ) = (p : ℂ) from rfl, e.v.hp.2, div_le_one (pow_pos (inv_pos.2 (pStrictBound_6 e.v)) n)]; exact h
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    show (o : e.K) = (p : e.K) ^ n * ((o : e.K) / (p : e.K) ^ n)
    field_simp
  · intro f L hL
    have hK : L ∈ e.K := lMembership_9 e _ (fun n => ((f n : e.K)).2) L hL
    refine ⟨⟨⟨L, hK⟩, (iffPadicAlgCl e _).2 ?_⟩, rfl⟩
    show e.v.ν L ≤ 1
    have e1 : L = ((f 0 : e.K) : ℂ) - (((f 0 : e.K) : ℂ) - L) := by ring
    rw [e1]
    exact (subLeMax_11 e.v _ _).trans (max_le ((iffPadicAlgCl e _).1 (f 0).2) (by simpa using hL 0))

theorem isUnitIff_11 (o : e.W) : IsUnit o ↔ e.v.ν ((o : e.K) : ℂ) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (iffPadicAlgCl e _).1 (u : e.W).2
    have h2 := (iffPadicAlgCl e _).1 ((u⁻¹ : e.Wˣ) : e.W).2
    have h3 : (((u : e.W) : e.K) : ℂ) * ((((u⁻¹ : e.Wˣ) : e.W) : e.K) : ℂ) = 1 :=
      congrArg (fun z : e.W => ((z : e.K) : ℂ)) u.mul_inv
    have h4 := congrArg e.v.ν h3
    rw [map_mul, AbsoluteValue.map_one] at h4
    nlinarith [e.v.ν.nonneg (((u : e.W) : e.K) : ℂ), e.v.ν.nonneg ((((u⁻¹ : e.Wˣ) : e.W) : e.K) : ℂ)]
  · intro h
    have h0 : (o : e.K) ≠ 0 := fun h0 => by rw [h0] at h; simp at h
    have hi : (o : e.K)⁻¹ ∈ e.W := (iffPadicAlgCl e _).2 (by rw [Subfield.coe_inv, map_inv₀, h, inv_one])
    refine ⟨⟨o, ⟨_, hi⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show (o : e.K) * (o : e.K)⁻¹ = 1; exact mul_inv_cancel₀ h0
    · show (o : e.K)⁻¹ * (o : e.K) = 1; exact inv_mul_cancel₀ h0

theorem isLocalRingIff_12 (o : e.W) : o ∈ IsLocalRing.maximalIdeal e.W ↔ e.v.ν ((o : e.K) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnitIff_11 e]
  exact ⟨fun h => lt_of_le_of_ne ((iffPadicAlgCl e _).1 o.2) h, fun h => h.ne⟩

theorem powIdentity_428 (o : e.W) (h0 : o ≠ 0) : ∃ n : ℕ, e.v.ν ((o : e.K) : ℂ) = ((p : ℝ)⁻¹) ^ n := by
  have hx0 : ((o : e.K) : ℂ) ≠ 0 := fun h => h0 (Subtype.ext (Subtype.ext h))
  obtain ⟨k, hk⟩ := powIdentity_1179 e _ (o : e.K).2 hx0
  have hle := (iffPadicAlgCl e _).1 o.2
  rw [hk] at hle
  have hp1 := pStrictBound_7 e.v
  have hk0Impl : k ≤ 0 := by
    by_contra hc; push_neg at hc; exact absurd hle (not_le.2 (one_lt_zpow₀ hp1 hc))
  refine ⟨(-k).toNat, ?_⟩
  rw [hk, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]

theorem isPrincipalIdealRingInProof_2 : IsPrincipalIdealRing e.W := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ e.v.ν ((y : e.K) : ℂ) = ((p : ℝ)⁻¹) ^ n := by
    obtain ⟨n, hn⟩ := powIdentity_428 e x hx0; exact ⟨n, x, hxI, hx0, hn⟩
  obtain ⟨y, hyI, hy0, hy⟩ := Nat.find_spec hex
  refine ⟨⟨y, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hyI)⟩⟩
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0Impl
  · exact Submodule.zero_mem _
  obtain ⟨m, hm⟩ := powIdentity_428 e z hz0Impl
  have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨z, hz, hz0Impl, hm⟩
  have hIsIntegralIdentity : (y : e.K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hq : (z : e.K) / (y : e.K) ∈ e.W := by
    rw [iffPadicAlgCl, Subfield.coe_div, map_div₀, hm, hy, div_le_one (pow_pos (inv_pos.2 (pStrictBound_6 e.v)) _)]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (pStrictBound_7 e.v).le) hle
  exact Ideal.mem_span_singleton'.2 ⟨⟨_, hq⟩, Subtype.ext (by
    show (z : e.K) / (y : e.K) * (y : e.K) = z; exact div_mul_cancel₀ _ hIsIntegralIdentity)⟩

theorem subalgebraInProof_200 : ChevalleyGroups.IsNoetherianRingMaximalIdeal e.W e.ϖ := by
  haveI := isPrincipalIdealRingInProof_2 e
  have hϖ : ((e.ϖ.1 : e.K) : ℂ) = p := by rw [e.hϖ]; rfl
  have hMulEqMulNonneg_42 : e.v.ν ((e.ϖ.1 : e.K) : ℂ) = (p : ℝ)⁻¹ := by rw [hϖ, e.v.hp.2]
  have hp1 := pStrictBound_7 e.v
  have mulRingNorm : (e.ϖ.1 : e.K) ∈ e.W := by
    rw [iffPadicAlgCl, hMulEqMulNonneg_42]; exact inv_le_one_of_one_le₀ hp1.le
  refine ⟨inferInstance, mulRingNorm, ?_⟩
  ext x
  rw [isLocalRingIff_12, Ideal.mem_span_singleton']
  constructor
  · intro h
    have h2 := eqOrNeMapZeroLe_2 e _ (x : e.K).2 h
    have hq : (x : e.K) / e.ϖ.1 ∈ e.W := by
      rw [iffPadicAlgCl, Subfield.coe_div, map_div₀, hMulEqMulNonneg_42, div_le_one (inv_pos.2 (pStrictBound_6 e.v))]; exact h2
    exact ⟨⟨_, hq⟩, Subtype.ext (by
      show (x : e.K) / e.ϖ.1 * e.ϖ.1 = x; exact div_mul_cancel₀ _ e.ϖ.ne_zero)⟩
  · rintro ⟨a, rfl⟩
    show e.v.ν (((a : e.K) * e.ϖ.1 : e.K) : ℂ) < 1
    rw [Subfield.coe_mul, map_mul, hMulEqMulNonneg_42]
    calc e.v.ν ((a : e.K) : ℂ) * (p : ℝ)⁻¹ ≤ 1 * (p : ℝ)⁻¹ := by
          gcongr; exact (iffPadicAlgCl e _).1 a.2
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hp1

end padicAlgCl_43

section padicAlgCl_28
variable {p : ℕ} (e : Loc p)

theorem padicAlgClEq (a : e.K) : e.v.ν ((e.σ a : e.K) : ℂ) = e.v.ν a := by rw [e.hK.1, (e.v.fr _).1]

theorem liftInProof_32 : Lift p e.toRingHomSubtype := by
  intro f
  rw [Ideal.mem_span_singleton']
  have hp0 : (p : e.K) ≠ 0 := by exact_mod_cast (primeInProof_28 e.v).ne_zero
  set d : e.K := e.σ f - (f : e.K) ^ p with hd
  have hDegreeEqAdd : e.v.ν (d : ℂ) < 1 := by
    rw [hd]; push_cast; rw [e.hK.1]
    exact (e.v.fr _).2 ((iffPadicAlgCl e _).1 f.2)
  have h2 := eqOrNeMapZeroLe_2 e _ d.2 hDegreeEqAdd
  have hq : d / (p : e.K) ∈ e.W := by
    rw [iffPadicAlgCl, Subfield.coe_div, map_div₀, show ((p : e.K) : ℂ) = (p : ℂ) from rfl, e.v.hp.2,
      div_le_one (inv_pos.2 (pStrictBound_6 e.v))]
    exact h2
  refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
  show d / (p : e.K) * (p : e.K) = e.σ f - (f : e.K) ^ p
  rw [div_mul_cancel₀ _ hp0]

theorem bijectiveInProof_20 : Function.Bijective e.toRingHomSubtype := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact e.σ.injective (congrArg Subtype.val h)
  · intro b
    have hm : e.σ.symm b ∈ e.W := by
      rw [iffPadicAlgCl, ← padicAlgClEq, RingEquiv.apply_symm_apply]; exact (iffPadicAlgCl e _).1 b.2
    exact ⟨⟨_, hm⟩, Subtype.ext (e.σ.apply_symm_apply _)⟩

theorem subLtOne_46 (x : e.w.V) : ∃ a : e.W, e.v.ν ((x : ℂ) - ((e.ι a : e.w.V) : ℂ)) < 1 := by
  obtain ⟨ζ, hζ, hlt⟩ := coprimeLtOne e.v e.cp e.w.V e.valuationLePow_2 x ((e.valuationLePow_2 x).1 x.2)
  have hK : ζ ∈ e.K := by
    rcases hζ with h | h
    · rw [h]; exact e.K.zero_mem
    · exact subfieldSubsetClosureMem_3 e h
  have hW : (⟨ζ, hK⟩ : e.K) ∈ e.W := by
    rw [iffPadicAlgCl]
    rcases hζ with h | h
    · show e.v.ν ζ ≤ 1; rw [h, map_zero]; exact zero_le_one
    · exact (oneIdentity_283 e.v h).le
  exact ⟨⟨_, hW⟩, hlt⟩

theorem subLtOne_30 (y : ℂ) (hy : e.v.ν y ≤ 1) (h : e.v.ν (y ^ p - y) < 1) : ∃ i : ℕ, e.v.ν (y - i) < 1 := by
  classical
  have hpr := primeInProof_28 e.v
  haveI : Fact p.Prime := ⟨hpr⟩
  let O := e.w.V
  let r := IsLocalRing.residue O
  have hres : ∀ o : O, r o = 0 ↔ e.v.ν o < 1 := fun o => by
    rw [IsLocalRing.residue_eq_zero_iff, isLocalRingIff_9 e.v O e.valuationLePow_2]
  haveI : CharP (IsLocalRing.ResidueField O) p := by
    apply (CharP.charP_iff_prime_eq_zero hpr).2
    rw [← map_natCast r, hres]
    show e.v.ν (p : ℂ) < 1
    rw [e.v.hp.2]; exact inv_lt_one_of_one_lt₀ (pStrictBound_7 e.v)
  let yo : O := ⟨y, (e.valuationLePow_2 y).2 hy⟩
  set u := r yo
  have hu : u ^ p = u := by
    have : r (yo ^ p - yo) = 0 := (hres _).2 h
    rw [map_sub, map_pow, sub_eq_zero] at this
    exact this
  by_contra hNeInProof
  push_neg at hNeInProof
  have hne' : ∀ i : ℕ, i < p → u ≠ (i : IsLocalRing.ResidueField O) := fun i _ hi => by
    have := hNeInProof i
    have h0 : r (yo - (i : O)) = 0 := by rw [map_sub, map_natCast, ← hi, sub_self]
    rw [hres] at h0
    exact absurd h0 (not_lt.2 this)
  set P : Polynomial (IsLocalRing.ResidueField O) := X ^ p - X
  have hdegImpl : P.natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hpr.one_lt]
  have hP0 : P ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdegImpl; exact hpr.ne_zero hdegImpl.symm
  have hroots : insert u ((Finset.range p).image (fun i : ℕ => (i : IsLocalRing.ResidueField O))) ⊆
      P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hu
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
      show (i : IsLocalRing.ResidueField O) ^ p = (i : IsLocalRing.ResidueField O)
      rw [← map_natCast (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O)) i, ← map_pow, ZMod.pow_card]
  have hinj : Set.InjOn (fun i : ℕ => (i : IsLocalRing.ResidueField O)) (Finset.range p) := by
    intro a ha b hb hab
    have := (CharP.natCast_eq_natCast (IsLocalRing.ResidueField O) p).1 hab
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
  have hcard := Finset.card_le_card hroots
  rw [Finset.card_insert_of_notMem (fun hm => by
      obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 hm
      exact hne' i (Finset.mem_range.1 hi) hi'.symm),
    Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have := (Multiset.toFinset_card_le _).trans (card_roots' P)
  rw [hdegImpl] at this
  omega

end padicAlgCl_28

section padicAlgCl_27
variable {p : ℕ} (e : Loc p)

theorem powIdentity_653 (n : ℕ) : ∀ u : e.K, e.v.ν (u : ℂ) ≤ 1 → e.σ u = u →
    ∃ q : ℤ, e.v.ν ((u : ℂ) - q) ≤ ((p : ℝ)⁻¹) ^ n := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (primeInProof_28 e.v).ne_zero
  induction n with
  | zero => intro u hu _; exact ⟨0, by simpa using hu⟩
  | succ n ih =>
    intro u hu hσ
    have cardInProof_127 : e.v.σ (u : ℂ) = u := by rw [← e.hK.1, hσ]
    have h1 : e.v.ν ((u : ℂ) ^ p - u) < 1 := by
      have := (e.v.fr (u : ℂ)).2 hu
      rw [cardInProof_127] at this
      rw [← AbsoluteValue.map_neg, neg_sub]; exact this
    obtain ⟨i, hi⟩ := subLtOne_30 e u hu h1
    set d : e.K := u - (i : e.K) with hd
    have hdc : (d : ℂ) = (u : ℂ) - i := by rw [hd]; push_cast; rfl
    have hd1Impl : e.v.ν (d : ℂ) ≤ (p : ℝ)⁻¹ := eqOrNeMapZeroLe_2 e _ d.2 (by rw [hdc]; exact hi)
    set u1 : e.K := d / (p : e.K) with padicAlgCl_30
    have hSubfieldIdentity_33 : (u1 : ℂ) = (d : ℂ) / p := by rw [padicAlgCl_30, Subfield.coe_div]; rfl
    have hu1 : e.v.ν (u1 : ℂ) ≤ 1 := by
      rw [hSubfieldIdentity_33, map_div₀, e.v.hp.2, div_le_one (inv_pos.2 (pStrictBound_6 e.v))]; exact hd1Impl
    have hσ1 : e.σ u1 = u1 := by rw [padicAlgCl_30, hd, map_div₀, map_sub, hσ, map_natCast, map_natCast]
    obtain ⟨q1Impl, hq1Impl⟩ := ih u1 hu1 hσ1
    refine ⟨i + p * q1Impl, ?_⟩
    have e1 : (u : ℂ) - ((i + p * q1Impl : ℤ) : ℂ) = p * ((u1 : ℂ) - q1Impl) := by
      rw [hSubfieldIdentity_33, hdc]; push_cast; field_simp; ring
    rw [e1]
    calc e.v.ν ((p : ℂ) * ((u1 : ℂ) - q1Impl)) = (p : ℝ)⁻¹ * e.v.ν ((u1 : ℂ) - q1Impl) := by rw [map_mul, e.v.hp.2]
      _ ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_left hq1Impl (inv_nonneg.2 (pStrictBound_6 e.v).le)
      _ = _ := by rw [pow_succ, mul_comm]

theorem subStrictBound_10 (a : e.K) : e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν ((a : ℂ) - q) < ε := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (primeInProof_28 e.v).ne_zero
  have hpp := pStrictBound_6 e.v
  constructor
  · intro hσ ε hε
    rcases eq_or_ne (a : ℂ) 0 with h0 | h0
    · exact ⟨0, by rw [h0]; simpa using hε⟩
    obtain ⟨k, hk⟩ := powIdentity_1179 e _ a.2 h0
    have hp1 := pStrictBound_7 e.v
    set u : e.K := a * (p : e.K) ^ k with hud
    have huc : (u : ℂ) = a * (p : ℂ) ^ k := by rw [hud]; push_cast; rfl
    have hpk : e.v.ν ((p : ℂ) ^ k) = (p : ℝ) ^ (-k) := by rw [map_zpow₀, e.v.hp.2, inv_zpow']
    have hu1 : e.v.ν (u : ℂ) ≤ 1 := by
      rw [huc, map_mul, hk, hpk, ← zpow_add₀ hpp.ne', add_neg_cancel, zpow_zero]
    have hMapMulIdentity : e.σ u = u := by rw [hud, map_mul, map_zpow₀, hσ, map_natCast]
    have hPowNePowNeZero_4 : (0 : ℝ) < (p : ℝ) ^ k := zpow_pos hpp k
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hPowNePowNeZero_4) (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨q, hq⟩ := powIdentity_653 e n u hu1 hMapMulIdentity
    refine ⟨(q : ℚ) * (p : ℚ) ^ (-k), ?_⟩
    have e1 : (a : ℂ) - (((q : ℚ) * (p : ℚ) ^ (-k) : ℚ) : ℂ) = (p : ℂ) ^ (-k) * ((u : ℂ) - q) := by
      have hinv : (p : ℂ) ^ (-k) * (p : ℂ) ^ k = 1 := by rw [← zpow_add₀ hpc, neg_add_cancel, zpow_zero]
      rw [huc]; push_cast
      linear_combination (-(a : ℂ)) * hinv
    rw [e1, map_mul, map_zpow₀, e.v.hp.2, inv_zpow', neg_neg]
    calc (p : ℝ) ^ k * e.v.ν ((u : ℂ) - q) ≤ (p : ℝ) ^ k * ((p : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_left hq hPowNePowNeZero_4.le
      _ < (p : ℝ) ^ k * (ε / (p : ℝ) ^ k) := mul_lt_mul_of_pos_left hn hPowNePowNeZero_4
      _ = ε := by field_simp
  · intro h
    apply Subtype.ext
    have hx : ∀ ε : ℝ, 0 < ε → e.v.ν (((e.σ a : e.K) : ℂ) - a) < ε := by
      intro ε hε
      obtain ⟨q, hq⟩ := h ε hε
      rw [e.hK.1]
      have e1 : e.v.σ (a : ℂ) - a = e.v.σ ((a : ℂ) - q) + ((q : ℂ) - a) := by
        rw [map_sub, map_ratCast]; ring
      rw [e1]
      refine lt_of_le_of_lt (e.v.sumLeMul _ _) (max_lt ?_ ?_)
      · rw [(e.v.fr _).1]; exact hq
      · rw [← AbsoluteValue.map_neg, neg_sub]; exact hq
    by_contra hNeInProof
    have h0 : ((e.σ a : e.K) : ℂ) - a ≠ 0 := sub_ne_zero.2 hNeInProof
    exact absurd (hx _ (e.v.ν.pos h0)) (lt_irrefl _)

end padicAlgCl_27

section padicAlgCl_37
variable {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p)

theorem sumLeB_8 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v.ν (f i) ≤ B) : v.ν (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (v.sumLeMul _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem evalLeSub_2 (Q : ℂ[X]) (hc : ∀ i, v.ν (Q.coeff i) ≤ 1) {x y : ℂ} (hx : v.ν x ≤ 1) (hy : v.ν y ≤ 1) :
    v.ν (Q.eval x - Q.eval y) ≤ v.ν (x - y) := by
  classical
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply sumLeB_8 v _ _ _ (by positivity)
  intro i _
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left (by positivity) (hc i)).trans (powLeSub_5 v hx hy i)

theorem oneBound_346 (Q : ℂ[X]) (hm : Q.Monic) (hc : ∀ i, v.ν (Q.coeff i) ≤ 1) {r : ℂ} (hr : Q.eval r = 0) :
    v.ν r ≤ 1 := by
  classical
  by_contra h
  push_neg at h
  set d := Q.natDegree
  have hd : d ≠ 0 := by
    intro hd0Impl
    have hc0 : Q.coeff 0 = 1 := by have := hm.coeff_natDegree; rwa [show Q.natDegree = 0 from hd0Impl] at this
    have : Q = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 from hd0Impl), hc0, C_1]
    rw [this, eval_one] at hr; exact one_ne_zero hr
  have hs := hm.as_sum
  have logHeightLeFinrank := congrArg (Polynomial.eval r) hs
  rw [hr, eval_add, eval_pow, eval_X, eval_finset_sum] at logHeightLeFinrank
  simp only [eval_mul, eval_C, eval_pow, eval_X] at logHeightLeFinrank
  have e1 : r ^ d = -∑ i ∈ Finset.range d, Q.coeff i * r ^ i := by linear_combination -logHeightLeFinrank
  have h1 : v.ν (r ^ d) ≤ v.ν r ^ (d - 1) := by
    rw [e1, AbsoluteValue.map_neg]
    apply sumLeB_8 v _ _ _ (by positivity)
    intro i hi
    rw [map_mul, map_pow]
    calc v.ν (Q.coeff i) * v.ν r ^ i ≤ 1 * v.ν r ^ i := by gcongr; exact hc i
      _ ≤ v.ν r ^ (d - 1) := by
        rw [one_mul]; exact pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hi; omega)
  rw [map_pow] at h1
  have h2 : v.ν r ^ (d - 1) < v.ν r ^ d := pow_lt_pow_right₀ h (by omega)
  linarith

theorem isAlgClosedIsLocalRing_6 (e : Loc p) : IsAlgClosed (IsLocalRing.ResidueField e.W) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro P hSubringGtMvPolynomial hPi
  obtain ⟨P', hPadicAlgCl_46, hNatDegreeIdentity_10, hMonicIdentity⟩ :=
    lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective IsLocalRing.residue_surjective P) hSubringGtMvPolynomial
  set toRingHomCodRestrict_2 : e.W →+* ℂ := e.K.subtype.comp e.W.subtype
  set Q := P'.map toRingHomCodRestrict_2
  have isMaximalInProof_12 : Q.Monic := hMonicIdentity.map _
  have hPdeg : 0 < P.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hPi)
  have hNatDegreeEqLeAntisymm : 0 < Q.natDegree := by rw [hMonicIdentity.natDegree_map, hNatDegreeIdentity_10]; exact hPdeg
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q (natDegree_pos_iff_degree_pos.1 hNatDegreeEqLeAntisymm).ne'
  have hc : ∀ i, e.v.ν (Q.coeff i) ≤ 1 := fun i => by
    rw [coeff_map]; exact (iffPadicAlgCl e _).1 (P'.coeff i).2
  have hr1 : e.v.ν r ≤ 1 := oneBound_346 e.v Q isMaximalInProof_12 hc hr
  obtain ⟨ζ, hζ, hlt⟩ := coprimeLtOne e.v e.cp e.w.V e.valuationLePow_2 r hr1
  have hK : ζ ∈ e.K := by
    rcases hζ with h | h
    · rw [h]; exact e.K.zero_mem
    · exact subfieldSubsetClosureMem_3 e h
  have hζ1 : e.v.ν ζ ≤ 1 := by
    rcases hζ with h | h
    · rw [h, map_zero]; exact zero_le_one
    · exact (oneIdentity_283 e.v h).le
  let realInProof_5 : e.W := ⟨⟨ζ, hK⟩, (iffPadicAlgCl e _).2 hζ1⟩
  have hQz : e.v.ν (Q.eval ζ) < 1 := by
    have h3 := evalLeSub_2 e.v Q hc hζ1 hr1
    rw [show Q.eval r = 0 from hr, sub_zero] at h3
    refine lt_of_le_of_lt h3 ?_
    rw [← AbsoluteValue.map_neg, neg_sub]; exact hlt
  have hEvalIdentity_40 : Q.eval ζ = toRingHomCodRestrict_2 (P'.eval realInProof_5) := by
    rw [eval_map, show ζ = toRingHomCodRestrict_2 realInProof_5 from rfl, eval₂_at_apply]
  refine ⟨IsLocalRing.residue _ realInProof_5, ?_⟩
  rw [← hPadicAlgCl_46, eval_map, eval₂_at_apply, IsLocalRing.residue_eq_zero_iff, isLocalRingIff_12]
  rw [hEvalIdentity_40] at hQz
  exact hQz

end padicAlgCl_37

section padicAlgCl_32
variable {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p)

def valuationSubringInProof_103 : ValuationSubring ℂ where
  toSubring := subringInProof_359 v
  mem_or_inv_mem' := fun x => by
    by_cases h : v.ν x ≤ 1
    · exact Or.inl h
    · right
      show v.ν x⁻¹ ≤ 1
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

theorem valuationSubringIff_17 (x : ℂ) : x ∈ valuationSubringInProof_103 v ↔ v.ν x ≤ 1 := Iff.rfl

def matrixValuationSubring_2 : matrixInProof_3.valuationSubringInProof p where
  V := valuationSubringInProof_103 v
  lt := by
    have hm : ((p : ℕ) : valuationSubringInProof_103 v) ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_103 v) := by
      rw [isLocalRingIff_9 v (valuationSubringInProof_103 v) (valuationSubringIff_17 v)]
      show v.ν (p : ℂ) < 1
      rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (pStrictBound_7 v)
    exact (ValuationSubring.valuation_lt_one_iff _ _).1 hm

def subfieldInProof_112 : Subfield ℂ where
  carrier := {x | ∀ ε : ℝ, 0 < ε → ∃ b ∈ Subfield.closure (coprimeInProof_8 p), v.ν (x - b) < ε}
  zero_mem' := fun ε hε => ⟨0, zero_mem _, by simpa using hε⟩
  one_mem' := fun ε hε => ⟨1, one_mem _, by simpa using hε⟩
  add_mem' := fun {x y} hx hy ε hε => by
    obtain ⟨b, hb, h1⟩ := hx ε hε
    obtain ⟨c, hc, h2⟩ := hy ε hε
    refine ⟨b + c, add_mem hb hc, ?_⟩
    rw [show x + y - (b + c) = (x - b) + (y - c) by ring]
    exact lt_of_le_of_lt (v.sumLeMul _ _) (max_lt h1 h2)
  neg_mem' := fun {x} hx ε hε => by
    obtain ⟨b, hb, h1⟩ := hx ε hε
    refine ⟨-b, neg_mem hb, ?_⟩
    rw [show -x - -b = -(x - b) by ring, AbsoluteValue.map_neg]; exact h1
  mul_mem' := fun {x y} hx hy ε hε => by
    set M := max (v.ν x) (v.ν y) + 1
    have hM : 0 < M := by positivity
    have hδ : 0 < min (ε / M) 1 := lt_min (div_pos hε hM) one_pos
    obtain ⟨b, hb, h1⟩ := hx _ hδ
    obtain ⟨c, hc, h2⟩ := hy _ hδ
    refine ⟨b * c, mul_mem hb hc, ?_⟩
    have hc1 : v.ν c ≤ M := by
      have e1 : c = y - (y - c) := by ring
      rw [e1]
      refine (subLeMax_11 v _ _).trans (max_le ?_ ?_)
      · have := le_max_right (v.ν x) (v.ν y); linarith
      · have := min_le_right (ε / M) 1; have := le_max_right (v.ν x) (v.ν y); have := v.ν.nonneg y; linarith
    have hx1 : v.ν x ≤ M := by have := le_max_left (v.ν x) (v.ν y); linarith
    rw [show x * y - b * c = x * (y - c) + (x - b) * c by ring]
    refine lt_of_le_of_lt (v.sumLeMul _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc v.ν x * v.ν (y - c) ≤ M * v.ν (y - c) := by gcongr
        _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 (min_le_left _ _)) hM
        _ = ε := by field_simp
    · rw [map_mul]
      calc v.ν (x - b) * v.ν c ≤ v.ν (x - b) * M := by gcongr
        _ < (ε / M) * M := mul_lt_mul_of_pos_right (lt_of_lt_of_le h1 (min_le_left _ _)) hM
        _ = ε := by field_simp
  inv_mem' := fun x hx ε hε => by
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨0, zero_mem _, by simpa using hε⟩
    have hxp : 0 < v.ν x := v.ν.pos h0
    have hδ : 0 < min (v.ν x) (ε * v.ν x ^ 2) := lt_min hxp (by positivity)
    obtain ⟨c, hc, h1⟩ := hx _ hδ
    have hcx : v.ν c = v.ν x := addIdentityAbsoluteValueEq v (lt_of_lt_of_le h1 (min_le_left _ _))
    have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hcx; exact hxp.ne' hcx.symm
    refine ⟨c⁻¹, inv_mem hc, ?_⟩
    rw [show x⁻¹ - c⁻¹ = (c - x) / (x * c) by field_simp, map_div₀, map_mul, hcx,
      ← AbsoluteValue.map_neg, neg_sub, div_lt_iff₀ (by positivity)]
    calc v.ν (x - c) < ε * v.ν x ^ 2 := lt_of_lt_of_le h1 (min_le_right _ _)
      _ = ε * (v.ν x * v.ν x) := by ring

theorem subfieldMembership_18 {b : ℂ} (hb : b ∈ Subfield.closure (coprimeInProof_8 p)) :
    v.σ b ∈ Subfield.closure (coprimeInProof_8 p) ∧ v.σ.symm b ∈ Subfield.closure (coprimeInProof_8 p) := by
  constructor
  · have : Subfield.closure (coprimeInProof_8 p) ≤ (Subfield.closure (coprimeInProof_8 p)).comap v.σ.toRingHom :=
      Subfield.closure_le.2 fun ζ hζ => by
        obtain ⟨j, hj, hz⟩ := hζ
        exact Subfield.subset_closure ⟨j, hj, by
          show (v.σ ζ) ^ j = 1
          rw [← map_pow, hz, map_one]⟩
    exact this hb
  · have : Subfield.closure (coprimeInProof_8 p) ≤ (Subfield.closure (coprimeInProof_8 p)).comap v.σ.symm.toRingHom :=
      Subfield.closure_le.2 fun ζ hζ => by
        obtain ⟨j, hj, hz⟩ := hζ
        exact Subfield.subset_closure ⟨j, hj, by
          show (v.σ.symm ζ) ^ j = 1
          rw [← map_pow, hz, map_one]⟩
    exact this hb

theorem ringEquivApplySymmApplyEq (y : ℂ) : v.ν (v.σ.symm y) = v.ν y := by
  have := (v.fr (v.σ.symm y)).1
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem subfieldMembership_10 {x : ℂ} (hx : x ∈ subfieldInProof_112 v) : v.σ x ∈ subfieldInProof_112 v ∧ v.σ.symm x ∈ subfieldInProof_112 v := by
  constructor
  · intro ε hε
    obtain ⟨b, hb, h1⟩ := hx ε hε
    exact ⟨v.σ b, (subfieldMembership_18 v hb).1, by rw [← map_sub, (v.fr _).1]; exact h1⟩
  · intro ε hε
    obtain ⟨b, hb, h1⟩ := hx ε hε
    exact ⟨v.σ.symm b, (subfieldMembership_18 v hb).2, by rw [← map_sub, ringEquivApplySymmApplyEq]; exact h1⟩

def subfieldInProof_123 : subfieldInProof_112 v ≃+* subfieldInProof_112 v where
  toFun x := ⟨v.σ x, (subfieldMembership_10 v x.2).1⟩
  invFun x := ⟨v.σ.symm x, (subfieldMembership_10 v x.2).2⟩
  left_inv x := Subtype.ext (v.σ.symm_apply_apply _)
  right_inv x := Subtype.ext (v.σ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul v.σ _ _)
  map_add' x y := Subtype.ext (map_add v.σ _ _)

def locInProof_50 (hvImpl : ToMonoidHomUnderTheory.affineHeightIdeal v) (s : submoduleInProof_7) : Loc p where
  tosubmoduleInProof_7 := s
  v := v
  cp := hvImpl
  w := matrixValuationSubring_2 v
  valuationLePow_2 := fun x => Iff.rfl
  K := subfieldInProof_112 v
  σ := subfieldInProof_123 v
  hK := ⟨fun x => rfl, fun x => Iff.rfl⟩
  ϖ := Units.mk0 (p : subfieldInProof_112 v) (by
    intro h
    have := congrArg (fun z : subfieldInProof_112 v => (z : ℂ)) h
    simp only [Subfield.coe_zero] at this
    exact (primeInProof_28 v).ne_zero (by exact_mod_cast this))
  hϖ := rfl

end padicAlgCl_32

theorem locSubalgebra : SubringCountableCondition := by
  refine ⟨fun p v s hvImpl => ⟨locInProof_50 v hvImpl s, rfl, rfl⟩, fun p e => ?_⟩
  exact ⟨subalgebraInProof_200 e, primeNeZero e, primeNeZero_2 e, liftInProof_32 e, bijectiveInProof_20 e, isAlgClosedIsLocalRing_6 e, subLtOne_46 e,
    fun a => subStrictBound_10 e a⟩

end PureShimura.PadicFrobenius
