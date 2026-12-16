module
public import P.Framework.PointHyperplaneModels.SL2Representations.GEqMul

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

variable {p : ℕ} [Fact p.Prime]

theorem zModIdentity_198 (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem elimVAddIdentity_3 (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    elimVAdd v (f ^ p ^ i) (g ^ p ^ i) = elimVAdd v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe v => simp [sub_pow_char_pow, mul_pow, zModIdentity_198]

theorem fEqPow {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem polynomialNeZero {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, hn⟩ : ∃ n, maxNatDegree f g = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  by_cases hW : wronskian f g = 0
  · obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := fEqPow hf
    obtain ⟨g₁, rfl⟩ := fEqPow hg
    rw [powEqMul_12] at hD hn
    have hPowBound_73 := right_ne_zero_of_mul hD
    have hlt : maxNatDegree f₁ g₁ < n := by
      have := hp.two_le
      have := Nat.pos_of_ne_zero hPowBound_73
      rw [← hn]
      nlinarith
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, monicInProof_36⟩ :=
      ih _ hlt ((IsCoprime.pow_iff hp.pos hp.pos).1 h) hPowBound_73 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, monicInProof_36⟩
  · exact ⟨0, f, g, by simp, by simp, h, hW⟩

theorem vAddIdentity_9 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : vAdd v (maxNatDegree (f ^ p ^ i) (g ^ p ^ i)) (elimVAdd v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * vAdd v (maxNatDegree f g) (elimVAdd v f g) := by
  rw [powEqMul_12, elimVAddIdentity_3, vAddIdentity_3 fun h0 => hD (valueEqZero_142 h h0)]

theorem powLeMul_25 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * maxNatDegree f g + 1) * matrixIdentityOnePoint (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hp := (Fact.out : p.Prime)
  have hD : maxNatDegree f g ≠ 0 := by
    intro h0
    apply hW
    have hf := natDegreeBound_3 f g
    have hg := natDegreeBound_2 f g
    rw [h0, Nat.le_zero] at hf hg
    simp [wronskian, derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg]
  have nhdsInProof := vAddLeCard hW N
  rw [minIdentity_2 a N h.pow (by rw [powEqMul_12]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)]
  simp_rw [vAddIdentity_9 h hD i, powEqMul_12]
  rw [h3] at nhdsInProof
  set D := maxNatDegree f g
  have key : ∀ x ∈ N, (2 * (D : ℤ) + 1) * min (a : ℤ) (2 * ↑(p ^ i * vAdd x D (elimVAdd x f g)) - a)
      ≤ a + 2 * D * ↑(p ^ i * vAdd x D (elimVAdd x f g)) := by
    intro x _
    generalize ((p ^ i * vAdd x D (elimVAdd x f g) : ℕ) : ℤ) = y
    have : (0 : ℤ) ≤ D := Nat.cast_nonneg _
    rcases min_cases (a : ℤ) (2 * y - a) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hsum
  have hS : (∑ x ∈ N, ((p ^ i * vAdd x D (elimVAdd x f g) : ℕ) : ℤ)) ≤ p ^ i * (2 * D + 1) := by
    have : ∑ x ∈ N, p ^ i * vAdd x D (elimVAdd x f g) ≤ p ^ i * (2 * D + 1) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have hD2Impl := mul_le_mul_of_nonneg_left hS (show (0 : ℤ) ≤ 2 * D by positivity)
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum hD2Impl ⊢
  linarith

theorem valueNonpos_24 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) {v : OnePoint k} (hvImpl : v ∈ N)
    (ho : vAdd v (maxNatDegree f g) (elimVAdd v f g) = 0) : matrixIdentityOnePoint (fun _ => a) N f g ≤ 0 := by
  classical
  rw [minIdentity_2 a N h hD, ← Finset.add_sum_erase N _ hvImpl, ho]
  have hle : ∀ w ∈ N.erase v, min (a : ℤ) (2 * vAdd w (maxNatDegree f g) (elimVAdd w f g) - a) ≤ maxNatDegree f g := by
    intro w _
    have := vAddBound h hD w
    omega
  have := Finset.sum_le_card_nsmul _ _ _ hle
  rw [Finset.card_erase_of_mem hvImpl, h3] at this
  simp at this
  omega

theorem powEqN {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    maxNatDegree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd' dvd_rfl (dvd_mul_right f _)
  rw [maxNatDegree, natDegree_mul hu.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_eq_zero_of_isUnit hu,
    natDegree_X_pow]
  simp

theorem powLeMin_2 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    matrixIdentityOnePoint (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have hD := powEqN h
  have := cardBound_92 a N h (by rw [hD]; exact hn)
  rw [hD, h3] at this
  push_cast at this
  omega

theorem mulEqPow_11 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * matrixIdentityOnePoint (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  have hp := (Fact.out : p.Prime)
  by_cases hD : maxNatDegree f g = 0
  · have := cardBound_52 a N h hD
    rw [h3] at this
    left
    push_cast at this
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, monicInProof_36⟩ := polynomialNeZero h hD
  have hFactorialIdentity : maxNatDegree f₀ g₀ ≠ 0 := by
    rw [powEqMul_12] at hD
    exact right_ne_zero_of_mul hD
  have hb := powLeMul_25 a h3 h₀ monicInProof_36 i
  by_cases h1 : maxNatDegree f₀ g₀ = 1
  · by_cases hz : ∃ v ∈ N, vAdd v (maxNatDegree f₀ g₀) (elimVAdd v f₀ g₀) = 0
    · obtain ⟨v, hvImpl, ho⟩ := hz
      have := valueNonpos_24 a h3 h hD hvImpl (by rw [vAddIdentity_9 h₀ hFactorialIdentity, ho, mul_zero])
      left
      omega
    · push Not at hz
      obtain rfl := gEqMul_2 h1 h3 fun v hvImpl => h1 ▸ hz v hvImpl
      rw [mul_pow] at h ⊢
      have := powLeMin_2 a h3 (pow_ne_zero i hp.ne_zero) h
      by_cases hw : 2 * p ^ i < 3 * a ∧ 3 * a < 4 * p ^ i
      · exact Or.inr ⟨i, rfl, hw⟩
      · left
        generalize p ^ i = q at *
        omega
  · left
    have h2 : (2 : ℤ) ≤ maxNatDegree f₀ g₀ := by omega
    rcases le_or_gt 0 (matrixIdentityOnePoint (fun _ => a) N (f₀ ^ p ^ i) (g₀ ^ p ^ i)) with hg | hg <;> nlinarith

theorem powEqCard_3 (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    matrixIdentityOnePoint (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hD : maxNatDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [maxNatDegree]
  have ho : ∀ v : OnePoint (ZMod p), vAdd v (p ^ e) (elimVAdd v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [elimVAddEqMul, vAddEqMultiplicity, mul_one, ← zModIdentity_198 v e, ← sub_pow_char_pow,
        rootMultiplicity_X_sub_C_pow]
  rw [minIdentity_2 a N isCoprime_one_left (by rw [hD]; exact hq), hD]
  simp [ho]

theorem onePointEqId (e : ℕ) : onePoint_4 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [onePoint_4, maxNatDegree, matrixIdentity_3, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [onePoint_4, matrixIdentity_3, ZMod.pow_card_pow]

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
