module
public import P.ExplicitAbcCorollaries.PrimrecConstants.NcardConditionFibCondition
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

namespace PrimeFibCondition_2

open Polynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev zMod_214 : (ZMod p)[X] := X ^ 2 - X - 1

abbrev AdjoinRootZModCarrier : Type := AdjoinRoot (zMod_214 p)

lemma zModIdentity_286 : (zMod_214 p).natDegree = 2 := by
  unfold zMod_214
  compute_degree!

lemma zModIdentity_256 : (zMod_214 p).degree = 2 := by
  unfold zMod_214
  compute_degree!

lemma adjoinRootIdentity_4 : (AdjoinRoot.root (zMod_214 p)) ^ 2 = AdjoinRoot.root (zMod_214 p) + 1 := by
  have h := AdjoinRoot.eval₂_root (zMod_214 p)
  simp only [zMod_214, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma adjoinRootEqFib (n : ℕ) : (AdjoinRoot.root (zMod_214 p)) ^ (n + 1) =
    (Nat.fib (n + 1) : AdjoinRootZModCarrier p) * AdjoinRoot.root (zMod_214 p) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n + 1) : AdjoinRootZModCarrier p) * adjoinRootIdentity_4 p

lemma aIdentity_195 (a b : ZMod p)
    (h : AdjoinRoot.of (zMod_214 p) a * AdjoinRoot.root (zMod_214 p) +
      AdjoinRoot.of (zMod_214 p) b = 0) : a = 0 ∧ b = 0 := by
  have hmkImpl : AdjoinRoot.mk (zMod_214 p) (C a * X + C b) = 0 := by
    simpa [AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at hmkImpl
  have hq : C a * X + C b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt hmkImpl ?_
    rw [zModIdentity_256]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have h0 := congrArg (coeff · 0) hq
  have h1 := congrArg (coeff · 1) hq
  simp at h0 h1
  exact ⟨h1, h0⟩

instance : Nontrivial (AdjoinRootZModCarrier p) :=
  AdjoinRoot.nontrivial _ (by rw [zModIdentity_256]; decide)

instance : CharP (AdjoinRootZModCarrier p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRootZModCarrier p)).injective p

lemma adjoinRootIdentity_12 (hp2 : p ≠ 2) :
    2 * (AdjoinRoot.root (zMod_214 p)) ^ p =
      1 + 5 ^ (p / 2) * (2 * AdjoinRoot.root (zMod_214 p) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk : p = 2 * (p / 2) + 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hs : (2 * AdjoinRoot.root (zMod_214 p) - 1) ^ 2 = 5 := by
    linear_combination 4 * adjoinRootIdentity_4 p
  have hspImpl : (2 * AdjoinRoot.root (zMod_214 p) - 1) ^ p =
      5 ^ (p / 2) * (2 * AdjoinRoot.root (zMod_214 p) - 1) := by
    rw [(congrArg _ hpk : _ ^ p = _ ^ (2 * (p / 2) + 1)), pow_succ, pow_mul, hs]
  have h2 : (2 : AdjoinRootZModCarrier p) ^ p = 2 := by
    have h := congrArg (AdjoinRoot.of (zMod_214 p)) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have isIntegralInProof_184 := add_pow_char (1 : AdjoinRootZModCarrier p) (2 * AdjoinRoot.root (zMod_214 p) - 1) p
  rw [one_pow, hspImpl, show (1 : AdjoinRootZModCarrier p) + (2 * AdjoinRoot.root (zMod_214 p) - 1) =
    2 * AdjoinRoot.root (zMod_214 p) by ring, mul_pow, h2] at isIntegralInProof_184
  exact isIntegralInProof_184

end PrimeFibCondition_2

open PrimeFibCondition_2 in
theorem twoLeAIdentity : PrimeFibCondition_2 := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hAevalIdentity_39 := adjoinRootEqFib p q
  rw [← hq] at hAevalIdentity_39
  have hlinImpl := aIdentity_195 p (2 * Nat.fib p - 2 * 5 ^ (p / 2))
    (2 * Nat.fib q - 1 + 5 ^ (p / 2)) (by
      simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one]
      linear_combination adjoinRootIdentity_12 p hp2 - 2 * hAevalIdentity_39)
  have hRootNeValuation : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hA : (Nat.fib p : ZMod p) = 5 ^ (p / 2) :=
    mul_left_cancel₀ hRootNeValuation (by linear_combination hlinImpl.1)
  refine ⟨hA, ?_⟩
  have hSLeUniv : Nat.fib (p + 1) = Nat.fib q + Nat.fib p := by
    rw [hq, Nat.fib_add_two]
  rw [hSLeUniv, Nat.cast_add]
  linear_combination 2 * hA + hlinImpl.2

end Arithmetic.IntegerAbcCorollaries
