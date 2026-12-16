module

public import P.Framework.TensorValuations.LabelSpaceGeometry.LoadBox

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

namespace AddSelfDivTwoLeEdivOfMulLeTheory

variable {g κ h s : ℕ}

def toFunInvFun (e : MeasureProdCondition g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def algebraMapIdentity (e : mvPolynomialMatrix κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def framePre (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem framePreIffMul {p : ℤ × ℤ} :
    p ∈ framePre κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ :=
  mem_Icc

theorem distLeMul_40 {p q : ℤ × ℤ} (hp : p ∈ framePre κ) (hq : q ∈ framePre κ) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) ≤ 4 * κ := by
  rw [framePreIffMul] at hp hq
  exact (distLeM (m := 4 * κ) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans_eq
    (by simp)

theorem framePreMembership (e : mvPolynomialMatrix κ) : algebraMapIdentity e ∈ framePre κ := by
  obtain ⟨i, c, j⟩ := e
  have := j.isLt
  rw [framePreIffMul]
  simp only [algebraMapIdentity]
  split_ifs <;> omega

theorem distIdentity_46 (i : Fin 2) (j : Fin κ) :
    dist (surjectiveIffValuation (algebraMapIdentity (i, true, j))) (surjectiveIffValuation (algebraMapIdentity (i, false, j))) = κ := by
  have := j.isLt
  refine distEqM ?_ ?_ <;> simp only [algebraMapIdentity, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> rw [abs_eq (by positivity)] <;> omega

theorem boxMemFramePre (hs : s < h) (e : MeasureProdCondition (κ * h)) : box h s (toFunInvFun e) ∈ framePre κ := by
  obtain ⟨i, a, b⟩ := e
  have ha : ((a : ℕ) : ℤ) ≤ κ * h := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : ((b : ℕ) : ℤ) + 1 ≤ κ * h := by exact_mod_cast b.isLt
  have a0 := Int.natCast_nonneg (a : ℕ)
  have b0Impl := Int.natCast_nonneg (b : ℕ)
  have lo : ∀ t : ℤ, -(4 * (κ * h : ℤ)) ≤ t → -(2 * κ : ℤ) ≤ evalEqUniv h s t := fun t ht =>
    mBound_11 (by omega) (by linarith)
  have hi : ∀ t : ℤ, t ≤ 4 * (κ * h : ℤ) → evalEqUniv h s t ≤ 2 * κ := fun t ht =>
    mBound_6 hs (by linarith)
  rw [framePreIffMul]
  simp only [box, toFunInvFun]
  split_ifs <;>
    exact ⟨⟨lo _ (by linarith), lo _ (by linarith)⟩, hi _ (by linarith), hi _ (by linarith)⟩

theorem addOneMulAbsLe (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |evalEqUniv h s t - m| ≤ 1 := by
  have := mBound_11 (s := s) (by omega) h₁
  have := mBound_6 hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem distLeOne_2 (hs : s < h) (e : mvPolynomialMatrix (κ * h)) :
    dist (surjectiveIffValuation (box h s (toFunInvFun (lastInProof e)))) (surjectiveIffValuation (algebraMapIdentity (existsTop e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq : ((j.divNat : ℕ) : ℤ) * h ≤ (j : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (j : ℕ) h
  have hr : ((j : ℕ) : ℤ) + 1 ≤ (j.divNat : ℕ) * h + h := by
    exact_mod_cast Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  refine (distLeM (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp only [box, toFunInvFun, lastInProof, algebraMapIdentity, existsTop, Fin.val_last, Fin.val_zero, ↓reduceIte,
      Bool.false_eq_true] <;> (try split_ifs) <;> apply addOneMulAbsLe hs <;> push_cast <;>
    linarith

end AddSelfDivTwoLeEdivOfMulLeTheory

end GridTensorNetworks

end ArithmeticProofFramework
