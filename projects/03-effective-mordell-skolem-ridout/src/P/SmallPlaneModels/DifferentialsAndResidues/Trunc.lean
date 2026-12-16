module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction

abbrev TruncatedWittVectorCarrier (p : ℕ) (R : Type*) : Type _ := TruncatedWittVector p 2 R

def depInProof_6 (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  -∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : R)

section Carry
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem depEqPow_4 [Fact p.Prime] (a b : R) : (p : R) * depInProof_6 p a b = a ^ p + b ^ p - (a + b) ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) a b, depInProof_6]
  ring

theorem depIdentity_10 (f : R →+* S) (a b : R) : f (depInProof_6 p a b) = depInProof_6 p (f a) (f b) := by
  simp [depInProof_6, map_sum]

theorem depIdentity_97 (a b : R) : depInProof_6 p a b = depInProof_6 p b a := by
  unfold depInProof_6
  congr 1
  refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioo] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
    ring

@[simp] theorem depEqZero_9 (a : R) : depInProof_6 p 0 a = 0 := by
  rw [depInProof_6, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow hi.1.ne', zero_mul, zero_mul]

@[simp] theorem depEqZero_13 (a : R) : depInProof_6 p a 0 = 0 := by
  rw [depInProof_6, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow (Nat.sub_pos_of_lt hi.2).ne', mul_zero, zero_mul]

end Carry

namespace TruncatedWittVectorCarrier
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def bombieriLangHeightsAbcStatement (a b : R) : TruncatedWittVectorCarrier p R := TruncatedWittVector.mk p ![a, b]

def trunc : WittVector p R →+* TruncatedWittVectorCarrier p R := WittVector.truncate 2

def toFunCoeff : TruncatedWittVectorCarrier p R →+* R where
  toFun u := u.coeff 0
  map_one' := by
    show (1 : TruncatedWittVectorCarrier p R).coeff 0 = 1
    rw [← map_one (WittVector.truncate (p := p) (R := R) 2), WittVector.coeff_truncate]
    simp
  map_mul' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x * WittVector.truncate 2 y).coeff 0 = _
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.mul_coeff_zero x y
  map_zero' := TruncatedWittVector.coeff_zero p 2 R 0
  map_add' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x + WittVector.truncate 2 y).coeff 0 = _
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.add_coeff_zero x y

def coeffInProof_5 (u : TruncatedWittVectorCarrier p R) : R := u.coeff 1

def truncateSurjective (a : R) : TruncatedWittVectorCarrier p R := bombieriLangHeightsAbcStatement 0 a

def lamWittVector (a : R) : TruncatedWittVectorCarrier p R := bombieriLangHeightsAbcStatement a 0

private theorem coeffIdentity_361 (u : TruncatedWittVectorCarrier p R) : toFunCoeff u = u.coeff 0 := rfl

@[simp] theorem aIdentity_59 (a b : R) : toFunCoeff (bombieriLangHeightsAbcStatement a b : TruncatedWittVectorCarrier p R) = a := by
  rw [coeffIdentity_361, bombieriLangHeightsAbcStatement, TruncatedWittVector.coeff_mk]
  rfl

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem coeffEqB (a b : R) : coeffInProof_5 (bombieriLangHeightsAbcStatement a b : TruncatedWittVectorCarrier p R) = b := by
  rw [coeffInProof_5, bombieriLangHeightsAbcStatement, TruncatedWittVector.coeff_mk]
  rfl

@[simp] theorem valueEqZero_889 (a : R) : toFunCoeff (truncateSurjective a : TruncatedWittVectorCarrier p R) = 0 := aIdentity_59 _ _

omit [Fact p.Prime] in
@[simp] theorem coeffEqA_3 (a : R) : coeffInProof_5 (truncateSurjective a : TruncatedWittVectorCarrier p R) = a := coeffEqB _ _

@[simp] theorem aIdentity_47 (a : R) : toFunCoeff (lamWittVector a : TruncatedWittVectorCarrier p R) = a := aIdentity_59 _ _

omit [Fact p.Prime] in
@[simp] theorem coeffEqZero_28 (a : R) : coeffInProof_5 (lamWittVector a : TruncatedWittVectorCarrier p R) = 0 := coeffEqB _ _

@[simp] theorem truncEqCoeff_2 (w : WittVector p R) : toFunCoeff (trunc w) = w.coeff 0 := by
  rw [coeffIdentity_361, trunc, WittVector.coeff_truncate]
  rfl

@[simp] theorem coeffIdentity_165 (w : WittVector p R) : coeffInProof_5 (trunc w) = w.coeff 1 := by
  rw [coeffInProof_5, trunc, WittVector.coeff_truncate]
  rfl

theorem uEqV {u v : TruncatedWittVectorCarrier p R} (h₀ : toFunCoeff u = toFunCoeff v) (h₁ : coeffInProof_5 u = coeffInProof_5 v) : u = v := by
  rw [coeffIdentity_361, coeffIdentity_361] at h₀
  ext i
  fin_cases i
  exacts [h₀, h₁]

@[simp] theorem coeffEqZero_9 : coeffInProof_5 (0 : TruncatedWittVectorCarrier p R) = 0 :=
  TruncatedWittVector.coeff_zero p 2 R 1

@[simp] theorem coeffEqZero_44 : coeffInProof_5 (1 : TruncatedWittVectorCarrier p R) = 0 := by
  rw [← map_one (trunc (p := p) (R := R)), coeffIdentity_165]
  exact WittVector.one_coeff_eq_of_pos (p := p) (R := R) 1 one_pos

private theorem wittVectorEqCoeff_42 {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = p * w.coeff 1 + w.coeff 0 ^ p := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_one]

private theorem coeffIdentity_232 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + depInProof_6 p (x.coeff 0) (y.coeff 0) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_add (WittVector.ghostComponent 1) x y
  rw [wittVectorEqCoeff_42, wittVectorEqCoeff_42, wittVectorEqCoeff_42, WittVector.add_coeff_zero] at h
  rw [mul_add, depEqPow_4]
  linear_combination h

private theorem coeffIdentity_242 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_mul (WittVector.ghostComponent 1) x y
  rw [wittVectorEqCoeff_42, wittVectorEqCoeff_42, wittVectorEqCoeff_42, WittVector.mul_coeff_zero] at h
  linear_combination h

private theorem wittVectorIdentity_32 (x y : WittVector p R) :
    ∃ (f : MvPolynomial (Fin 2 × ℕ) ℤ →+* R) (x' y' : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),
      WittVector.map f x' = x ∧ WittVector.map f y' = y := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun q => (![x, y] q.1).coeff q.2,
    WittVector.mk p fun n => MvPolynomial.X (0, n), WittVector.mk p fun n => MvPolynomial.X (1, n), ?_, ?_⟩ <;>
  · ext n
    simp [WittVector.map_coeff]

private theorem coeffIdentity_327 (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + depInProof_6 p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := wittVectorIdentity_32 x y
  rw [← map_add (WittVector.map f) x y, WittVector.map_coeff, coeffIdentity_232]
  simp only [WittVector.map_coeff, map_add, depIdentity_10]

private theorem coeffIdentity_265 (x y : WittVector p R) : (x * y).coeff 1 =
    x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := wittVectorIdentity_32 x y
  rw [← map_mul (WittVector.map f) x y, WittVector.map_coeff, coeffIdentity_242]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast]

theorem coeffIdentity_50 (u v : TruncatedWittVectorCarrier p R) :
    coeffInProof_5 (u + v) = coeffInProof_5 u + coeffInProof_5 v + depInProof_6 p (toFunCoeff u) (toFunCoeff v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_add]
  simp only [coeffIdentity_165, truncEqCoeff_2, coeffIdentity_327]

theorem coeffIdentity_111 (u v : TruncatedWittVectorCarrier p R) : coeffInProof_5 (u * v) =
    toFunCoeff u ^ p * coeffInProof_5 v + toFunCoeff v ^ p * coeffInProof_5 u + p * (coeffInProof_5 u * coeffInProof_5 v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_mul]
  simp only [coeffIdentity_165, truncEqCoeff_2, coeffIdentity_265]

theorem coeffIdentity_48 [CharP R p] (u v : TruncatedWittVectorCarrier p R) :
    coeffInProof_5 (u * v) = toFunCoeff u ^ p * coeffInProof_5 v + toFunCoeff v ^ p * coeffInProof_5 u := by
  simp [coeffIdentity_111]

end TruncatedWittVectorCarrier
end Arithmetic.CurveReduction
