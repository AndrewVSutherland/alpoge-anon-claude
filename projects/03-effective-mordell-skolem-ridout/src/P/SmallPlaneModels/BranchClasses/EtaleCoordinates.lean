module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

def depInProof_6 (p : ℕ) {R : Type} [CommRing R] (a b : R) : R :=
  -∑ m ∈ Finset.Ioo 0 p, ((p.choose m / p : ℕ) : R) * a ^ m * b ^ (p - m)

def powerSeriesCoeff (p : ℕ) {k : Type} [Field k] (u : WittVector p k) : k :=
  u.coeff 1 / u.coeff 0 ^ p

def coeffDep (p : ℕ) {R : Type} [CommRing R] (a : WittVector p R) : R[X] :=
  C (a.coeff 1) + depInProof_6 p (X - C (a.coeff 0)) (C (a.coeff 0))

structure LevelSubmoduleMonoLevelData (k A : Type) [CommRing k] [CommRing A] [Algebra k A] where
  level : ℕ → Submodule k A
  mono : Monotone level
  one_mem : (1 : A) ∈ level 0
  mul_mem : ∀ {m n : ℕ} {a b : A}, a ∈ level m → b ∈ level n → a * b ∈ level (m + n)

def submoduleInProof_121 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (F : LevelSubmoduleMonoLevelData k A)
    (n : ℕ) : Submodule k A[X] where
  carrier := {G | ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0)}
  add_mem' {G H} hG hH j :=
    ⟨fun h => by simpa [coeff_add] using Submodule.add_mem _ ((hG j).1 h) ((hH j).1 h),
      fun h => by simp [coeff_add, (hG j).2 h, (hH j).2 h]⟩
  zero_mem' j := ⟨fun _ => by simp, fun _ => by simp⟩
  smul_mem' c G hG j :=
    ⟨fun h => by simpa [coeff_smul] using Submodule.smul_mem _ c ((hG j).1 h),
      fun h => by simp [coeff_smul, (hG j).2 h]⟩

def evalInProof_5 {A : Type} [CommRing A] : List A → A[X] → A
  | [], _ => 0
  | [b], G => G.eval b
  | b :: c :: L, G => evalInProof_5 (c :: L) (G /ₘ (X - C b))

def prodInProof_2 {A : Type} [CommRing A] (L : List A) : A[X] :=
  (L.map fun b => X - C b).prod

structure TranscendentalTranscendentalRegData (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k)
    (x : K) (B : Set k) : Prop where
  transcendental : Transcendental k x
  reg : ∀ G D : k[X], (∀ b ∈ B, D.eval b ≠ 0) → R (aeval x G / aeval x D) = 0
  one : ∀ b ∈ B, R (x - algebraMap k K b)⁻¹ = 1
  high : ∀ b ∈ B, ∀ n : ℕ, 2 ≤ n → R ((x - algebraMap k K b) ^ n)⁻¹ = 0

section Points

variable {ι L : Type} [Field L]

def arithmeticInProof_24 (a : ι → L) (q : ι × ι × ι × ι) : L :=
  (a q.1 - a q.2.1) / (a q.2.2.1 - a q.2.2.2)

def arithmeticInProof_121 (v : AbsoluteValue L ℝ) (a : ι → L) (κ : ℝ) : Set (ι × ι × ι × ι) :=
  {q | q.2.2.1 ≠ q.2.2.2 ∧ v (arithmeticInProof_24 a q) ≤ κ}

variable [DecidableEq ι]

def CardCondition_35 (v : AbsoluteValue L ℝ) (a : ι → L) (κ : ℝ) : Prop :=
  ∀ T : Finset ι, 2 ≤ T.card → ∃ A ⊆ T, A.Nonempty ∧ (T \ A).Nonempty ∧
    ∀ l ∈ A, ∀ l' ∈ T \ A, ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ κ * v (a l - a l')

end Points

section MvPolynomialNumberFieldCondition_3

variable {ι : Type} [DecidableEq ι]

def EtaleCoordinates (Q : Set (ι × ι × ι × ι)) (T : Finset ι) (i j : ι) : Prop :=
  i ≠ j ∧ i ∈ T ∧ j ∈ T ∧ (∀ l ∈ T, (l, i, j, i) ∈ Q) ∧ ∀ l ∉ T, (j, i, l, i) ∈ Q

def OrderDualCondition (Q : Set (ι × ι × ι × ι)) (T A' : Finset ι) (i j : ι) : Prop :=
  ∀ l ∈ A', (∀ l' ∈ T \ A', (j, i, l, l') ∈ Q) ∧ ∀ l' ∉ T, (l', i, l', l) ∈ Q

inductive lamInProof (Q : Set (ι × ι × ι × ι)) : Finset ι → ι → Prop
  | leaf (i : ι) : lamInProof Q {i} i
  | node {T A' : Finset ι} {i j : ι} : A' ⊆ T → i ∉ A' → j ∈ A' → EtaleCoordinates Q T i j →
      OrderDualCondition Q T A' i j → lamInProof Q (T \ A') i → lamInProof Q A' j → lamInProof Q T i

variable {R : Type} [CommRing R]

def arithmeticInProof_53 (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) : R[X] :=
  if l ∈ T then X - C (r (l, i, j, i)) else 1 - C (r (j, i, l, i)) * X

def mvPolynomialWittVector_6 [Fintype ι] (r : ι × ι × ι × ι → R) (T : Finset ι) (i j : ι) : R[X] :=
  ∏ l, arithmeticInProof_53 r T i j l

end MvPolynomialNumberFieldCondition_3

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
