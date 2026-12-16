module
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable (n k m : ℕ) (a c : ℤ)

def zMod_170 (g : Fin (n + 1) → ZMod m) : ℕ → ZMod m
  | 0 => (c : ZMod m) * g (Fin.last n)
  | d + 1 => g ⟨n - (d + 1), by omega⟩ + (a : ZMod m) * zMod_170 g d

def triImpl (g : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if (j : ℕ) ≤ k ∨ (j : ℕ) = n then g j else zMod_170 n m a c g (n - j)

def zMod_154 (e : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if h : (j : ℕ) ≤ k ∨ (j : ℕ) = n then e j else
    e j - (a : ZMod m) * (if (j : ℕ) + 1 = n then (c : ZMod m) * e (Fin.last n) else
      e ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

variable {n k m a c}

theorem zModIdentity_223 (g : Fin (n + 1) → ZMod m) {j : ℕ} (hj : j < n) :
    zMod_170 n m a c g (n - j) = g ⟨j, by omega⟩ + (a : ZMod m) * zMod_170 n m a c g (n - j - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
  rw [hd, zMod_170, show d + 1 - 1 = d by omega]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem zModIdentity_308 (g h : Fin (n + 1) → ZMod m) (d : ℕ) :
    zMod_170 n m a c (g + h) d = zMod_170 n m a c g d + zMod_170 n m a c h d := by
  induction d with
  | zero => simp [zMod_170, mul_add]
  | succ d ih => simp only [zMod_170, Pi.add_apply, ih]; ring

theorem zModEqZero_21 (d : ℕ) : zMod_170 n m a c 0 d = 0 := by
  induction d with
  | zero => simp [zMod_170]
  | succ d ih => simp [zMod_170, ih]

theorem zModEqG (g : Fin (n + 1) → ZMod m) : zMod_154 n k m a c (triImpl n k m a c g) = g := by
  funext j
  have hjl := j.isLt
  by_cases h : (j : ℕ) ≤ k ∨ (j : ℕ) = n
  · simp [zMod_154, triImpl, h]
  · have hjn : (j : ℕ) < n := by omega
    have hlast : triImpl n k m a c g (Fin.last n) = g (Fin.last n) := by simp [triImpl]
    simp only [zMod_154, h, dite_false, hlast]
    simp only [triImpl, h, if_false]
    rw [zModIdentity_223 g hjn]
    by_cases h1 : (j : ℕ) + 1 = n
    · rw [if_pos h1, show n - (j : ℕ) - 1 = 0 by omega, zMod_170]
      simp
    · rw [if_neg h1]
      have h2 : ¬ ((j : ℕ) + 1 ≤ k ∨ (j : ℕ) + 1 = n) := by omega
      simp only [h2, if_false, show n - ((j : ℕ) + 1) = n - (j : ℕ) - 1 by omega]
      simp

def zMod_253 : (Fin (n + 1) → ZMod m) →+ (Fin (n + 1) → ZMod m) where
  toFun := triImpl n k m a c
  map_zero' := by funext j; simp [triImpl, zModEqZero_21]
  map_add' g h := by funext j; simp only [triImpl, Pi.add_apply]; split_ifs <;> simp [zModIdentity_308]

theorem surjectiveTri [NeZero m] : Function.Surjective (triImpl n k m a c) :=
  Finite.injective_iff_surjective.mp (Function.LeftInverse.injective (zModEqG (k := k) (a := a) (c := c)))

theorem triGt [NeZero m] {G : MixedSampleSpace → (Fin (n + 1) → ZMod m)} (hG : IsUniformLocal G) :
    IsUniformLocal (fun ω => triImpl n k m a c (G ω)) :=
  IsUniformLocal.comp hG (cardEqFintypeCardCardSubtype (zMod_253 (n := n) (k := k) (m := m) (a := a) (c := c)) surjectiveTri)

theorem zModIdentity_191 (g : Fin (n + 1) → ZMod m) (ℓ H : ℕ → ℤ)
    (htop : g (Fin.last n) = (H n : ZMod m))
    (hg : ∀ i (hi : i < n), k < i → g ⟨i, by omega⟩ = (ℓ i : ZMod m))
    (hH : ∀ j, k < j → j < n → H j = ℓ j + a * (if j + 1 = n then c * H n else H (j + 1)))
    {j : ℕ} (hkj : k < j) (hjn : j < n) : zMod_170 n m a c g (n - j) = (H j : ZMod m) := by
  have key : ∀ t j, j + t + 1 = n → k < j → zMod_170 n m a c g (n - j) = (H j : ZMod m) := by
    intro t
    induction t with
    | zero =>
      intro j hj hkj
      rw [zModIdentity_223 g (by omega), hg j (by omega) hkj, show n - j - 1 = 0 by omega, zMod_170, htop,
        hH j hkj (by omega), if_pos (by omega)]
      push_cast
      ring
    | succ t ih =>
      intro j hj hkj
      rw [zModIdentity_223 g (by omega), hg j (by omega) hkj, show n - j - 1 = n - (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), hH j hkj (by omega), if_neg (by omega)]
      push_cast
      ring
  exact key (n - j - 1) j (by omega) hkj

theorem sumBound_3 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, eventProbability (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC h => ?_)
      (add_le_add le_rfl ih)
    obtain ⟨i, hi, hA⟩ := h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hB hA
    · exact hC ⟨i, hi, hA⟩
end ZeroFreeHalfPlane
