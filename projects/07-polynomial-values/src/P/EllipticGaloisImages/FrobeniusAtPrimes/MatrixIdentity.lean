module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma mulEqMatrix_4 {l : ℕ} (hl : l.Prime) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det = l) : ∃ (δ : SL(2, ℤ)) (B : Option (Fin l)), δ.1 * M = matrixInProof_134 l B := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, M = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  rw [Matrix.det_fin_two_of] at hM
  obtain ⟨a₀, ha⟩ := Int.gcd_dvd_left a c
  obtain ⟨c₀, hc⟩ := Int.gcd_dvd_right a c
  have hrootsInProof_8 := Int.gcd_eq_gcd_ab a c
  set g := Int.gcd a c with hg
  set x := Int.gcdA a c
  set y := Int.gcdB a c
  have hAlgebraMapNeZero : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hg0 : (g : ℤ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha hc
    rw [ha, hc] at hM
    exact hAlgebraMapNeZero (by linarith)
  have hunit : x * a₀ + y * c₀ = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    nth_rewrite 2 [hrootsInProof_8]
    rw [ha, hc]
    ring
  have hs : (g : ℤ) * (a₀ * d - b * c₀) = l := by
    rw [← hM, ha, hc]
    ring
  have hgl : g ∣ l := by
    have : (g : ℤ) ∣ (l : ℤ) := ⟨_, hs.symm⟩
    exact_mod_cast this
  let δ₀ : SL(2, ℤ) := ⟨!![x, y; -c₀, a₀], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hδ₀ : δ₀.1 * !![a, b; c, d] = !![(g : ℤ), x * b + y * d; 0, a₀ * d - b * c₀] := by
    have h00Impl : x * a + y * c = g := by linear_combination -hrootsInProof_8
    have h10Impl : -c₀ * a + a₀ * c = 0 := by linear_combination (-c₀) * ha + a₀ * hc
    have h11Impl : -c₀ * b + a₀ * d = a₀ * d - b * c₀ := by ring
    rw [show δ₀.1 = !![x, y; -c₀, a₀] from rfl, Matrix.mul_fin_two, h00Impl, h10Impl, h11Impl]
  rcases hl.eq_one_or_self_of_dvd g hgl with h1 | h1
  ·
    have hslImpl : a₀ * d - b * c₀ = l := by rw [h1] at hs; simpa using hs
    set t := x * b + y * d
    have hLogEqMulPos : (0 : ℤ) < l := by exact_mod_cast hl.pos
    have ht0Impl : 0 ≤ t % l := Int.emod_nonneg t hAlgebraMapNeZero
    have htlImpl : t % l < l := Int.emod_lt_of_pos t hLogEqMulPos
    let T : SL(2, ℤ) := ⟨!![1, -(t / l); 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    refine ⟨T * δ₀, some ⟨(t % l).toNat, by omega⟩, ?_⟩
    rw [show (T * δ₀).1 = T.1 * δ₀.1 from rfl, Matrix.mul_assoc, hδ₀, h1, hslImpl]
    have hmodImpl : t % l = t - l * (t / l) := Int.emod_def t l
    have hcomm : (l : ℤ) * (t / l) = t / l * l := mul_comm _ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, matrixInProof_134, Matrix.mul_apply, Fin.sum_univ_two]
    omega
  ·
    have hslImpl : a₀ * d - b * c₀ = 1 := by
      rw [h1] at hs
      exact mul_left_cancel₀ hAlgebraMapNeZero (by rw [hs, mul_one])
    set t := x * b + y * d
    let T : SL(2, ℤ) := ⟨!![1, -t; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    refine ⟨T * δ₀, none, ?_⟩
    rw [show (T * δ₀).1 = T.1 * δ₀.1 from rfl, Matrix.mul_assoc, hδ₀, h1, hslImpl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, matrixInProof_134, Matrix.mul_apply, Fin.sum_univ_two]

theorem matrixIdentity_341 {l : ℕ} (hl : l.Prime) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) : ∃ (γ : SL(2, ℤ)) (b : Option (Fin l)), A = γ.1 * matrixInProof_134 l b := by
  obtain ⟨δ, b, h⟩ := mulEqMatrix_4 hl A hA
  refine ⟨δ⁻¹, b, ?_⟩
  have hδ : (δ⁻¹ : SL(2, ℤ)).1 * δ.1 = 1 := congrArg Subtype.val (inv_mul_cancel δ)
  rw [← h, ← Matrix.mul_assoc, hδ, Matrix.one_mul]

end Corollaries
