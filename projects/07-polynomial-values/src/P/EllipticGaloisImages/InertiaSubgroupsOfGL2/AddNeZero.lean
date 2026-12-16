module
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.XEqMatrix

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem RedAlgebraMapMapAlgebraMapOnFunData.addNeZero_4 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R) (hp : p ≠ 2)
    {a : ZMod p} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ≠ 0) (hJImpl : J.trace = 0) (hJ₀ : J ≠ 0)
    (ht : (a • 1 + J).det = t) {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (periodPair_3 τ).lattice, α * ω ∈ (periodPair_3 τ).lattice) → ∃ n : ℤ, α = n) :
    R (a • 1 + J) τ τ ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have hJ' : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at hJImpl
    linear_combination hJImpl
  refine hR.ne_zero _ τ τ ht fun X hX hM => ?_
  obtain ⟨n, rfl⟩ := xEqMatrix_3 hτ hX
  have hmapImpl : (n • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) = (n : ZMod p) • 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hn : (n : ZMod p) = 0 := by
    unfold SupportedCondition at hM
    rw [hmapImpl] at hM
    rcases hM with h | ⟨k, hk⟩
    · rw [smul_mul, one_mul, trace_smul, trace_fin_two, adjugate_fin_two] at h
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one] at h
      rw [hJ'] at h
      have h'' : (n : ZMod p) * (2 * a) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h'').resolve_right (mul_ne_zero h2 ha)
    · have mulIdentity_22 := congrFun (congrFun hk 0) 0
      have hPermIdentity := congrFun (congrFun hk 0) 1
      have subNeZero := congrFun (congrFun hk 1) 0
      have e11 := congrFun (congrFun hk 1) 1
      simp [hJ'] at mulIdentity_22 hPermIdentity subNeZero e11
      by_cases hk0Impl : k = 0
      · simpa [hk0Impl] using mulIdentity_22
      · exfalso
        apply hJ₀
        have h0 : J 0 0 = 0 := by
          have : k * (2 * J 0 0) = 0 := by linear_combination e11 - mulIdentity_22
          exact ((mul_eq_zero.mp this).resolve_left hk0Impl |> mul_eq_zero.mp).resolve_left h2
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
  exact ⟨k, 1, by rw [hk]; rfl⟩

end Corollaries
