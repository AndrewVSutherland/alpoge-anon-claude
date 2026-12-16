module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring2
public import P.SmallPlaneModels.DifferentialsAndResidues.WithZeroBound

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial
open scoped WithZero
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [submoduleInProof_4 k K] [CharP K p]

open Classical in
def valuationSubringInProof_69 (x n g : K) : valuationSubringInProof k K → K := fun P => if P.1 x ≤ 1 ∧ P.1 n = 1 then 0 else g

theorem valuationSubringIdentity_21 {x : K} (hx : CoeffSubfieldCondition k x) {a b n m : k[X]} (hab : a * n + b * m = 1) {g : K}
    {N : ℕ} (hN : N ≤ 3 * p) (hg : ∀ P : valuationSubringInProof k K, P.1 x ≤ 1 → P.1 (g * aeval x n ^ N * aeval x m ^ p) ≤ 1) :
    valuationSubringInProof_13 k x (valuationSubringInProof_69 x (aeval x n) g) = valuationSubringInProof_13 k x (valuationSubringInProof_10 x (aeval x (a * n) ^ (3 * p) * g)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ = aeval x (a * n) ^ (3 * p) := ⟨_, rfl⟩
  rw [← hψ]
  obtain ⟨α, hα⟩ : ∃ α : valuationSubringInProof k K → K, ∀ P, α P = valuationSubringInProof_69 x (aeval x n) g P - valuationSubringInProof_10 (k := k) x (ψ * g) P + ψ * g - g :=
    ⟨_, fun _ => rfl⟩
  have hab' : aeval x a * aeval x n + aeval x b * aeval x m = 1 := by simpa using congrArg (aeval x) hab
  have hfin : ∀ P : valuationSubringInProof k K, P.1 x ≤ 1 → P.1 (α P) ≤ 1 := by
    intro P hP
    have hgPImpl := hg P hP
    have hn1 := aevalLeOne P hP n
    by_cases hn : P.1 (aeval x n) = 1
    · have h1 : aeval x (a * n) = 1 - aeval x b * aeval x m := by
        rw [map_mul]; exact eq_sub_of_add_eq hab'
      have h3 : ψ = (1 - (aeval x b * aeval x m) ^ p) ^ 3 := by
        rw [hψ, mul_comm 3 p, pow_mul, h1, sub_pow_char, one_pow]
      have e : α P = aeval x (-(b ^ p * (3 - 3 * (b * m) ^ p + (b * m) ^ p * (b * m) ^ p))) *
          (g * aeval x m ^ p) := by
        rw [hα]
        simp only [valuationSubringInProof_69, valuationSubringInProof_10, hP, hn, and_self, ↓reduceIte, map_neg, map_mul, map_sub, map_add, map_pow,
          map_ofNat]
        linear_combination g * h3
      have hGLeM : P.1 (g * aeval x m ^ p) ≤ 1 := by
        simpa only [map_mul, map_pow, hn, one_pow, mul_one] using hgPImpl
      rw [e, map_mul]
      exact mul_le_one' (aevalLeOne P hP _) hGLeM
    · have hlt : P.1 (aeval x n) < 1 := lt_of_le_of_ne hn1 hn
      have hAN : P.1 (aeval x (a * n)) < 1 := by
        rw [map_mul, map_mul]
        calc P.1 (aeval x a) * P.1 (aeval x n) ≤ 1 * P.1 (aeval x n) :=
              mul_le_mul_left (aevalLeOne P hP a) _
          _ < 1 := by rwa [one_mul]
      have hMBound_8 : P.1 (aeval x b * aeval x m) = 1 := by
        have : aeval x b * aeval x m = 1 - aeval x (a * n) := by rw [map_mul]; linear_combination hab'
        rw [this]
        exact Valuation.map_one_sub_of_lt _ hAN
      have hpowImpl : aeval x n ^ (3 * p) = aeval x n ^ (3 * p - N) * aeval x n ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have key : ψ * g * (aeval x b * aeval x m) ^ p =
          aeval x (a ^ (3 * p) * n ^ (3 * p - N) * b ^ p) * (g * aeval x n ^ N * aeval x m ^ p) := by
        simp only [hψ, map_mul, map_pow, mul_pow, hpowImpl]
        ring
      have e : α P = ψ * g := by
        rw [hα]
        simp only [valuationSubringInProof_69, valuationSubringInProof_10, hP, hn, and_false, ↓reduceIte]
        ring
      have hvImpl : P.1 (ψ * g) = P.1 (ψ * g * (aeval x b * aeval x m) ^ p) := by
        rw [map_mul P.1 (ψ * g), map_pow, hMBound_8, one_pow, mul_one]
      rw [e, hvImpl, key, map_mul]
      exact mul_le_one' (aevalLeOne P hP _) hgPImpl
  have hMulEqSubMem_2 : α ∈ AdImpl (supportValuationSubring k x) := by
    intro P
    by_cases hP : P.1 x ≤ 1
    · refine (hfin P hP).trans ?_
      have h := withZeroBound_4 hx P hP
      rwa [oneIdentity_3 hx, map_one] at h
    · have h0 : α P = 0 := by
        rw [hα]
        simp [valuationSubringInProof_69, valuationSubringInProof_10, hP]
      simp [h0]
  have hRootsEqMultiset : α ∈ submoduleValuationSubring k K := ⟨_, hMulEqSubMem_2⟩
  have hi := valuationSubringInProof_48 (k := k) x (ψ * g)
  have hsplit : valuationSubringInProof_69 x (aeval x n) g = (α + valuationSubringInProof_10 (k := k) x (ψ * g) + fun _ => g) - fun _ => ψ * g := by
    funext P
    simp only [Pi.add_apply, Pi.sub_apply, hα]
    ring
  rw [hsplit, valuationSubringIdentity_6 hx (add_mem (add_mem hRootsEqMultiset hi) (smulDefSmulMemMem _)) (smulDefSmulMemMem _),
    valuationSubringIdentity_10 hx (add_mem hRootsEqMultiset hi) (smulDefSmulMemMem _), valuationSubringIdentity_10 hx hRootsEqMultiset hi, valuationSubringEqZero_2 hx hMulEqSubMem_2,
    valuationSubringEqZero hx, valuationSubringEqZero hx]
  ring

end Arithmetic.CurveReduction
