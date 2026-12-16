module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LtNegOfLtNegSub

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def subInProof (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := piSubspace fun i : Fin n => s (N - i)

theorem primeLePow {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (subInProof s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).analyticAtIdentity := iffEquivIdentity _ x

theorem supportMonomialLe {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    subInProof s n N ≤ subInProof s' n N' := subTopUniqueLe fun i => h i

theorem addBound_64 {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : subInProof s n (N + 1) ≤ subInProof s n N :=
  supportMonomialLe fun _ => hs (by omega)

theorem mulIdentity_300 (z : M.F) (R : ℕ) : mulEqPrime z R = subInProof (mulEqDiagonal z) (2 * R) R := by
  simp [mulEqPrime, subInProof, mulEqDiagonal]

theorem arithmeticActionCons {n : ℕ} (x : Fin n → M.W) :
    arithmeticAction M.W (polyMulMatrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [arithmeticActionEqSum, polyMulMatrix, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem arithmeticActionEqCastLE {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    arithmeticAction M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [arithmeticActionEqSum, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem arithmeticActionIdentity_23 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : arithmeticAction M.W (coordImpl K e j) x () = x j := by
  simp [arithmeticActionEqSum, coordImpl, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def freeAlgebraLePow (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.supportMemIdeal g n ⊓ subInProof s n N

theorem infLeRightLe : freeAlgebraLePow 𝔟 s g n N ≤ subInProof s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem addIff_23 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.supportMemIdeal g (n + 1)).1 ↔ x ∈ (𝔟.supportMemIdeal g n).1 := by
  rw [← 𝔟.comapSubmoduleIdentity_12 hg n 1, submoduleSystemIffArithmeticAction, arithmeticActionCons]

theorem addEqPow_7 (h : s (N + 1) = ⊥) :
    freeAlgebraLePow 𝔟 s g (n + 1) (N + 1) = (freeAlgebraLePow 𝔟 s g n N).map (polyMulMatrix (X ^ 1) n (n + 1)) := by
  refine aEqB fun y => ?_
  simp only [freeAlgebraLePow, specIffTop, iffIff, primeLePow, arithmeticActionCons]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (subIff_3.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(addIff_23 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(addIff_23 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

theorem truncIdentity_10 (h : s (N - n) = ⊤) :
    (freeAlgebraLePow 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = freeAlgebraLePow 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine aEqB fun y => ?_
  rw [specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [freeAlgebraLePow, iffIff, primeLePow] at hx ⊢
    rw [← 𝔟.truncIdentity hg ht, specIffTop]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [arithmeticActionEqCastLE ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [freeAlgebraLePow, iffIff, primeLePow, ← 𝔟.truncIdentity hg ht, specIffTop] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, iffIff.2 ⟨hx, primeLePow.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [arithmeticActionEqCastLE ht] at this

theorem addIdentity_572 (h : s (N + 1) = ⊥) : FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) (N + 1)) = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g n N) :=
  by
  have hk : comap (polyMulMatrix (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine aEqB fun x => ?_
    simp only [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionCons]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [addEqPow_7 𝔟 s hg h, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (polyMulMatrix (X ^ 1) n (n + 1)) (freeAlgebraLePow 𝔟 s g n N), hk, inf_bot_eq,
    FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem addIdentity_617 (h : s (N - n) = ⊤) : FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) N) = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g n N) + 𝔟.rank :=
  by
  have ht := Nat.le_succ n
  have hw : comap (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ subInProof s (n + 1) N := by
    intro x hx
    rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionEqCastLE ht] at hx
    refine primeLePow.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K n (n + 1)) (freeAlgebraLePow 𝔟 s g (n + 1) N)
  have e3Impl := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc K n (n + 1)) (𝔟.supportMemIdeal g (n + 1))
  rw [truncIdentity_10 𝔟 s hg h] at e2
  rw [𝔟.truncIdentity hg ht, 𝔟.mulIdentity_17 hg, 𝔟.mulIdentity_17 hg] at e3Impl
  simp only [freeAlgebraLePow, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at e3Impl
  linarith

theorem addIdentity_153 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) N) - FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 s g (n + 1) (N + 1)) = 𝔟.rank := by
  rw [addIdentity_572 𝔟 s hg h₀, addIdentity_617 𝔟 s hg h₁]
  ring

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
