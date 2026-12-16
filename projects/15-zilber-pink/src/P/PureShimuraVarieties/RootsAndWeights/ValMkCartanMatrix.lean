import Mathlib
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra
import P.PureShimuraVarieties.RootsAndWeights.ValuationBoundLeInduction
set_option autoImplicit false
namespace PureShimura.Lie
open Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem lieInProof_107 {A : Matrix ι ι ℤ} {ϖ m : ι → ℤ} (h : SingleLieSubalgebraCases A ϖ m) (i : ι) (m' : ι → ℤ)
    (e : m + Pi.single i ((ϖ - m ᵥ* A) i) = m') : SingleLieSubalgebraCases A ϖ m' := e ▸ SingleLieSubalgebraCases.s m i h

theorem singleInProof_21 (A : Matrix ι ι ℤ) (i : ι) : SubmonoidMatrixSubmoduleIdealData A (Pi.single i 1) :=
  ⟨i, 0, SingleLieSubalgebraCases.z, by simp⟩

theorem vecMulDotProduct {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {ϖ m : ι → ℤ} (h : SingleLieSubalgebraCases M ϖ m) : SingleLieSubalgebraCases X (ϖ ∘ e.symm) (m ∘ e.symm) := by
  induction h with
  | z => exact SingleLieSubalgebraCases.z
  | s m i h ih =>
    have hvImpl : ∀ j, ((m ∘ e.symm) ᵥ* X) (e j) = (m ᵥ* M) j := by
      intro j
      simp only [vecMul, dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp [hX]
    have key : (m + Pi.single i ((ϖ - m ᵥ* M) i)) ∘ e.symm
        = m ∘ e.symm + Pi.single (e i) ((ϖ ∘ e.symm - (m ∘ e.symm) ᵥ* X) (e i)) := by
      funext a
      obtain ⟨j, rfl⟩ := e.surjective a
      by_cases hj : j = i
      · subst hj; simp [hvImpl]
      · simp [Pi.single_apply, hj, e.injective.ne hj]
    rw [key]; exact SingleLieSubalgebraCases.s _ _ ih

theorem surjectiveInProof_30 {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {v : ι → ℤ} (h : SubmonoidMatrixSubmoduleIdealData M v) : SubmonoidMatrixSubmoduleIdealData X (v ∘ e.symm) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨e i, m ∘ e.symm, ?_, ?_⟩
  · have h1 := vecMulDotProduct e hX hm
    have h2 : M i ∘ e.symm = X (e i) := by
      funext a; obtain ⟨j, rfl⟩ := e.surjective a; simp [hX]
    rwa [h2] at h1
  · funext a; obtain ⟨j, rfl⟩ := e.surjective a
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj, e.injective.ne hj]

theorem dotProductCompApplyEq (e : ι ≃ κ) (v μ : κ → ℤ) : (v ∘ e) ⬝ᵥ (μ ∘ e) = v ⬝ᵥ μ := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp (fun a => v a * μ a)

theorem surjectiveCompDef {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {μ : κ → ℤ} (h : TwoNegCondition_2 X μ) : TwoNegCondition_2 M (μ ∘ e) := by
  intro v hvImpl
  have h1 := h _ (surjectiveInProof_30 e hX hvImpl)
  have h2 : (v ∘ e.symm) ⬝ᵥ μ = v ⬝ᵥ (μ ∘ e) := by
    rw [← dotProductCompApplyEq e (v ∘ e.symm) μ]; simp [Function.comp_def]
  rwa [h2] at h1

theorem hmInProof {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {𝓜 : Set (ι → ℤ)} {𝓝 : Set (κ → ℤ)} (hMem_51 : ∀ μ ∈ 𝓜, μ ∘ e.symm ∈ 𝓝) (h : Ab X 𝓝) : Ab M 𝓜 := by
  obtain ⟨ϖ, ⟨h0, hW⟩, hT⟩ := h
  refine ⟨ϖ ∘ e, ⟨?_, ?_⟩, ?_⟩
  · intro hz; apply h0; funext a
    simpa using congrFun hz (e.symm a)
  · exact surjectiveCompDef e (fun a b => by simp [hX]) hW
  · intro μ hμ m m' hm hm'
    have e1 : (ϖ ∘ e) ∘ e.symm = ϖ := by funext a; simp
    have h1 := vecMulDotProduct e hX hm
    have h2 := vecMulDotProduct e hX hm'
    rw [e1] at h1 h2
    have t := hT _ (hMem_51 μ hμ) _ _ h1 h2
    have e2 : (m ∘ e.symm - m' ∘ e.symm) ⬝ᵥ (μ ∘ e.symm) = (m - m') ⬝ᵥ μ := by
      rw [← dotProductCompApplyEq e.symm (m - m') μ]; rfl
    rwa [e2] at t
end

open CartanMatrix

theorem valueEqZero_554 (μ : Fin 2 → ℤ) (h : TwoNegCondition_2 G₂ μ) : μ = 0 := by
  have s0 := h _ (singleInProof_21 G₂ 0)
  have s1 := h _ (singleInProof_21 G₂ 1)
  have tendstoGtAtTop := h ![2, 3] ⟨0, ![-1, -3], lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -3] (by decide)) 0 ![-1, -3] (by decide), by decide⟩
  have r1 := h ![1, 3] ⟨0, ![0, -3], lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -3] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 tendstoGtAtTop r1
  simp at s0 s1 tendstoGtAtTop r1
  obtain ⟨z0, z1Impl⟩ : μ 0 = 0 ∧ μ 1 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with b0Impl | b0Impl | b0Impl <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with b1Impl | b1Impl | b1Impl <;>
    omega
  funext j
  fin_cases j <;> simp [z0, z1Impl]

theorem valueEqZero_540 (μ : Fin 4 → ℤ) (h : TwoNegCondition_2 F₄ μ) : μ = 0 := by
  have s0 := h _ (singleInProof_21 F₄ 0)
  have s1 := h _ (singleInProof_21 F₄ 1)
  have s2 := h _ (singleInProof_21 F₄ 2)
  have s3Impl := h _ (singleInProof_21 F₄ 3)
  have tendstoGtAtTop := h ![1, 3, 4, 2] ⟨0, ![0, -3, -4, -2], lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide), by decide⟩
  have r1 := h ![2, 3, 4, 2] ⟨0, ![-1, -3, -4, -2], lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide)) 0 ![-1, -3, -4, -2] (by decide), by decide⟩
  have r2 := h ![1, 2, 4, 2] ⟨0, ![0, -2, -4, -2], lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide), by decide⟩
  have addBound := h ![1, 2, 2, 2] ⟨0, ![0, -2, -2, -2], lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide), by decide⟩
  have zMod_4 := h ![1, 1, 2, 2] ⟨0, ![0, -1, -2, -2], lieInProof_107 (lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 3 ![0, -1, -2, -2] (by decide), by decide⟩
  have hboundaryEq := h ![0, 1, 2, 2] ⟨1, ![0, 0, -2, -2], lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 2 ![0, 0, -2, 0] (by decide)) 3 ![0, 0, -2, -2] (by decide), by decide⟩
  have hideal := h ![1, 2, 2, 0] ⟨0, ![0, -2, -2, 0], lieInProof_107 (lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide), by decide⟩
  have baseInProof_2 := h ![1, 1, 2, 0] ⟨0, ![0, -1, -2, 0], lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide), by decide⟩
  have baseInProof_4 := h ![0, 1, 2, 0] ⟨1, ![0, 0, -2, 0], lieInProof_107 (SingleLieSubalgebraCases.z) 2 ![0, 0, -2, 0] (by decide), by decide⟩
  have hENNRealIdentity_3 := h ![1, 1, 0, 0] ⟨0, ![0, -1, 0, 0], lieInProof_107 (SingleLieSubalgebraCases.z) 1 ![0, -1, 0, 0] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 s2 s3Impl tendstoGtAtTop r1 r2 addBound zMod_4 hboundaryEq hideal baseInProof_2 baseInProof_4 hENNRealIdentity_3
  simp at s0 s1 s2 s3Impl tendstoGtAtTop r1 r2 addBound zMod_4 hboundaryEq hideal baseInProof_2 baseInProof_4 hENNRealIdentity_3
  obtain ⟨z0, z1Impl, z2Impl, powMemAddSubmonoid⟩ : μ 0 = 0 ∧ μ 1 = 0 ∧ μ 2 = 0 ∧ μ 3 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with b0Impl | b0Impl | b0Impl <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with b1Impl | b1Impl | b1Impl <;>
    rcases (show μ 2 = -1 ∨ μ 2 = 0 ∨ μ 2 = 1 by omega) with b2Impl | b2Impl | b2Impl <;>
    rcases (show μ 3 = -1 ∨ μ 3 = 0 ∨ μ 3 = 1 by omega) with b3Impl | b3Impl | b3Impl <;>
    omega
  funext j
  fin_cases j <;> simp [z0, z1Impl, z2Impl, powMemAddSubmonoid]

section subalgebraExpSym
open CartanMatrix

theorem singleIdentity_159 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (i : ι) :
    Pi.single i 1 ᵥ* M = M i := by
  funext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem singleInProof_26 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {v : ι → ℤ}
    (h : SubmonoidMatrixSubmoduleIdealData M v) (k : ι) : SubmonoidMatrixSubmoduleIdealData M (v - Pi.single k ((v ᵥ* M) k)) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨i, _, SingleLieSubalgebraCases.s m k hm, ?_⟩
  rw [sub_vecMul, singleIdentity_159, sub_sub]

def lieInProof_135 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) : ℤ := if h : p < N then v ⟨p, h⟩ else 0

theorem isLtEq_2 {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : v j = lieInProof_135 v j.val := by
  simp [lieInProof_135, j.isLt]

theorem sumIdentity_721 {N : ℕ} (v : Fin N → ℤ) (p : ℕ) :
    ∑ j : Fin N, (if j.val = p then v j else 0) = lieInProof_135 v p := by
  unfold lieInProof_135
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p, h⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb
  · apply Finset.sum_eq_zero; intro j _; have := j.isLt
    simp only [ite_eq_right_iff]; intro hj; omega

theorem singleEqSub_2 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    lieInProof_135 (v - Pi.single k c) p = lieInProof_135 v p - if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold lieInProof_135
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem singleEqAdd_10 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    lieInProof_135 (v + Pi.single k c) p = lieInProof_135 v p + if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold lieInProof_135
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem unfoldLe_15 {N : ℕ} (s : ℤ) (a b p : ℕ) :
    lieInProof_135 (fun j : Fin N => if a ≤ j.val ∧ j.val < b then s else 0) p
      = if a ≤ p ∧ p < b ∧ p < N then s else 0 := by
  unfold lieInProof_135; by_cases h : p < N <;> simp [h]

theorem addIdentity_904 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* A N) k = 2 * lieInProof_135 v k.val - (if 0 < k.val then lieInProof_135 v (k.val - 1) else 0)
      - lieInProof_135 v (k.val + 1) := by
  have e : (v ᵥ* A N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then lieInProof_135 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sumIdentity_721]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sumIdentity_721, sumIdentity_721, e2]

def LieCondition_13 (N : ℕ) (x : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ s : ℤ, a < b ∧ b ≤ N ∧ (s = 1 ∨ s = -1) ∧
  ∀ p, x p = if a ≤ p ∧ p < b then s else 0

theorem subEqAdd_16 {N : ℕ} {x : ℕ → ℤ} (h : LieCondition_13 N x) (k : ℕ) (hk : k < N) :
    LieCondition_13 N (fun p => x p - if p = k then 2 * x k - (if 0 < k then x (k - 1) else 0) - x (k + 1) else 0) := by
  obtain ⟨a, b, s, hab, isIntegralAdjoin_72, hs, hx⟩ := h
  simp only [hx]
  by_cases c1 : k + 1 = a
  · exact ⟨a - 1, b, s, by omega, isIntegralAdjoin_72, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k = b
  · exact ⟨a, b + 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c3Impl : k = a ∧ k + 1 = b
  · exact ⟨a, b, -s, hab, isIntegralAdjoin_72, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases ofNatCond : k = a
  · exact ⟨a + 1, b, s, by omega, isIntegralAdjoin_72, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases ofNatCond_2 : k + 1 = b
  · exact ⟨a, b - 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨a, b, s, hab, isIntegralAdjoin_72, hs, fun p => by dsimp only; split_ifs <;> omega⟩

theorem isLtUnfold_2 {N : ℕ} {v : Fin N → ℤ} (h : SubmonoidMatrixSubmoduleIdealData (A N) v) : LieCondition_13 N (lieInProof_135 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨i.val, i.val + 1, 1, by omega, by omega, by omega, fun p => ?_⟩
    unfold lieInProof_135
    by_cases h1 : p < N <;> simp [h1, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | s m k hm ih =>
    have e1 : A N i - m ᵥ* A N = (Pi.single i 1 - m) ᵥ* A N := by rw [sub_vecMul, singleIdentity_159]
    rw [e1, ← sub_sub]
    have := subEqAdd_16 ih k.val k.isLt
    convert this using 1; funext p; rw [singleEqSub_2, addIdentity_904]

def LieCondition_9 (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ b ≤ N, ∀ p, y p = if p < b then 1 else 0

theorem addIdentity_818 {N : ℕ} {y : ℕ → ℤ} (h : LieCondition_9 N y) (k : ℕ) (hk : k < N) :
    LieCondition_9 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0) - y (k + 1))) else 0) := by
  obtain ⟨b, hb, hy⟩ := h
  simp only [hy]
  by_cases c1 : k = b
  · exact ⟨b + 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k + 1 = b
  · exact ⟨b - 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨b, hb, fun p => by dsimp only; split_ifs <;> omega⟩

theorem addIdentityIsLt {N : ℕ} {m : Fin N → ℤ}
    (h : SingleLieSubalgebraCases (A N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : LieCondition_9 N (lieInProof_135 m) := by
  induction h with
  | z => exact ⟨0, by omega, fun p => by simp [lieInProof_135]⟩
  | s m k hm ih =>
    have := addIdentity_818 ih k.val k.isLt
    convert this using 1; funext p
    simp only [singleEqAdd_10, Pi.sub_apply, addIdentity_904]

theorem addBound_508 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 1 + d ≤ N →
    SubmonoidMatrixSubmoduleIdealData (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < a + 1 + d then 1 else 0)
  | 0, hN => by
    have := singleInProof_21 (A N) ⟨a, by omega⟩
    convert this using 1; funext j
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  | d + 1, hN => by
    have := singleInProof_26 (addBound_508 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
    convert this using 1; funext j
    rw [Pi.sub_apply, addIdentity_904]
    simp only [unfoldLe_15, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem addBoundLe_3 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    SubmonoidMatrixSubmoduleIdealData (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < b then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact addBound_508 a d hb

theorem aTransposeDotProduct (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (constructionInProof : ∀ μ ∈ 𝓜, TwoNegCondition_2 (A N) μ) :
    Ab (A N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [A_transpose]
    intro v hvImpl
    obtain ⟨a, b, s, hab, isIntegralAdjoin_72, hs, hx⟩ := isLtUnfold_2 hvImpl
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sumIdentity_721, hx, abs_le]; split_ifs <;> omega
  · intro μ hμ m m' hm hm'
    obtain ⟨b, hb, hx⟩ := addIdentityIsLt hm
    obtain ⟨b', hb', hx'⟩ := addIdentityIsLt hm'
    have hM := constructionInProof μ hμ
    rcases lt_trichotomy b' b with hlt | heq | hgt
    · have e : m - m' = fun j : Fin N => if b' ≤ j.val ∧ j.val < b then 1 else 0 := by
        funext j; rw [Pi.sub_apply, isLtEq_2 m, isLtEq_2 m', hx, hx']; split_ifs <;> omega
      rw [e]; exact (le_abs_self _).trans (hM _ (addBoundLe_3 b' b hlt hb))
    · subst heq
      have e : m - m' = 0 := by
        funext j; rw [Pi.sub_apply, isLtEq_2 m, isLtEq_2 m', hx, hx']; simp
      rw [e, zero_dotProduct]; norm_num
    · have e : m - m' = -(fun j : Fin N => if b ≤ j.val ∧ j.val < b' then 1 else 0) := by
        funext j; rw [Pi.sub_apply, Pi.neg_apply, isLtEq_2 m, isLtEq_2 m', hx, hx']
        split_ifs <;> omega
      rw [e, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ (addBoundLe_3 b b' hgt hb'))

end subalgebraExpSym

section DifferentiableOnBallCondition_2
open CartanMatrix

theorem unfoldLt_7 {N : ℕ} (f : ℕ → ℤ) (p : ℕ) :
    lieInProof_135 (fun j : Fin N => f j.val) p = if p < N then f p else 0 := by
  unfold lieInProof_135; split_ifs <;> rfl

theorem addIdentity_835 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* C N) k = 2 * lieInProof_135 v k.val - (if 0 < k.val then lieInProof_135 v (k.val - 1) else 0)
      - (if k.val + 2 = N then 2 * lieInProof_135 v (k.val + 1) else lieInProof_135 v (k.val + 1)) := by
  have hk := k.isLt
  have e : (v ᵥ* C N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if k.val + 2 = N then 2 else 1) * (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [C, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then lieInProof_135 v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sumIdentity_721]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sumIdentity_721, sumIdentity_721, e2]
  split_ifs <;> ring

theorem addIdentity_1201 {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* B N) k = 2 * lieInProof_135 v k.val
      - (if 0 < k.val then (if k.val + 1 = N then 2 * lieInProof_135 v (k.val - 1) else lieInProof_135 v (k.val - 1)) else 0)
      - lieInProof_135 v (k.val + 1) := by
  have hk := k.isLt
  have e : (v ᵥ* B N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [B, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then (if k.val + 1 = N then 2 * lieInProof_135 v (k.val - 1) else lieInProof_135 v (k.val - 1)) else 0) := by
    by_cases h : 0 < k.val
    · simp only [h, if_true]; rw [← Finset.mul_sum, sumIdentity_721]; split_ifs <;> ring
    · simp [h]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sumIdentity_721, sumIdentity_721, e2]

theorem singleGt_3 {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f g : ℕ → ℤ}
    (h : SubmonoidMatrixSubmoduleIdealData X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : (fun j : Fin N => g j.val) = (fun j : Fin N => f j.val) - Pi.single k (((fun j : Fin N => f j.val) ᵥ* X) k)) :
    SubmonoidMatrixSubmoduleIdealData X (fun j : Fin N => g j.val) := e ▸ singleInProof_26 h k

def LieCondition_12 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, -1 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem subEqAdd_11 {N : ℕ} {y : ℕ → ℤ} (h : LieCondition_12 N y) (k : ℕ) (hk : k < N) :
    LieCondition_12 N (fun p => y p - if p = k then 2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases hk1Impl : p + 1 < N
      · have h3 := hd (p + 1) hk1Impl
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem isLtUnfold {N : ℕ} {v : Fin N → ℤ} (h : SubmonoidMatrixSubmoduleIdealData (B N) v) : LieCondition_12 N (lieInProof_135 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · unfold lieInProof_135; rw [dif_neg (by omega)]
    · have e : ∀ q, lieInProof_135 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
        intro q; unfold lieInProof_135
        by_cases h1 : q < N
        · simp [h1, Pi.single_apply, Fin.ext_iff]
        · simp only [h1, dite_false]; rw [if_neg (by omega)]
      rw [e, e]; split_ifs <;> omega
  | s m k hm ih =>
    have e1 : B N i - m ᵥ* B N = (Pi.single i 1 - m) ᵥ* B N := by rw [sub_vecMul, singleIdentity_159]
    rw [e1, ← sub_sub]
    have := subEqAdd_11 ih k.val k.isLt
    convert this using 1; funext p; rw [singleEqSub_2, addIdentity_1201]

def LieCondition_7 (N : ℕ) (y : ℕ → ℤ) : Prop :=
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = if p < a then 1 else 0) ∨
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = (if p < a then 1 else 2) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0))

theorem addIdentity_721 {N : ℕ} {y : ℕ → ℤ} (h : LieCondition_7 N y) (k : ℕ) (hk : k < N) :
    LieCondition_7 N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0)
        - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)))) else 0) := by
  rcases h with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
  · have y0Impl := hy k; have y1Impl := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k = a ∧ a + 1 < N
    · exact Or.inl ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k = a
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c3Impl : k + 1 = a
    · exact Or.inl ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
  · have y0Impl := hy k; have y1Impl := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k + 1 = N ∧ a + 1 = N
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k + 1 = a
    · exact Or.inr ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c3Impl : k = a ∧ a + 1 < N
    · exact Or.inr ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩

theorem inlAddIdentity {N : ℕ} (hN : 0 < N) {m : Fin N → ℤ}
    (h : SingleLieSubalgebraCases (C N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : LieCondition_7 N (lieInProof_135 m) := by
  induction h with
  | z => exact Or.inl ⟨0, by omega, fun p => by simp [lieInProof_135]⟩
  | s m k hm ih =>
    have := addIdentity_721 ih k.val k.isLt
    convert this using 1; funext p
    simp only [singleEqAdd_10, Pi.sub_apply, addIdentity_835]

theorem singleIsLtGt {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : SubmonoidMatrixSubmoduleIdealData X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : ∀ p, p < N → g p = f p - if p = k.val then ((fun j : Fin N => f j.val) ᵥ* X) k else 0) :
    SubmonoidMatrixSubmoduleIdealData X (fun j : Fin N => g j.val) := by
  have := singleInProof_26 h k
  convert this using 1
  funext j; rw [e j.val j.isLt]; simp [Pi.single_apply, Fin.ext_iff]

theorem isLtGt {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : SubmonoidMatrixSubmoduleIdealData X (fun j : Fin N => f j.val)) (e : ∀ p, p < N → f p = g p) :
    SubmonoidMatrixSubmoduleIdealData X (fun j : Fin N => g j.val) := by
  convert h using 1; funext j; exact (e j.val j.isLt).symm

def lieInProof_136 (i p : ℕ) : ℤ := if p = i then 1 else 0

def lieInProof_29 (a b p : ℕ) : ℤ := if a ≤ p ∧ p < b then 1 else 0

theorem singleSingleApplyGt_2 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (hi : i < N) :
    SubmonoidMatrixSubmoduleIdealData X (fun j : Fin N => lieInProof_136 i j.val) := by
  convert singleInProof_21 X ⟨i, hi⟩ using 1; funext j; simp [lieInProof_136, Pi.single_apply, Fin.ext_iff]

theorem addBound_617 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => lieInProof_29 a (a + 1 + d) j.val)
  | 0, hN => isLtGt _ (singleSingleApplyGt_2 (C N) a (by omega)) (fun p _ => by simp only [lieInProof_136, lieInProof_29]; omega)
  | d + 1, hN => singleIsLtGt (N := N) (f := lieInProof_29 a (a + 1 + d)) _ (addBound_617 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [addIdentity_835]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_29]; omega)

theorem addBoundGt_2 {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) :
    SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => lieInProof_29 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact addBound_617 a d (by omega)

def lieInProof_76 (N a b : ℕ) (p : ℕ) : ℤ :=
  (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0)

theorem subGt_41 {N : ℕ} (hN : 2 ≤ N) : SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => lieInProof_76 N (N - 2) (N - 1) j.val) :=
  singleIsLtGt (N := N) (f := lieInProof_136 (N - 2)) _ (singleSingleApplyGt_2 (C N) (N - 2) (by omega)) ⟨N - 1, by omega⟩
    (fun p hp => by rw [addIdentity_835]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_76, lieInProof_136]; omega)

theorem addLeSub_7 {N : ℕ} : ∀ d : ℕ, d + 2 ≤ N →
    SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => lieInProof_76 N (N - 2 - d) (N - 1) j.val)
  | 0, hN => isLtGt _ (subGt_41 (N := N) hN) (fun p _ => by simp only [lieInProof_76, lieInProof_136]; omega)
  | d + 1, hN => singleIsLtGt (N := N) (f := lieInProof_76 N (N - 2 - d) (N - 1)) _ (addLeSub_7 (N := N) d (by omega)) ⟨N - 2 - (d + 1), by omega⟩
      (fun p hp => by rw [addIdentity_835]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_76]; omega)

theorem addLeSub_4 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => lieInProof_76 N a (N - 1 - d) j.val)
  | 0, hN => isLtGt _ (addLeSub_7 (N := N) (N - 2 - a) (by omega)) (fun p _ => by simp only [lieInProof_76, lieInProof_136]; omega)
  | d + 1, hN => singleIsLtGt (N := N) (f := lieInProof_76 N a (N - 1 - d)) _ (addLeSub_4 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [addIdentity_835]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_76]; omega)

theorem addLeSub_6 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N →
    SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => lieInProof_76 N (N - 1 - d) (N - 1 - d) j.val)
  | 0, hN => isLtGt _ (singleSingleApplyGt_2 (C N) (N - 1) (by omega)) (fun p _ => by simp only [lieInProof_76, lieInProof_136]; omega)
  | d + 1, hN => singleIsLtGt (N := N) (f := lieInProof_76 N (N - 1 - d) (N - 1 - d)) _ (addLeSub_6 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [addIdentity_835]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_76]; omega)

theorem ltTrichotomyGt {N : ℕ} (a b : ℕ) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => lieInProof_76 N a b j.val) := by
  rcases lt_trichotomy a b with h | h | h
  · exact isLtGt _ (addLeSub_4 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [lieInProof_76, lieInProof_136]; omega)
  · subst h
    exact isLtGt _ (addLeSub_6 (N := N) (N - 1 - a) (by omega)) (fun p _ => by simp only [lieInProof_76, lieInProof_136]; omega)
  · exact isLtGt _ (addLeSub_4 (N := N) b (N - 1 - a) (by omega)) (fun p _ => by simp only [lieInProof_76, lieInProof_136]; omega)

theorem cTransposeDotProduct (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (constructionInProof : ∀ μ ∈ 𝓜, TwoNegCondition_2 (C N) μ) :
    Ab (C N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [C_transpose]
    intro v hvImpl
    obtain ⟨_, hd⟩ := isLtUnfold hvImpl
    have := hd 0 hN
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sumIdentity_721, abs_le]; simpa using this
  · intro μ hμ m m' hm hm'
    have hM := constructionInProof μ hμ
    have use : ∀ f : ℕ → ℤ, SubmonoidMatrixSubmoduleIdealData (C N) (fun j : Fin N => f j.val) →
        (m - m' = (fun j : Fin N => f j.val) ∨ m - m' = -(fun j : Fin N => f j.val)) → (m - m') ⬝ᵥ μ ≤ 1 := by
      intro f hf h
      rcases h with h | h
      · rw [h]; exact (le_abs_self _).trans (hM _ hf)
      · rw [h, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ hf)
    have zero : m - m' = 0 → (m - m') ⬝ᵥ μ ≤ 1 := fun h => by rw [h, zero_dotProduct]; norm_num
    have ex : ∀ f : ℕ → ℤ, (∀ p, p < N → lieInProof_135 m p - lieInProof_135 m' p = f p) → m - m' = fun j : Fin N => f j.val := by
      intro f hf; funext j; rw [Pi.sub_apply, isLtEq_2 m, isLtEq_2 m', hf _ j.isLt]
    have normEqExp_4 : ∀ f : ℕ → ℤ, (∀ p, p < N → lieInProof_135 m p - lieInProof_135 m' p = -f p) →
        m - m' = -(fun j : Fin N => f j.val) := by
      intro f hf; funext j; rw [Pi.sub_apply, Pi.neg_apply, isLtEq_2 m, isLtEq_2 m', hf _ j.isLt]
    rcases inlAddIdentity hN hm with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩ <;>
      rcases inlAddIdentity hN hm' with ⟨b, hb, hx'⟩ | ⟨b, hb, hx'⟩
    · rcases lt_trichotomy b a with h | h | h
      · exact use _ (addBoundGt_2 b a h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold lieInProof_29; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, isLtEq_2 m, isLtEq_2 m', hx, hx']; simp)
      · exact use _ (addBoundGt_2 a b h (by omega)) (Or.inr (normEqExp_4 _ fun p _ => by rw [hx, hx']; unfold lieInProof_29; omega))
    · exact use _ (ltTrichotomyGt b a hb ha) (Or.inr (normEqExp_4 _ fun p _ => by rw [hx, hx']; unfold lieInProof_76; omega))
    · exact use _ (ltTrichotomyGt a b ha hb) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold lieInProof_76; omega))
    · rcases lt_trichotomy a b with h | h | h
      · exact use _ (addBoundGt_2 a b h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold lieInProof_29; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, isLtEq_2 m, isLtEq_2 m', hx, hx']; simp)
      · exact use _ (addBoundGt_2 b a h (by omega)) (Or.inr (normEqExp_4 _ fun p _ => by rw [hx, hx']; unfold lieInProof_29; omega))

end DifferentiableOnBallCondition_2

section valMk
open CartanMatrix

theorem subIdentity_292 {N : ℕ} (v w : Fin N → ℤ) (p : ℕ) : lieInProof_135 (v - w) p = lieInProof_135 v p - lieInProof_135 w p := by
  unfold lieInProof_135; split_ifs <;> simp

def MulBoundCondition (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ mulBoundInProof constantCoeffEqAdd : ℤ, a < N ∧ b < N ∧ (mulBoundInProof = 1 ∨ mulBoundInProof = -1) ∧
  (constantCoeffEqAdd = 1 ∨ constantCoeffEqAdd = -1) ∧ (a ≠ b ∨ mulBoundInProof = constantCoeffEqAdd) ∧ ∀ p, y p = if p + 1 < N then
    (if a ≤ p then mulBoundInProof else 0) + (if b ≤ p then constantCoeffEqAdd else 0) else if p + 1 = N then (mulBoundInProof + constantCoeffEqAdd) / 2 else 0

theorem subEqAdd_14 {N : ℕ} {y : ℕ → ℤ} (h : MulBoundCondition N y) (k : ℕ) (hk : k < N) :
    MulBoundCondition N (fun p => y p - if p = k then 2 * y k - (if 0 < k then y (k - 1) else 0)
      - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)) else 0) := by
  obtain ⟨a, b, mulBoundInProof, constantCoeffEqAdd, ha, hb, hsa, hsbImpl, hab, hy⟩ := h
  have y0Impl := hy k; have y1Impl := hy (k - 1); have y2 := hy (k + 1)
  have equivPerm : ∀ c : ℕ, ∃ c', (c = k ∧ c' = k + 1) ∨ (c = k + 1 ∧ c' = k) ∨ (c ≠ k ∧ c ≠ k + 1 ∧ c' = c) := by
    intro c
    by_cases h1 : c = k
    · exact ⟨k + 1, Or.inl ⟨h1, rfl⟩⟩
    by_cases h2 : c = k + 1
    · exact ⟨k, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    exact ⟨c, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
  have valuationSubringInProof_2 : ∀ (c : ℕ) (s : ℤ), ∃ s' : ℤ, (c = k ∧ s' = -s) ∨ (c ≠ k ∧ s' = s) := by
    intro c s
    by_cases h1 : c = k
    · exact ⟨-s, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨s, Or.inr ⟨h1, rfl⟩⟩
  by_cases hk1Impl : k + 1 < N
  · obtain ⟨a', ha'⟩ := equivPerm a
    obtain ⟨b', hb'⟩ := equivPerm b
    refine ⟨a', b', mulBoundInProof, constantCoeffEqAdd, by omega, by omega, hsa, hsbImpl, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega
  · obtain ⟨sa', hHbasis⟩ := valuationSubringInProof_2 a mulBoundInProof
    obtain ⟨subLtR, hsb'⟩ := valuationSubringInProof_2 b constantCoeffEqAdd
    refine ⟨a, b, sa', subLtR, ha, hb, by omega, by omega, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega

theorem isLtSingle {N : ℕ} {v : Fin N → ℤ} (h : SubmonoidMatrixSubmoduleIdealData (C N) v) : MulBoundCondition N (lieInProof_135 v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    have e : ∀ q, lieInProof_135 (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
      intro q; unfold lieInProof_135
      by_cases h1 : q < N
      · simp [h1, Pi.single_apply, Fin.ext_iff]
      · simp only [h1, dite_false]; rw [if_neg (by omega)]
    by_cases h1 : i.val + 1 < N
    · exact ⟨i.val, i.val + 1, 1, -1, by omega, h1, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
    · exact ⟨i.val, i.val, 1, 1, by omega, by omega, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
  | s m k hm ih =>
    have e1 : C N i - m ᵥ* C N = (Pi.single i 1 - m) ᵥ* C N := by rw [sub_vecMul, singleIdentity_159]
    rw [e1, ← sub_sub]
    have := subEqAdd_14 ih k.val k.isLt
    convert this using 1; funext p; rw [singleEqSub_2, addIdentity_835]

def LieCondition_14 (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, 0 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem addIdentity_1193 {N : ℕ} {y : ℕ → ℤ} (h : LieCondition_14 N y) (k : ℕ) (hk : k < N) :
    LieCondition_14 N (fun p => y p + if p = k then ((if k + 1 = N then 1 else 0) - (2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1))) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases hk1Impl : p + 1 < N
      · have h3 := hd (p + 1) hk1Impl
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem addIdentityIsLt_2 {N : ℕ} {m : Fin N → ℤ}
    (h : SingleLieSubalgebraCases (B N) (fun j : Fin N => if j.val + 1 = N then 1 else 0) m) : LieCondition_14 N (lieInProof_135 m) := by
  induction h with
  | z => exact ⟨fun p _ => by simp [lieInProof_135], fun p _ => by simp [lieInProof_135]⟩
  | s m k hm ih =>
    have := addIdentity_1193 ih k.val k.isLt
    convert this using 1; funext p
    simp only [singleEqAdd_10, Pi.sub_apply, addIdentity_1201]

def lieInProof_80 (N a b p : ℕ) : ℤ := lieInProof_29 a N p + lieInProof_29 b N p

theorem subGt_49 {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N → SubmonoidMatrixSubmoduleIdealData (B N) (fun j : Fin N => lieInProof_29 (N - 1 - d) N j.val)
  | 0, hN => isLtGt _ (singleSingleApplyGt_2 (B N) (N - 1) (by omega)) (fun p _ => by simp only [lieInProof_136, lieInProof_29]; omega)
  | d + 1, hN => singleIsLtGt (N := N) (f := lieInProof_29 (N - 1 - d) N) _ (subGt_49 (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [addIdentity_1201]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_29]; omega)

theorem subGtGt_2 {N : ℕ} (i : ℕ) (hi : i < N) : SubmonoidMatrixSubmoduleIdealData (B N) (fun j : Fin N => lieInProof_29 i N j.val) :=
  isLtGt _ (subGt_49 (N := N) (N - 1 - i) (by omega)) (fun p _ => by simp only [lieInProof_29]; omega)

theorem addGt_148 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → SubmonoidMatrixSubmoduleIdealData (B N) (fun j : Fin N => lieInProof_29 a (a + 1 + d) j.val)
  | 0, hN => isLtGt _ (singleSingleApplyGt_2 (B N) a (by omega)) (fun p _ => by simp only [lieInProof_136, lieInProof_29]; omega)
  | d + 1, hN => singleIsLtGt (N := N) (f := lieInProof_29 a (a + 1 + d)) _ (addGt_148 (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [addIdentity_1201]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_29]; omega)

theorem addGtGt {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) : SubmonoidMatrixSubmoduleIdealData (B N) (fun j : Fin N => lieInProof_29 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact addGt_148 a d (by omega)

theorem subGt_39 {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → SubmonoidMatrixSubmoduleIdealData (B N) (fun j : Fin N => lieInProof_80 N a (N - 1 - d) j.val)
  | 0, hN => singleIsLtGt (N := N) (f := lieInProof_29 a (N - 1)) _ (addGtGt (N := N) a (N - 1) (by omega) (by omega)) ⟨N - 1, by omega⟩
      (fun p hp => by rw [addIdentity_1201]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_29, lieInProof_80]; omega)
  | d + 1, hN => singleIsLtGt (N := N) (f := lieInProof_80 N a (N - 1 - d)) _ (subGt_39 (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [addIdentity_1201]; simp only [unfoldLt_7]; simp only [Fin.val_mk, lieInProof_29, lieInProof_80]; omega)

theorem subGtGt {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b < N) : SubmonoidMatrixSubmoduleIdealData (B N) (fun j : Fin N => lieInProof_80 N a b j.val) :=
  isLtGt _ (subGt_39 (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [lieInProof_80, lieInProof_29]; omega)

theorem bTransposeMulBound (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (constructionInProof : ∀ μ ∈ 𝓜, TwoNegCondition_2 (B N) μ) :
    Ab (B N) 𝓜 := by
  refine ⟨fun j => if j.val + 1 = N then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨N - 1, by omega⟩; simp [show N - 1 + 1 = N by omega] at this
  · rw [B_transpose]
    intro v hvImpl
    obtain ⟨a, b, mulBoundInProof, constantCoeffEqAdd, ha, hb, hsa, hsbImpl, hab, hy⟩ := isLtSingle hvImpl
    have e : v ⬝ᵥ (fun j : Fin N => if j.val + 1 = N then (1 : ℤ) else 0) = lieInProof_135 v (N - 1) := by
      rw [← sumIdentity_721]
      simp only [dotProduct, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      by_cases h : j.val + 1 = N
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e, hy, abs_le]; omega
  · intro μ hμ m m' hm hm'
    have hM := constructionInProof μ hμ
    set F : ℕ → ℤ := fun i => (fun j : Fin N => lieInProof_29 i N j.val) ⬝ᵥ μ with hArgIdentity
    have hE : ∀ i, i < N → |F i| ≤ 1 := fun i hi => hM _ (subGtGt_2 i hi)
    have hD : ∀ i j, i < j → j < N → |F i - F j| ≤ 1 := by
      intro i j hij hj
      have e : F i - F j = (fun q : Fin N => lieInProof_29 i j q.val) ⬝ᵥ μ := by
        simp only [hArgIdentity]; rw [← sub_dotProduct]; congr 1; funext q
        have := q.isLt; simp only [Pi.sub_apply, lieInProof_29]; omega
      rw [e]; exact hM _ (addGtGt i j hij (by omega))
    have hP : ∀ i j, i < j → j < N → |F i + F j| ≤ 1 := by
      intro i j hij hj
      have e : F i + F j = (fun q : Fin N => lieInProof_80 N i j q.val) ⬝ᵥ μ := by
        simp only [hArgIdentity]; rw [← add_dotProduct]; rfl
      rw [e]; exact hM _ (subGtGt i j hij hj)
    have hZImpl : ∀ p, N ≤ p → F p = 0 := by
      intro p hp
      have e : (fun q : Fin N => lieInProof_29 p N q.val) = 0 := by
        funext q; have := q.isLt; simp only [Pi.zero_apply, lieInProof_29]; omega
      simp only [hArgIdentity]; rw [e, zero_dotProduct]
    have hμ' : ∀ j : Fin N, μ j = F j.val - F (j.val + 1) := by
      intro j
      have e : (fun q : Fin N => lieInProof_29 j.val N q.val) - (fun q : Fin N => lieInProof_29 (j.val + 1) N q.val) = Pi.single j 1 := by
        funext q; have := q.isLt; have := j.isLt
        simp only [Pi.sub_apply, lieInProof_29, Pi.single_apply, Fin.ext_iff]; omega
      simp only [hArgIdentity]; rw [← sub_dotProduct, e, single_dotProduct, one_mul]
    obtain ⟨_, hd⟩ := addIdentityIsLt_2 hm
    obtain ⟨_, hd'⟩ := addIdentityIsLt_2 hm'
    by_cases hallImpl : ∀ i, i < N → F i = 0
    · have e : μ = 0 := by
        funext j; rw [hμ' j, hallImpl j.val j.isLt]
        by_cases h : j.val + 1 < N
        · rw [hallImpl _ h]; simp
        · rw [hZImpl _ (by omega)]; simp
      rw [e, dotProduct_zero]; norm_num
    · push_neg at hallImpl
      obtain ⟨i0, hi0Impl, hNeInProof⟩ := hallImpl
      have hε : F i0 = 1 ∨ F i0 = -1 := by have := hE i0 hi0Impl; rw [abs_le] at this; omega
      have hConstantZeroIdentity : ∀ j, j < N → j ≠ i0 → F j = 0 := by
        intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · have h1 := hD j i0 h hi0Impl; have h2 := hP j i0 h hi0Impl; rw [abs_le] at h1 h2; omega
        · have h1 := hD i0 j h hj; have h2 := hP i0 j h hj; rw [abs_le] at h1 h2; omega
      have hVolumeIdentity : ∀ p, F p = if p = i0 then F i0 else 0 := by
        intro p
        by_cases hp : p < N
        · by_cases h : p = i0
          · subst h; simp
          · rw [if_neg h]; exact hConstantZeroIdentity p hp h
        · rw [hZImpl p (by omega), if_neg (by omega)]
      have hSingleEqFinsupp : μ = fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0) := by
        funext j; rw [hμ' j, hVolumeIdentity j.val, hVolumeIdentity (j.val + 1)]
      have key : (m - m') ⬝ᵥ (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
          = F i0 * (lieInProof_135 (m - m') i0 - (if 0 < i0 then lieInProof_135 (m - m') (i0 - 1) else 0)) := by
        have t1 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val = i0 then F i0 else 0) = F i0 * lieInProof_135 (m - m') i0 := by
          simp only [dotProduct, mul_ite, mul_zero]
          rw [← sumIdentity_721, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have t2 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0)
            = F i0 * (if 0 < i0 then lieInProof_135 (m - m') (i0 - 1) else 0) := by
          simp only [dotProduct, mul_ite, mul_zero]
          by_cases h0 : 0 < i0
          · rw [if_pos h0, ← sumIdentity_721, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val + 1 = i0
              · rw [if_pos h, if_pos (by omega)]; ring
              · rw [if_neg h, if_neg (by omega), mul_zero]
          · simp only [h0, if_false, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        have e : (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
            = (fun j : Fin N => if j.val = i0 then F i0 else 0) - (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0) := rfl
        rw [e, dotProduct_sub, t1, t2]; ring
      have a1 := hd i0 hi0Impl
      have a2 := hd' i0 hi0Impl
      rw [hSingleEqFinsupp, key, subIdentity_292, subIdentity_292]
      rcases hε with h | h <;> rw [h] <;> omega

end valMk

section SubmonoidEndIntermediateField_4
open CartanMatrix

theorem subGt_47 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {μ : ι → ℤ}
    (h : TwoNegCondition_2 M μ) (k : ι) : TwoNegCondition_2 M (μ - μ k • fun j => M j k) := by
  intro v hvImpl
  have h1 := h _ (singleInProof_26 hvImpl k)
  have e : (v - Pi.single k ((v ᵥ* M) k)) ⬝ᵥ μ = v ⬝ᵥ (μ - μ k • fun j => M j k) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct, smul_eq_mul, vecMul]
    ring
  rwa [e] at h1

theorem valueEqZero_1103 (μ : Fin 8 → ℤ) (h : TwoNegCondition_2 E₈ μ) : μ = 0 := by
  have constantCoeffEqAdd : ∀ μ : Fin 8 → ℤ, TwoNegCondition_2 E₈ μ → ∀ i, |μ i| ≤ 1 := fun μ h i => by
    simpa [single_dotProduct] using h _ (singleInProof_21 E₈ i)
  have hθ : SubmonoidMatrixSubmoduleIdealData E₈ ![2, 3, 4, 6, 5, 4, 3, 2] := ⟨0, ![-1, -3, -4, -6, -5, -4, -3, -2], lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (lieInProof_107 (SingleLieSubalgebraCases.z) 2 ![0, 0, -1, 0, 0, 0, 0, 0] (by decide)) 3 ![0, 0, -1, -1, 0, 0, 0, 0] (by decide)) 1 ![0, -1, -1, -1, 0, 0, 0, 0] (by decide)) 4 ![0, -1, -1, -1, -1, 0, 0, 0] (by decide)) 3 ![0, -1, -1, -2, -1, 0, 0, 0] (by decide)) 2 ![0, -1, -2, -2, -1, 0, 0, 0] (by decide)) 5 ![0, -1, -2, -2, -1, -1, 0, 0] (by decide)) 4 ![0, -1, -2, -2, -2, -1, 0, 0] (by decide)) 3 ![0, -1, -2, -3, -2, -1, 0, 0] (by decide)) 1 ![0, -2, -2, -3, -2, -1, 0, 0] (by decide)) 6 ![0, -2, -2, -3, -2, -1, -1, 0] (by decide)) 5 ![0, -2, -2, -3, -2, -2, -1, 0] (by decide)) 4 ![0, -2, -2, -3, -3, -2, -1, 0] (by decide)) 3 ![0, -2, -2, -4, -3, -2, -1, 0] (by decide)) 2 ![0, -2, -3, -4, -3, -2, -1, 0] (by decide)) 0 ![-1, -2, -3, -4, -3, -2, -1, 0] (by decide)) 7 ![-1, -2, -3, -4, -3, -2, -1, -1] (by decide)) 6 ![-1, -2, -3, -4, -3, -2, -2, -1] (by decide)) 5 ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide)) 4 ![-1, -2, -3, -4, -4, -3, -2, -1] (by decide)) 3 ![-1, -2, -3, -5, -4, -3, -2, -1] (by decide)) 1 ![-1, -3, -3, -5, -4, -3, -2, -1] (by decide)) 2 ![-1, -3, -4, -5, -4, -3, -2, -1] (by decide)) 3 ![-1, -3, -4, -6, -4, -3, -2, -1] (by decide)) 4 ![-1, -3, -4, -6, -5, -3, -2, -1] (by decide)) 5 ![-1, -3, -4, -6, -5, -4, -2, -1] (by decide)) 6 ![-1, -3, -4, -6, -5, -4, -3, -1] (by decide)) 7 ![-1, -3, -4, -6, -5, -4, -3, -2] (by decide), by decide⟩
  have hw : ∀ k : Fin 8, (![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ fun j => E₈ j k) = 1 := by decide
  have bound : ∀ μ : Fin 8 → ℤ, TwoNegCondition_2 E₈ μ → ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ 620 := by
    intro μ hμ
    have := constantCoeffEqAdd μ hμ
    have t0 := this 0; have t1 := this 1; have t2 := this 2; have t3Impl := this 3
    have univPiFinset := this 4; have ltOfLeOfNeSubAddCancel := this 5; have powBoundInProof_10 := this 6; have submoduleIffSubalgebra := this 7
    rw [abs_le] at t0 t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 submoduleIffSubalgebra
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    omega
  have step : ∀ μ : Fin 8 → ℤ, TwoNegCondition_2 E₈ μ → μ ≠ 0 → ∃ μ' : Fin 8 → ℤ, TwoNegCondition_2 E₈ μ' ∧ μ' ≠ 0 ∧
      ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ' = ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ + 1 := by
    intro μ hμ hNeInProof
    by_cases hdom : ∀ k, 0 ≤ μ k
    · exfalso
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hNeInProof
      have r := hμ _ hθ
      have := constantCoeffEqAdd μ hμ
      have t0 := this 0; have t1 := this 1; have t2 := this 2; have t3Impl := this 3
      have univPiFinset := this 4; have ltOfLeOfNeSubAddCancel := this 5; have powBoundInProof_10 := this 6; have submoduleIffSubalgebra := this 7
      have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
      have mulLePow := hdom 4; have valuationIdentity_8 := hdom 5; have valueEqZero_18 := hdom 6; have hPrimrecGtZip := hdom 7
      rw [abs_le] at t0 t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 submoduleIffSubalgebra r
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero] at r
      simp at r
      fin_cases k <;> simp at hk <;> omega
    · push_neg at hdom
      obtain ⟨k, hk⟩ := hdom
      have hk1Impl := constantCoeffEqAdd μ hμ k
      rw [abs_le] at hk1Impl
      refine ⟨μ - μ k • fun j => E₈ j k, subGt_47 hμ k, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 k
        have h2 : E₈ k k = 2 := E_diag 8 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1
        omega
      · rw [dotProduct_sub, dotProduct_smul, hw k, smul_eq_mul]; omega
  have key : ∀ d : ℕ, ∀ μ : Fin 8 → ℤ, TwoNegCondition_2 E₈ μ → μ ≠ 0 →
      620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro μ hμ hNeInProof hd
      obtain ⟨μ', h1, _, h3⟩ := step μ hμ hNeInProof
      have := bound μ' h1
      omega
    | succ d ih =>
      intro μ hμ hNeInProof hd
      obtain ⟨μ', h1, h2, h3⟩ := step μ hμ hNeInProof
      exact ih μ' h1 h2 (by push_cast at hd ⊢; omega)
  by_contra hNeInProof
  exact key (620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ).toNat μ h hNeInProof (Int.self_le_toNat _)

end SubmonoidEndIntermediateField_4

section AdicGaloisImages
open CartanMatrix

theorem matrixCondition_81 (hD : MatrixCartanMatrixCondition)
    (hB : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, TwoNegCondition_2 (B N) μ) → Ab (B N) 𝓜)
    (hC : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, TwoNegCondition_2 (C N) μ) → Ab (C N) 𝓜) : MatrixCondition_9 := by
  intro r M 𝓜 hM constructionInProof ⟨valueNeZero_2, hμ0, hNeInProof⟩
  cases r with
  | zero => exact absurd (funext fun i => i.elim0) hNeInProof
  | succ k =>
    have pull : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        ∀ a b, X (e a) (e b) = M a b := by
      intro s X e he a b; subst he; simp [reindex_apply]
    have push : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s),
        (∀ a b, X (e a) (e b) = M a b) → ∀ μ, TwoNegCondition_2 M μ → TwoNegCondition_2 X (μ ∘ e.symm) := by
      intro s X e hX μ hμ
      exact surjectiveCompDef (M := X) (X := M) e.symm (fun a b => by rw [← hX (e.symm a) (e.symm b)]; simp) hμ
    have differentiableOnIdentity : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ 𝓝 : Set (Fin s → ℤ), (∀ μ ∈ 𝓝, TwoNegCondition_2 X μ) → Ab X 𝓝) → Ab M 𝓜 := by
      intro s X e he hX
      have hX' := pull X e he
      exact hmInProof e hX' (𝓝 := (fun μ => μ ∘ e.symm) '' 𝓜) (fun μ hμ => ⟨μ, hμ, rfl⟩)
        (hX _ (by rintro _ ⟨μ, hμ, rfl⟩; exact push X e hX' μ (constructionInProof μ hμ)))
    have degreeEqMonomial : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ μ, TwoNegCondition_2 X μ → μ = 0) → False := by
      intro s X e he hX
      apply hNeInProof
      have h0 := hX _ (push X e (pull X e he) valueNeZero_2 (constructionInProof valueNeZero_2 hμ0))
      funext a; simpa using congrFun h0 (e a)
    rcases hD k M hM with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨h3, e, he⟩ | h6Impl | h7 | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (differentiableOnIdentity _ e he (aTransposeDotProduct _ (by omega)))
    · exact Or.inl (differentiableOnIdentity _ e he (hB _ (by omega)))
    · exact Or.inl (differentiableOnIdentity _ e he (hC _ (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, e, he⟩))
    · exact Or.inr (Or.inl h6Impl)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact (degreeEqMonomial _ e he valueEqZero_1103).elim
    · exact (degreeEqMonomial _ e he valueEqZero_540).elim
    · exact (degreeEqMonomial _ e he valueEqZero_554).elim

theorem matrixCondition_71 (hD : MatrixCartanMatrixCondition) : MatrixCondition_9 := matrixCondition_81 hD bTransposeMulBound cTransposeDotProduct

theorem matrixCondition_25 : MatrixCondition_9 := matrixCondition_71 PureShimura.LT.valuationBoundLeInduction

end AdicGaloisImages

end PureShimura.Lie
