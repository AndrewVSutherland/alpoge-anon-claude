module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives

open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs CharZeroDerivationCondition_8)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.CharZeroDerivationCondition_8 (arithmeticInProof_214 genIdentity_3)
open Fintype (card)

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {τ : Type}

private def submoduleInProof_561 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Submodule K (τ → K) :=
  Submodule.span K (arithmeticInProof_214 v x '' {p | p.1 < j})

private def SubmoduleCondition_81 (v : Fin r → Derivation ℚ K K) (x : τ → K) (j : ℕ) : Prop :=
  ∀ a : Fin j → Fin r, arithmeticInProof_214 v x ⟨j, a⟩ ∈ submoduleInProof_561 v x j

private theorem submoduleMembership_127 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (p : Σ m, Fin m → Fin r) (hp : p.1 < j) : arithmeticInProof_214 v x p ∈ submoduleInProof_561 v x j :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private theorem submoduleBound_100 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ} (h : j ≤ k) :
    submoduleInProof_561 v x j ≤ submoduleInProof_561 v x k :=
  Submodule.span_mono (Set.image_mono fun _ hp => lt_of_lt_of_le hp h)

private theorem submoduleMembership_148 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (b : Fin r) {y : τ → K} (hy : y ∈ submoduleInProof_561 v x j) :
    (fun l => v b (y l)) ∈ submoduleInProof_561 v x (j + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨m, a⟩, hm, rfl⟩ := hy
    have hm' : m < j := hm
    have mulLeAdd : (fun l => v b (arithmeticInProof_214 v x ⟨m, a⟩ l)) = arithmeticInProof_214 v x ⟨m + 1, Fin.cons b a⟩ := by
      funext l
      simp only [arithmeticInProof_214, genIdentity_3]
    rw [mulLeAdd]
    exact submoduleMembership_127 v x _ (show m + 1 < j + 1 by omega)
  | zero =>
    convert (submoduleInProof_561 v x (j + 1)).zero_mem using 1
    funext l
    simp
  | add y z _ _ hy hz =>
    have hsum : (fun l => v b ((y + z) l)) = (fun l => v b (y l)) + fun l => v b (z l) := by
      funext l
      simp
    rw [hsum]
    exact add_mem hy hz
  | smul k y hy' hy =>
    have hprodImpl : (fun l => v b ((k • y) l)) = k • (fun l => v b (y l)) + v b k • y := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
      ring
    rw [hprodImpl]
    exact add_mem (Submodule.smul_mem _ _ hy)
      (Submodule.smul_mem _ _ (submoduleBound_100 v x (Nat.le_succ j) hy'))

private theorem submoduleCondition_60 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : SubmoduleCondition_81 v x j) : SubmoduleCondition_81 v x (j + 1) := by
  intro a
  have mulLeAdd : arithmeticInProof_214 v x ⟨j + 1, a⟩ = fun l => v (a 0) (arithmeticInProof_214 v x ⟨j, Fin.tail a⟩ l) := by
    funext l
    conv_lhs => rw [← Fin.cons_self_tail a]
    simp only [arithmeticInProof_214, genIdentity_3]
  rw [mulLeAdd]
  exact submoduleMembership_148 v x (a 0) (h _)

private theorem submoduleCondition_46 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j k : ℕ}
    (h : SubmoduleCondition_81 v x j) (hjk : j ≤ k) : SubmoduleCondition_81 v x k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact submoduleCondition_60 v x ih

private theorem submoduleBound_77 (v : Fin r → Derivation ℚ K K) (x : τ → K) {j : ℕ}
    (h : SubmoduleCondition_81 v x j) : submoduleInProof_561 v x (j + 1) ≤ submoduleInProof_561 v x j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨m, a⟩, hm, rfl⟩
  have hm' : m < j + 1 := hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
  · exact submoduleMembership_127 v x _ hlt
  · exact h a

private theorem submoduleEqTop_30 (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (arithmeticInProof_214 v x)) = ⊤) {j : ℕ} (h : SubmoduleCondition_81 v x j) :
    submoduleInProof_561 v x j = ⊤ := by
  have hle : ∀ k, j ≤ k → submoduleInProof_561 v x k ≤ submoduleInProof_561 v x j := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hjk ih => exact (submoduleBound_77 v x (submoduleCondition_46 v x h hjk)).trans ih
  refine eq_top_iff.mpr ?_
  rw [← htop]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  exact hle (max j (p.1 + 1)) (le_max_left _ _)
    (submoduleMembership_127 v x p (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))

private theorem submoduleEqFinrank [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (arithmeticInProof_214 v x)) = ⊤) (j : ℕ) :
    submoduleInProof_561 v x j = ⊤ ∨ j ≤ Module.finrank K (submoduleInProof_561 v x j) := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases hs : SubmoduleCondition_81 v x j
    · left
      have hmono := submoduleBound_100 v x (Nat.le_succ j)
      rw [submoduleEqTop_30 v x htop hs] at hmono
      exact top_le_iff.mp hmono
    · right
      obtain ⟨a, ha⟩ := not_forall.mp hs
      have hlt : submoduleInProof_561 v x j < submoduleInProof_561 v x (j + 1) := by
        refine lt_of_le_of_ne (submoduleBound_100 v x (Nat.le_succ j)) fun heq => ha ?_
        rw [heq]
        exact submoduleMembership_127 v x ⟨j, a⟩ (Nat.lt_succ_self j)
      rcases ih with h | h
      · exact (ha (by rw [h]; exact Submodule.mem_top)).elim
      · have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

private theorem submoduleEqTop_32 [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (htop : Submodule.span K (Set.range (arithmeticInProof_214 v x)) = ⊤) : submoduleInProof_561 v x (card τ) = ⊤ := by
  rcases submoduleEqFinrank v x htop (card τ) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have hle := Submodule.finrank_le (submoduleInProof_561 v x (card τ))
    rw [Module.finrank_fintype_fun_eq_card] at hle ⊢
    omega

theorem liftCondition_100 : LiftCondition_117 := by
  intro hW K _ _ r τ _ _ v x hx
  obtain ⟨m₀, a₀, hdetImpl⟩ := hW K r τ v x hx
  have htop : Submodule.span K (Set.range (arithmeticInProof_214 v x)) = ⊤ := by
    have hli : LinearIndependent K fun b => arithmeticInProof_214 v x ⟨m₀ b, a₀ b⟩ :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetImpl))
    have h1 := hli.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm
    refine top_le_iff.mp ?_
    rw [← h1]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun b => ⟨_, rfl⟩)
  obtain ⟨s, hs, hspanImpl, hli⟩ := exists_linearIndependent K (arithmeticInProof_214 v x '' {p | p.1 < card τ})
  have htop' : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → τ → K)) := by
    rw [Subtype.range_coe, hspanImpl]
    exact (submoduleEqTop_32 v x htop).ge
  let e : τ ≃ s := (Pi.basisFun K τ).indexEquiv (Module.Basis.mk hli htop')
  have hmem : ∀ b, ∃ p : Σ m, Fin m → Fin r, p.1 < card τ ∧ arithmeticInProof_214 v x p = (e b : τ → K) :=
    fun b => hs (e b).2
  choose p hp hpe using hmem
  refine ⟨fun b => (p b).1, fun b => (p b).2, hp, ?_⟩
  have hM : (Matrix.of fun b l => matrixNeNatAbs (v ∘ (p b).2) (x l)) = Matrix.of fun b => (e b : τ → K) := by
    ext b l
    exact congrFun (hpe b) l
  rw [hM, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
