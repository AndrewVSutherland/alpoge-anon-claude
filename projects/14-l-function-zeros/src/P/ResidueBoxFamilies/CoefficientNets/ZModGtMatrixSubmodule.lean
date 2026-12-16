module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.ProdCongrApplyCardNbijTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.Filter ArtinLSeries.CoefficientNets

private theorem univFilter_3 {n : ℕ} [NeZero n] (a : ZMod n) (w : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card ≤ w := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · intro c hc
      simpa using hc
    · intro b hb
      simpa using hb
    · intro c _
      simp
    · intro b _
      simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card
      ≤ (Finset.Ico (n - w) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ w := by
        rw [Nat.card_Ico]
        omega

private theorem univLeCard_19 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (hvImpl : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      simp
    · intro x _
      simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, hvImpl]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (univFilter_3 (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem matrixSubmoduleSubmodule_3 {κ m k N submoduleInProof_18 N₁ : ℕ} [NeZero submoduleInProof_18] (𝓔 : Finset (matrixInProof_2 κ m → ℤ))
    (matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ)) (x : CoeffEvalCondition 𝓔 N) (γ : CoeffEvalCondition matrixInProof_962 submoduleInProof_18) (D : matrixInProof_2 κ k → ZMod N₁)
    (h : ∀ β, (γ.2 β).val + (D β).val < submoduleInProof_18) :
    matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 (matrixZMod_8 (k := k) 𝓔 N x D) γ =
      matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 x (zMod_15 (𝓔 := matrixInProof_962) (N₁ := N₁) γ D) := by
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [matrixSubmodule_5, matrixZMod_8, zMod_15, zMod_2, matrixInProof_206, matrixInProof_47]
  split_ifs with hα
  · have hβ := h (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)
    have hvImpl : (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩) +
        ((D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val : ZMod submoduleInProof_18)).val =
        (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val + (D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hβ),
        Nat.mod_eq_of_lt hβ]
    rw [hvImpl]
    push_cast
    ring
  · simp

open Classical in
theorem zModGtMatrixSubmodule {κ m k N submoduleInProof_18 N₁ : ℕ} [NeZero N] [NeZero submoduleInProof_18] [NeZero N₁] (𝓔 : Finset (matrixInProof_2 κ m → ℤ))
    (matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ)) {τ : ℝ} (hτ : ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * submoduleInProof_18) :
    ((Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁) =>
        matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 (matrixZMod_8 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 p.1 (zMod_15 (𝓔 := matrixInProof_962) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (CoeffEvalCondition 𝓔 N) * Fintype.card (CoeffEvalCondition matrixInProof_962 submoduleInProof_18) * Fintype.card (matrixInProof_2 κ k → ZMod N₁)) := by
  have integerInProof_15 : (0 : ℝ) < submoduleInProof_18 := Nat.cast_pos.mpr (NeZero.pos submoduleInProof_18)
  let S : matrixInProof_2 κ k → Finset (CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => submoduleInProof_18 ≤ (p.2.1.2 β).val + (p.2.2 β).val
  have hS : ∀ β, submoduleInProof_18 * (S β).card ≤ N₁ * Fintype.card (CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁)) :=
    fun β => univLeCard_19
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Pi.single β c : matrixInProof_2 κ k → ZMod submoduleInProof_18)))
        (Equiv.refl _)))
      (fun p : CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁) => p.2.1.2 β)
      (fun p : CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁) => (p.2.2 β).val) N₁ (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have hCardEqAdd : Fintype.card (matrixInProof_2 κ k) = κ * (k + 1) := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) * Fintype.card (CoeffEvalCondition matrixInProof_962 submoduleInProof_18) * Fintype.card (matrixInProof_2 κ k → ZMod N₁) =
      (Fintype.card (CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁)) : ℝ) := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hP]
  have hsum : submoduleInProof_18 * ∑ β, (S β).card ≤
      κ * (k + 1) * N₁ * Fintype.card (CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, submoduleInProof_18 * (S β).card
        ≤ ∑ _β : matrixInProof_2 κ k, N₁ * Fintype.card (CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hCardEqAdd, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁) =>
        matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 (matrixZMod_8 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 p.1 (zMod_15 (𝓔 := matrixInProof_962) (N₁ := N₁) p.2.1 p.2.2)).card ≤ ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra hNeInProof
    simp only [not_exists, not_le] at hNeInProof
    exact hp (matrixSubmoduleSubmodule_3 𝓔 matrixInProof_962 p.1 p.2.1 p.2.2 hNeInProof)
  have hmainImpl : (submoduleInProof_18 : ℝ) * ((Finset.univ.filter fun p : CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁) =>
        matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 (matrixZMod_8 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          matrixSubmodule_5 𝓔 N matrixInProof_962 submoduleInProof_18 p.1 (zMod_15 (𝓔 := matrixInProof_962) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      ((κ * (k + 1) * N₁ : ℕ) : ℝ) * Fintype.card (CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left submoduleInProof_18 hcard).trans hsum
  have hPBound_7 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (CoeffEvalCondition 𝓔 N × CoeffEvalCondition matrixInProof_962 submoduleInProof_18 × (matrixInProof_2 κ k → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ integerInProof_15
  calc _ ≤ _ := hmainImpl
    _ ≤ _ := hPBound_7
    _ = _ := by ring

end ArtinLSeries.CoefficientNets.ProdCongrApplyCardNbijTheory
