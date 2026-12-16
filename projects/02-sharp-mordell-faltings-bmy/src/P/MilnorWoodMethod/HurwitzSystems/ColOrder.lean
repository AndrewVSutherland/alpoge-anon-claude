import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

open Equiv Equiv.Perm Function Finset Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

namespace Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.submoduleMatrix_2.PairwiseLeFinRangePowApplyEqSelfOfTheory

section Basic
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem mulIdentity_471 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε w (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).1

theorem mulIdentity_437 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε w (g * h) = endInProof_2 ε w g * endInProof_2 ε (subalgebraMatrixInl ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).2

theorem wIdentity_17 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (w : V) : subalgebraMatrixInl ε w 1 = w := (hW d V ε w).2.1

theorem oneIdentity_94 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (w : V) : endInProof_2 ε w 1 = 1 := (hW d V ε w).2.2.1

theorem arithmeticSubmoduleMatrixEq (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (w : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε w (endInProof_2 ε w g) = subalgebraMatrixInl ε w g := ((hW d V ε w).2.2.2.2 g).2.1

noncomputable def permInProof_3 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (g : Order.DualNumberInProof (d + 2)) : Perm V where
  toFun w := subalgebraMatrixInl ε w g
  invFun w := subalgebraMatrixInl ε w g⁻¹
  left_inv w := by
    show subalgebraMatrixInl ε (subalgebraMatrixInl ε w g) g⁻¹ = w
    rw [← mulIdentity_471 hW, mul_inv_cancel, wIdentity_17 hW]
  right_inv w := by
    show subalgebraMatrixInl ε (subalgebraMatrixInl ε w g⁻¹) g = w
    rw [← mulIdentity_471 hW, inv_mul_cancel, wIdentity_17 hW]

theorem permIdentity_2 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (g : Order.DualNumberInProof (d + 2)) (w : V) :
    permInProof_3 hW ε g w = subalgebraMatrixInl ε w g := rfl

theorem permEqPow (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (g : Order.DualNumberInProof (d + 2)) (n : ℕ) (w : V) :
    (permInProof_3 hW ε g ^ n) w = subalgebraMatrixInl ε w (g ^ n) := by
  induction n generalizing w with
  | zero => simp [wIdentity_17 hW]
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, permIdentity_2, ← mulIdentity_471 hW, ← pow_succ']

theorem permEqPow_2 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (g : Order.DualNumberInProof (d + 2)) (n : ℕ)
    (w : V) : (permInProof_3 hW ε g)^[n] w = subalgebraMatrixInl ε w (g ^ n) := by
  rw [Equiv.Perm.iterate_eq_pow, permEqPow]

theorem permEqPow_3 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (g : Order.DualNumberInProof (d + 2)) (n : ℤ) (w : V) :
    (permInProof_3 hW ε g ^ n) w = subalgebraMatrixInl ε w (g ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, permEqPow]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.inv_eq_iff_eq, permEqPow, ← mulIdentity_471 hW, inv_mul_cancel,
      wIdentity_17 hW]

theorem powIdentity_175 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (g : Order.DualNumberInProof (d + 2)) (w : V)
    (h : subalgebraMatrixInl ε w g = w) (n : ℕ) : endInProof_2 ε w (g ^ n) = endInProof_2 ε w g ^ n := by
  induction n with
  | zero => simp [oneIdentity_94 hW]
  | succ n ih =>
    have hd : subalgebraMatrixInl ε w (g ^ n) = w := by
      rw [← permEqPow hW]
      exact Perm.pow_apply_eq_self_of_apply_eq_self h n
    rw [pow_succ, mulIdentity_437 hW, ih, hd, pow_succ]

theorem addEqOne_3 : cardLeAdd (∅ : Finset (Fin (d + 2))) = 1 := by
  simp [cardLeAdd, matrixNeNatAbs]

theorem pairwiseEqFilter_2 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    ∀ l : List (Fin (d + 2)), l.Pairwise (· ≤ ·) →
      l.filter (· ∈ ({j | col j < t + 1} : Finset (Fin (d + 2)))) =
        l.filter (· ∈ ({j | col j < t} : Finset (Fin (d + 2)))) ++
          l.filter (· ∈ ({j | col j = t} : Finset (Fin (d + 2)))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    have hgeImpl : ∀ b ∈ l, col a ≤ col b := fun b hb => hcol (hp.1 b hb)
    have ih := ih hp.2
    simp only [List.filter_cons, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Nat.lt_succ_iff] at ih ⊢
    by_cases h1 : col a < t
    · simp [h1, h1.le, Nat.ne_of_lt h1, ih]
    · by_cases h2 : col a = t
      · have hnil : l.filter (fun j => decide (col j < t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := hgeImpl b hb
          simp
          omega
        simp [h2, ih, hnil]
      · have h3 : ¬col a ≤ t := by omega
        simp [h1, h2, h3, ih]

theorem colIdentity_7 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    cardLeAdd ({j | col j < t + 1} : Finset (Fin (d + 2))) =
      cardLeAdd ({j | col j < t} : Finset (Fin (d + 2))) * cardLeAdd ({j | col j = t} : Finset (Fin (d + 2))) := by
  unfold cardLeAdd
  rw [pairwiseEqFilter_2 hcol t _ (List.pairwise_le_finRange _)]
  simp [matrixNeNatAbs]

theorem colEqUniv {col : Fin (d + 2) → ℕ} {T : ℕ} (hT : ∀ j, col j < T) :
    cardLeAdd ({j | col j < T} : Finset (Fin (d + 2))) = cardLeAdd univ := by
  have h : ({j | col j < T} : Finset (Fin (d + 2))) = univ := by
    ext j
    simp [hT j]
  rw [h]

theorem cardLeN_6 (hW : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} (hr : IsDiagUnivCondition ε) (u : V) (n : ℕ)
    (hn : 0 < n) (h : subalgebraMatrixInl ε u (cardLeAdd univ ^ n) = u) : Fintype.card V ≤ n := by
  classical
  have hp : IsPeriodicPt (permInProof_3 hW ε (cardLeAdd univ)) n u := by
    show _ = _
    rw [permEqPow_2]
    exact h
  have hsub : (univ : Finset V) ⊆ (range n).image (fun m => (permInProof_3 hW ε (cardLeAdd univ))^[m] u) := by
    intro x _
    obtain ⟨m, hm⟩ := hr.2 u x
    rw [mem_image]
    exact ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), by rw [hp.iterate_mod_apply, permEqPow_2, hm]⟩
  rw [← card_univ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range n).le)

theorem notClosedUniv (hW : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} (hr : IsDiagUnivCondition ε) {v : V}
    (hvImpl : ¬ClosedImpl ε univ v) (w : V) : ¬ClosedImpl ε univ w := by
  rintro ⟨m, hm, hdel⟩
  obtain ⟨n, rfl⟩ := hr.2 v w
  set δ : Order.DualNumberInProof (d + 2) := cardLeAdd univ
  set τ := permInProof_3 hW ε δ
  have hw : subalgebraMatrixInl ε (subalgebraMatrixInl ε v (δ ^ n)) (δ ^ m) = subalgebraMatrixInl ε v (δ ^ n) := by
    rw [← arithmeticSubmoduleMatrixEq hW, hdel, wIdentity_17 hW]
  have hv' : subalgebraMatrixInl ε v (δ ^ m) = v := by
    rw [← permEqPow hW, ← permEqPow hW, ← Perm.mul_apply, ← pow_add, Nat.add_comm m n, pow_add,
      Perm.mul_apply] at hw
    rw [← permEqPow hW]
    exact (τ ^ n).injective hw
  have h1 : endInProof_2 ε v (δ ^ (n + m)) = endInProof_2 ε v (δ ^ n) := by
    rw [pow_add, mulIdentity_437 hW, hdel, mul_one]
  have h2 : endInProof_2 ε v (δ ^ (n + m)) = endInProof_2 ε v (δ ^ m) * endInProof_2 ε v (δ ^ n) := by
    rw [Nat.add_comm n m, pow_add, mulIdentity_437 hW, hv']
  have h3 : endInProof_2 ε v (δ ^ m) = 1 := mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)
  exact hvImpl ⟨m, hm, h3⟩

theorem closedInProof_11 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V)
    (h : ClosedImpl ε S w) : ClosedImpl ε S (subalgebraMatrixInl ε w (cardLeAdd S)) := by
  obtain ⟨n, hn, hdel⟩ := h
  refine ⟨n, hn, ?_⟩
  have hd : subalgebraMatrixInl ε w (cardLeAdd S ^ n) = w := by rw [← arithmeticSubmoduleMatrixEq hW, hdel, wIdentity_17 hW]
  have h1 : endInProof_2 ε w (cardLeAdd S ^ (n + 1)) = endInProof_2 ε w (cardLeAdd S) := by
    rw [pow_succ, mulIdentity_437 hW, hdel, hd, one_mul]
  have h2 : endInProof_2 ε w (cardLeAdd S ^ (n + 1)) = endInProof_2 ε w (cardLeAdd S) * endInProof_2 ε (subalgebraMatrixInl ε w (cardLeAdd S)) (cardLeAdd S ^ n) := by
    rw [pow_succ', mulIdentity_437 hW]
  exact mul_left_cancel ((h2.symm.trans h1).trans (mul_one _).symm)

end Basic

end Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.submoduleMatrix_2.PairwiseLeFinRangePowApplyEqSelfOfTheory
