import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

open Filter Arithmetic.MilnorWood.Order

namespace Arithmetic.MilnorWood.TranspositionSystems

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem valueEqZero_240 (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem mulInvRevInvInvEq (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    cardIdentity_7 W h g = -cardIdentity_7 W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold cardIdentity_7
  omega

private theorem valueEqZero_132 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : cardIdentity_7 W g g = 0 := by
  unfold cardIdentity_7
  rw [inv_mul_cancel, valueEqZero_240 hinv]
  ring

private theorem valueEqZero_424 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : cardIdentity_7 W 1 g = 0 := by
  unfold cardIdentity_7
  rw [inv_one, one_mul, valueEqZero_240 hinv]
  ring

private theorem addEqMul_9 (g h k : Γ) :
    cardIdentity_7 W g h + cardIdentity_7 W h k - cardIdentity_7 W g k = cardIdentity_7 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold cardIdentity_7
  rw [e]
  ring

private theorem mulIdentity_462 (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    cardIdentity_7 W a⁻¹ (a⁻¹ * b) = -cardIdentity_7 W a b := by
  unfold cardIdentity_7
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem oneBound_263 {e : Γ} (hC : UnitCardIdentityLeastMulAutData W e) (a b : Γ) : cardIdentity_7 W a b ≤ 1 := by
  by_cases ha : a = 1
  · subst ha
    rw [valueEqZero_424 hC.inv]
    omega
  by_cases hb : b = 1
  · subst hb
    unfold cardIdentity_7
    rw [mul_one, hC.inv, valueEqZero_240 hC.inv]
    omega
  by_cases hab : a = b
  · subst hab
    rw [valueEqZero_132 hC.inv]
    omega
  rcases hC.unit a b ha hb hab with h | h <;> omega

end Orientation

section CMFieldPropertiesImpl

variable {d : ℕ}

private theorem mulIdentity_80 (l l' : List (Fin d)) : matrixNeNatAbs (l ++ l') = matrixNeNatAbs l * matrixNeNatAbs l' := by
  simp [matrixNeNatAbs]

private theorem genEqOrder_2 (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private theorem mulIdentity_828 (y : List (Fin d)) : ∀ x : List (Fin d), KillingFormToSubmoduleCondition x → KillingFormToSubmoduleCondition y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ KillingFormToSubmoduleCondition (x₁ ++ y₂) ∧
      matrixNeNatAbs (x₁ ++ y₂) = matrixNeNatAbs x * matrixNeNatAbs y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [matrixNeNatAbs]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : KillingFormToSubmoduleCondition y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : KillingFormToSubmoduleCondition x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, mulIdentity_80, show a :: y = [a] ++ y from rfl, mulIdentity_80]
      simp only [matrixNeNatAbs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), genEqOrder_2, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [mulIdentity_80]⟩
      rw [KillingFormToSubmoduleCondition, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v hvImpl hNeInProof
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hvImpl
      subst hvImpl hNeInProof
      exact hl hu

private theorem mulEqOne_96 (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) (P x : ℕ → Order.DualNumberInProof (d + 2))
    (H : Order.DualNumberInProof (d + 2)) (L : ℕ) (hP : Function.Injective P)
    (coeffInProof_61 : ∀ n, 0 < n → cardIdentity_7 epsilonInProof (P n) H = 1) (hx : ∀ n, (existsNumberFieldFinrank (x n)).length ≤ L) :
    ∀ᶠ n in atTop, cardIdentity_7 epsilonInProof (P n * x n) H = 1 := by
  have hnfImpl : ∀ g : Order.DualNumberInProof (d + 2), KillingFormToSubmoduleCondition (existsNumberFieldFinrank g) ∧ matrixNeNatAbs (existsNumberFieldFinrank g) = g := fun g =>
    Classical.epsilon_spec (p := fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g) (hN (d + 2) g).exists
  have hlen : ∀ᶠ n in atTop, (existsNumberFieldFinrank H).length + L < (existsNumberFieldFinrank (P n)).length := by
    have hinj : Function.Injective fun n => existsNumberFieldFinrank (P n) := fun a b e => hP (by
      rw [← (hnfImpl (P a)).2, ← (hnfImpl (P b)).2]
      exact congrArg matrixNeNatAbs e)
    have hfin : {n | (existsNumberFieldFinrank (P n)).length ≤ (existsNumberFieldFinrank H).length + L}.Finite :=
      (List.finite_length_le (Fin (d + 2)) _).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    simp only [not_le] at hn
    exact hn
  filter_upwards [hlen, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨hValueEqZero_17, hpW⟩ := hnfImpl (P n)
  obtain ⟨hMultiplicityEqBy, hMinEqMinLeRight⟩ := hnfImpl H
  obtain ⟨hMulLeM, hqW⟩ := hnfImpl (x n)
  obtain ⟨-, -, -, hsplit, aMemB⟩ := hB (d + 2)
  obtain ⟨x₁, x₂, y₂, hx12, hx2, hred, hw⟩ := mulIdentity_828 (existsNumberFieldFinrank (x n)) (existsNumberFieldFinrank (P n)) hValueEqZero_17 hMulLeM
  obtain ⟨u, v', w', hp, hm, hhead⟩ := hsplit (existsNumberFieldFinrank (P n)) (existsNumberFieldFinrank H)
  have l1 := congrArg List.length hx12
  have l2Impl := congrArg List.length hm
  have expLeNorm := congrArg List.length hp
  have hxn := hx n
  simp only [List.length_append] at l1 l2Impl expLeNorm
  obtain ⟨a, v'', rfl⟩ : ∃ a v'', v' = a :: v'' := by
    cases v' with
    | nil => simp at expLeNorm; omega
    | cons a v'' => exact ⟨a, v'', rfl⟩
  have hpre : (u ++ [a]) <+: x₁ := by
    apply List.prefix_of_prefix_length_le (l₃ := existsNumberFieldFinrank (P n))
    · rw [hp]
      exact ⟨v'', by simp⟩
    · rw [hx12]
      exact List.prefix_append _ _
    · simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨t, ht⟩ := hpre
  have hxy : x₁ ++ y₂ = u ++ a :: (t ++ y₂) := by
    rw [← ht]
    simp
  have e1 := aMemB u (a :: v'') w' (hp ▸ hValueEqZero_17) (hm ▸ hMultiplicityEqBy) hhead
  have e2 := aMemB u (a :: (t ++ y₂)) w' (hxy ▸ hred) (hm ▸ hMultiplicityEqBy) fun b hb => hhead b (by simpa using hb)
  have hX : matrixNeNatAbs (u ++ a :: (t ++ y₂)) = P n * x n := by
    rw [← hxy, hw, hpW, hqW]
  calc cardIdentity_7 epsilonInProof (P n * x n) H = cardIdentity_7 epsilonInProof (matrixNeNatAbs (u ++ a :: (t ++ y₂))) (matrixNeNatAbs (u ++ w')) := by
        rw [hX, ← hm, hMinEqMinLeRight]
    _ = cardIdentity_7 epsilonInProof (matrixNeNatAbs (u ++ a :: v'')) (matrixNeNatAbs (u ++ w')) := by
        rw [e2, e1]
        rfl
    _ = cardIdentity_7 epsilonInProof (P n) H := by rw [← hp, hpW, ← hm, hMinEqMinLeRight]
    _ = 1 := coeffInProof_61 n hpos

end CMFieldPropertiesImpl

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
  {S : Finset (Fin (d + 2))}

private theorem mulIdentity_121 (hW : ForAllDataGenCondition) (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε v (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem mulEqAdd_8 (hW : ForAllDataGenCondition) (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem vIdentity_8 (hW : ForAllDataGenCondition) (v : V) : subalgebraMatrixInl ε v 1 = v := (hW d V ε v).2.1

private theorem oneIdentity_38 (hW : ForAllDataGenCondition) (v : V) : endInProof_2 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem arithmeticEq_3 (hW : ForAllDataGenCondition) (v : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε v (endInProof_2 ε v g) = subalgebraMatrixInl ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem cardEqV (hW : ForAllDataGenCondition) (v : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε v (g ^ (Fintype.card V).factorial) = v :=
  ((hW d V ε v).2.2.2.2 g).2.2.2.2.1

private theorem uIdentity_10 (hW : ForAllDataGenCondition) (u : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε (subalgebraMatrixInl ε u g) g⁻¹ = u := by
  rw [← mulIdentity_121 hW, mul_inv_cancel, vIdentity_8 hW]

private theorem mulInvCancelEqInvOfMulEqOneRightEq (hW : ForAllDataGenCondition) (u : V) (g : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε (subalgebraMatrixInl ε u g) g⁻¹ = (endInProof_2 ε u g)⁻¹ := by
  have h := mulEqAdd_8 hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, oneIdentity_38 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem powIdentity_743 (hW : ForAllDataGenCondition) (v : V) (g : Order.DualNumberInProof (d + 2)) (m n : ℤ) :
    endInProof_2 ε v (g ^ (m + n)) = endInProof_2 ε v (g ^ m) * endInProof_2 ε (subalgebraMatrixInl ε v (g ^ m)) (g ^ n) := by
  rw [zpow_add, mulEqAdd_8 hW]

private theorem unfoldSubgroupMem (S : Finset (Fin d)) : cardLeAdd S ∈ intermediateFieldGt S := by
  unfold cardLeAdd matrixNeNatAbs
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem closedInProof_11 (hW : ForAllDataGenCondition) {u : V} (hu : ClosedImpl ε S u) :
    ClosedImpl ε S (subalgebraMatrixInl ε u (cardLeAdd S)) := by
  obtain ⟨N, hN, h1⟩ := hu
  refine ⟨N, hN, ?_⟩
  have hd : subalgebraMatrixInl ε u (cardLeAdd S ^ N) = u := by rw [← arithmeticEq_3 hW, h1, vIdentity_8 hW]
  have e : endInProof_2 ε u (cardLeAdd S) * endInProof_2 ε (subalgebraMatrixInl ε u (cardLeAdd S)) (cardLeAdd S ^ N) = endInProof_2 ε u (cardLeAdd S) * 1 := by
    rw [← mulEqAdd_8 hW, ← pow_succ', pow_succ, mulEqAdd_8 hW, h1, hd, one_mul, mul_one]
  exact mul_left_cancel e

private theorem closedInProof_36 (hW : ForAllDataGenCondition) {u : V} (hu : ClosedImpl ε S u) (k : ℕ) :
    ClosedImpl ε S (subalgebraMatrixInl ε u (cardLeAdd S ^ k)) := by
  induction k with
  | zero => rwa [pow_zero, vIdentity_8 hW]
  | succ k ih =>
    rw [pow_succ, mulIdentity_121 hW]
    exact closedInProof_11 hW ih

private theorem closedInProof_31 (hW : ForAllDataGenCondition) {v : V} (m : ℤ)
    (h : ClosedImpl ε S (subalgebraMatrixInl ε v (cardLeAdd S ^ m))) : ClosedImpl ε S v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at h
    have hK := Nat.factorial_pos (Fintype.card V)
    have hle : k ≤ k * (Fintype.card V).factorial := Nat.le_mul_of_pos_right k hK
    have e : subalgebraMatrixInl ε (subalgebraMatrixInl ε v (cardLeAdd S ^ k)) (cardLeAdd S ^ (k * (Fintype.card V).factorial - k)) = v := by
      rw [← mulIdentity_121 hW, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, cardEqV hW]
    have := closedInProof_36 hW h (k * (Fintype.card V).factorial - k)
    rwa [e] at this
  · have e : subalgebraMatrixInl ε (subalgebraMatrixInl ε v (cardLeAdd S ^ (-(k : ℤ)))) (cardLeAdd S ^ k) = v := by
      rw [← mulIdentity_121 hW, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, vIdentity_8 hW]
    have := closedInProof_36 hW h k
    rwa [e] at this

private theorem powDistinct_28 (hW : ForAllDataGenCondition) {v : V} (hvImpl : ¬ClosedImpl ε S v) {m n : ℤ} (hmn : m < n) :
    endInProof_2 ε v (cardLeAdd S ^ n) ≠ endInProof_2 ε v (cardLeAdd S ^ m) := by
  intro h'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
  have e : endInProof_2 ε v (cardLeAdd S ^ m) * endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ k) =
      endInProof_2 ε v (cardLeAdd S ^ n) := by
    rw [← mulEqAdd_8 hW, ← zpow_natCast, ← hk, ← zpow_add, show m + (n - m) = n by ring]
  apply hvImpl
  apply closedInProof_31 hW m
  exact ⟨k, by omega, mul_left_cancel (e.trans (h'.trans (mul_one _).symm))⟩

private theorem powDistinct_37 (hW : ForAllDataGenCondition) {v : V} (hvImpl : ¬ClosedImpl ε S v) {j b : ℕ} (hjb : j < b) :
    endInProof_2 ε v (cardLeAdd S ^ b) ≠ endInProof_2 ε v (cardLeAdd S ^ j) := by
  have := powDistinct_28 hW hvImpl (m := j) (n := b) (by exact_mod_cast hjb)
  rwa [zpow_natCast, zpow_natCast] at this

private theorem powEqOne_55 (hC : EpsilonUnivCondition) (hL : ProjectiveVarietiesCondition_8) (hW : ForAllDataGenCondition) {w : V}
    {h : Order.DualNumberInProof (d + 2)} (hh : h ∈ intermediateFieldGt S) (N : ℕ)
    (hNeInProof : ∀ j ≤ N, endInProof_2 ε w h ≠ endInProof_2 ε w (cardLeAdd S ^ j)) :
    ∀ n, 0 < n → n ≤ N → cardIdentity_7 epsilonInProof (endInProof_2 ε w (cardLeAdd S ^ n)) (endInProof_2 ε w h) = 1 := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ hnN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
      refine hL d V ε S w h hh ?_ ?_
      · have := hNeInProof 0 (by omega)
        rwa [pow_zero, oneIdentity_38 hW] at this
      · have := hNeInProof 1 (by omega)
        rwa [pow_one] at this
    · have ihn := ih hpos (by omega)
      have hB : endInProof_2 ε w (cardLeAdd S ^ (n + 1)) =
          endInProof_2 ε w (cardLeAdd S ^ n) * endInProof_2 ε (subalgebraMatrixInl ε w (cardLeAdd S ^ n)) (cardLeAdd S) := by
        rw [pow_succ, mulEqAdd_8 hW]
      have hH : endInProof_2 ε w h =
          endInProof_2 ε w (cardLeAdd S ^ n) * endInProof_2 ε (subalgebraMatrixInl ε w (cardLeAdd S ^ n)) ((cardLeAdd S ^ n)⁻¹ * h) := by
        rw [← mulEqAdd_8 hW, mul_inv_cancel_left]
      have hh' : (cardLeAdd S ^ n)⁻¹ * h ∈ intermediateFieldGt S :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (unfoldSubgroupMem S) n)) hh
      have hIsLeastSubsetS := hL d V ε S (subalgebraMatrixInl ε w (cardLeAdd S ^ n)) _ hh'
        (fun e => hNeInProof n (by omega) (by rw [hH, e, mul_one]))
        (fun e => hNeInProof (n + 1) hnN (by rw [hH, hB, e]))
      have hIdealIdentity_4 := addEqMul_9 (W := epsilonInProof) (endInProof_2 ε w (cardLeAdd S ^ n))
        (endInProof_2 ε w (cardLeAdd S ^ (n + 1))) (endInProof_2 ε w h)
      have e1 : (endInProof_2 ε w (cardLeAdd S ^ n))⁻¹ * endInProof_2 ε w (cardLeAdd S ^ (n + 1)) =
          endInProof_2 ε (subalgebraMatrixInl ε w (cardLeAdd S ^ n)) (cardLeAdd S) := by
        rw [hB, inv_mul_cancel_left]
      have e2 : (endInProof_2 ε w (cardLeAdd S ^ n))⁻¹ * endInProof_2 ε w h =
          endInProof_2 ε (subalgebraMatrixInl ε w (cardLeAdd S ^ n)) ((cardLeAdd S ^ n)⁻¹ * h) := by
        rw [← hH.symm, inv_mul_cancel_left]
      rw [e1, e2, hIsLeastSubsetS, ihn] at hIdealIdentity_4
      have h1 := oneBound_263 (hC d) (endInProof_2 ε w (cardLeAdd S ^ n)) (endInProof_2 ε w (cardLeAdd S ^ (n + 1)))
      have h2 := oneBound_263 (hC d) (endInProof_2 ε w (cardLeAdd S ^ (n + 1))) (endInProof_2 ε w h)
      omega

private theorem powEqOne_46 (hC : EpsilonUnivCondition) (hL : ProjectiveVarietiesCondition_8) (hW : ForAllDataGenCondition) {w : V}
    {h : Order.DualNumberInProof (d + 2)} (hh : h ∈ intermediateFieldGt S) (hoff : subalgebraMvPolynomial ε S w h) {n : ℕ} (hn : 0 < n) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε w (cardLeAdd S ^ n)) (endInProof_2 ε w h) = 1 :=
  powEqOne_55 hC hL hW hh n (fun j _ e => hoff j (by rw [e, zpow_natCast])) n hn le_rfl

private theorem powIdentity_911 (hC : EpsilonUnivCondition) (hL : ProjectiveVarietiesCondition_8) (hW : ForAllDataGenCondition) {v : V}
    {h : Order.DualNumberInProof (d + 2)} (hh : h ∈ intermediateFieldGt S) (hoff : subalgebraMvPolynomial ε S v h) (m : ℤ) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ m)) (endInProof_2 ε v h) = if 0 < m then 1 else if m = 0 then 0 else -1 := by
  split_ifs with hm hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [zpow_natCast]
    exact powEqOne_46 hC hL hW hh hoff (by omega)
  · subst hm0
    simp [oneIdentity_38 hW, valueEqZero_424 (hC d).inv]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hdu : subalgebraMatrixInl ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ (-m)) = v := by
      rw [← mulIdentity_121 hW, ← zpow_add, add_neg_cancel, zpow_zero, vIdentity_8 hW]
    have hInvFunIdentity : endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ (-m)) = (endInProof_2 ε v (cardLeAdd S ^ m))⁻¹ := by
      rw [zpow_neg]
      exact mulInvCancelEqInvOfMulEqOneRightEq hW v _
    have hh' : cardLeAdd S ^ (-m) * h ∈ intermediateFieldGt S :=
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (unfoldSubgroupMem S) _) hh
    have hdel : endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ (-m) * h) =
        (endInProof_2 ε v (cardLeAdd S ^ m))⁻¹ * endInProof_2 ε v h := by
      rw [mulEqAdd_8 hW, hInvFunIdentity, hdu]
    have hoff' : subalgebraMvPolynomial ε S (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ (-m) * h) := by
      intro j e
      apply hoff (m + j)
      rw [powIdentity_743 hW, ← e, hdel, mul_inv_cancel_left]
    have := powEqOne_46 hC hL hW hh' hoff' (n := k) (by omega)
    rw [hdel, ← zpow_natCast, ← hk, hInvFunIdentity, mulIdentity_462 (hC d).inv] at this
    omega

private theorem submoduleToEquiv (hW : ForAllDataGenCondition) {v : V} {h : Order.DualNumberInProof (d + 2)} (hoff : subalgebraMvPolynomial ε S v h) :
    subalgebraMvPolynomial ε S (subalgebraMatrixInl ε v h) h⁻¹ := by
  intro k e
  have hinv : endInProof_2 ε (subalgebraMatrixInl ε v h) h⁻¹ = (endInProof_2 ε v h)⁻¹ := mulInvCancelEqInvOfMulEqOneRightEq hW v h
  have hd : subalgebraMatrixInl ε (subalgebraMatrixInl ε v h) (cardLeAdd S ^ k) = v := by
    rw [← arithmeticEq_3 hW _ (cardLeAdd S ^ k), ← e, arithmeticEq_3 hW, uIdentity_10 hW]
  have := mulEqAdd_8 hW (ε := ε) (subalgebraMatrixInl ε v h) (cardLeAdd S ^ k) (cardLeAdd S ^ (-k))
  rw [← zpow_add, add_neg_cancel, zpow_zero, oneIdentity_38 hW, hd, ← e, hinv] at this
  exact hoff (-k) (inv_mul_eq_one.mp this.symm)

private theorem powEqOne_43 (hC : EpsilonUnivCondition) (hL : ProjectiveVarietiesCondition_8) (hW : ForAllDataGenCondition) {w : V}
    (hw : ¬ClosedImpl ε S w) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε w (cardLeAdd S ^ a)) (endInProof_2 ε w (cardLeAdd S ^ b)) = 1 :=
  powEqOne_55 hC hL hW (Subgroup.pow_mem _ (unfoldSubgroupMem S) b) (b - 1)
    (fun j hj => powDistinct_37 hW hw (by omega)) a ha (by omega)

private theorem powEqOne_47 (hC : EpsilonUnivCondition) (hL : ProjectiveVarietiesCondition_8) (hW : ForAllDataGenCondition) {v : V}
    (hvImpl : ¬ClosedImpl ε S v) {m n : ℤ} (hmn : m < n) (hs : 0 < m ∨ n < 0) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ m)) (endInProof_2 ε v (cardLeAdd S ^ n)) = 1 := by
  rcases hs with hm | hn
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (hm.trans hmn).le
    rw [zpow_natCast, zpow_natCast]
    exact powEqOne_43 hC hL hW hvImpl (by omega) (by omega)
  · have hu : ¬ClosedImpl ε S (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) := fun h => hvImpl (closedInProof_31 hW m h)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have e1 : endInProof_2 ε v (cardLeAdd S ^ m) * endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ a) =
        endInProof_2 ε v (cardLeAdd S ^ n) := by
      rw [← mulEqAdd_8 hW, ← zpow_natCast, ← ha, ← zpow_add, show m + (n - m) = n by ring]
    have e2 : endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ b) = (endInProof_2 ε v (cardLeAdd S ^ m))⁻¹ := by
      rw [← zpow_natCast, ← hb, zpow_neg]
      exact mulInvCancelEqInvOfMulEqOneRightEq hW v _
    have h1 := powEqOne_43 hC hL hW hu (a := a) (b := b) (by omega) (by omega)
    rw [e2] at h1
    have h2 := mulIdentity_462 (hC d).inv (endInProof_2 ε v (cardLeAdd S ^ m))⁻¹
      (endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ a))
    rw [inv_inv, e1] at h2
    have h3 := mulInvRevInvInvEq (hC d).inv (endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ m)) (cardLeAdd S ^ a))
      (endInProof_2 ε v (cardLeAdd S ^ m))⁻¹
    omega

end Walks

theorem ltOrGtOfNePowDistinct : ArithmeticSmoothCurveCondition := by
  intro hN hB hC hW hL d V _ _ ε S v
  refine ⟨fun hvImpl => ⟨fun m n e => ?_, fun m n hmn hs => powEqOne_47 hC hL hW hvImpl hmn hs⟩,
    fun h hh hoff => ?_⟩
  · by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
    · exact powDistinct_28 hW hvImpl hlt e.symm
    · exact powDistinct_28 hW hvImpl hlt e
  have hVInProof_68 := submoduleToEquiv hW hoff
  have hSubgroupIdentity_20 : h⁻¹ ∈ intermediateFieldGt S := Subgroup.inv_mem _ hh
  have hinv : endInProof_2 ε (subalgebraMatrixInl ε v h) h⁻¹ = (endInProof_2 ε v h)⁻¹ := mulInvCancelEqInvOfMulEqOneRightEq hW v h
  have hvImpl : ¬ClosedImpl ε S v := by
    rintro ⟨N, inlInr, h1⟩
    have := powEqOne_46 hC hL hW hh hoff inlInr
    rw [h1, valueEqZero_424 (hC d).inv] at this
    omega
  have hright : ∀ n : ℕ, 0 < n → cardIdentity_7 epsilonInProof (endInProof_2 ε v h) (endInProof_2 ε v (h * cardLeAdd S ^ n)) = 1 := by
    intro n hn
    have h1 := powEqOne_46 hC hL hW hSubgroupIdentity_20 hVInProof_68 hn
    have h2 := mulIdentity_462 (hC d).inv (endInProof_2 ε v h)⁻¹ (endInProof_2 ε (subalgebraMatrixInl ε v h) (cardLeAdd S ^ n))
    rw [inv_inv, hinv, mulInvRevInvInvEq (hC d).inv] at *
    rw [mulEqAdd_8 hW]
    omega
  refine ⟨hvImpl, ?_, fun n hn => ⟨powEqOne_46 hC hL hW hh hoff hn, hright n hn⟩, fun g => ?_,
    fun g hg hPowIdentity_221 n w hw => ?_⟩
  · rintro ⟨N, inlInr, h1⟩
    have := powEqOne_46 hC hL hW hSubgroupIdentity_20 hVInProof_68 inlInr
    rw [h1, valueEqZero_424 (hC d).inv] at this
    omega
  · have hInjectiveEqBy_2 : Function.Injective fun n : ℕ => endInProof_2 ε v (cardLeAdd S ^ n) := by
      intro a b e
      by_contra hNeInProof
      rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
      · exact powDistinct_37 hW hvImpl hlt e.symm
      · exact powDistinct_37 hW hvImpl hlt e
    have := mulEqOne_96 hN hB (fun n => endInProof_2 ε v (cardLeAdd S ^ n))
      (fun n => endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ n)) g) (endInProof_2 ε v h)
      (Finset.univ.sup fun w => (existsNumberFieldFinrank (endInProof_2 ε w g)).length) hInjectiveEqBy_2
      (fun n hn => powEqOne_46 hC hL hW hh hoff hn)
      (fun n => Finset.le_sup (f := fun w => (existsNumberFieldFinrank (endInProof_2 ε w g)).length) (Finset.mem_univ _))
    filter_upwards [this] with n hn
    rwa [mulEqAdd_8 hW]
  · have eg : endInProof_2 ε w (cardLeAdd S ^ n * g) = endInProof_2 ε w (cardLeAdd S ^ n) * endInProof_2 ε v g := by
      rw [mulEqAdd_8 hW, hw]
    have submoduleGt_4 : endInProof_2 ε w (cardLeAdd S ^ n * h) = endInProof_2 ε w (cardLeAdd S ^ n) * endInProof_2 ε v h := by
      rw [mulEqAdd_8 hW, hw]
    have hQ : (endInProof_2 ε w (cardLeAdd S ^ n))⁻¹ = endInProof_2 ε v (cardLeAdd S ^ (-n)) := by
      rw [← hw, zpow_neg]
      exact (mulInvCancelEqInvOfMulEqOneRightEq hW w _).symm
    have hIdealIdentity_4 := addEqMul_9 (W := epsilonInProof) (endInProof_2 ε w (cardLeAdd S ^ n))
      (endInProof_2 ε w (cardLeAdd S ^ n) * endInProof_2 ε v g) (endInProof_2 ε w (cardLeAdd S ^ n) * endInProof_2 ε v h)
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at hIdealIdentity_4
    have hg' := mulIdentity_462 (hC d).inv (endInProof_2 ε w (cardLeAdd S ^ n))⁻¹ (endInProof_2 ε v g)
    have hh' := mulIdentity_462 (hC d).inv (endInProof_2 ε w (cardLeAdd S ^ n))⁻¹ (endInProof_2 ε v h)
    rw [inv_inv, hQ, powIdentity_911 hC hL hW hg hPowIdentity_221] at hg'
    rw [inv_inv, hQ, powIdentity_911 hC hL hW hh hoff] at hh'
    rw [eg, submoduleGt_4]
    omega

end Arithmetic.MilnorWood.TranspositionSystems
