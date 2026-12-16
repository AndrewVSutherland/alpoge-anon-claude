import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems
open Arithmetic.MilnorWood.Order

local notation "δ" => cardLeAdd Finset.univ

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

private theorem unitInlEq {e : Γ} (hC : UnitCardIdentityLeastMulAutData W e) {a b : Γ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) : cardIdentity_7 W a b = 1 ∨ cardIdentity_7 W b a = 1 := by
  rcases hC.unit a b ha hb hab with h | h
  · exact Or.inl h
  · right
    rw [mulInvRevInvInvEq hC.inv]
    omega

private theorem orderEqOne {e : Γ} (hC : UnitCardIdentityLeastMulAutData W e) {a b c : Γ} (ha : a ≠ 1) (hc : c ≠ 1)
    (hab : cardIdentity_7 W a b = 1) (hbc : cardIdentity_7 W b c = 1) : cardIdentity_7 W a c = 1 := by
  have hcyc := addEqMul_9 (W := W) a b c
  have hac : a ≠ c := by
    rintro rfl
    rw [mulInvRevInvInvEq hC.inv] at hbc
    omega
  have hab' : a ≠ b := by
    rintro rfl
    rw [valueEqZero_132 hC.inv] at hab
    omega
  have hbc' : b ≠ c := by
    rintro rfl
    rw [valueEqZero_132 hC.inv] at hbc
    omega
  have hu := hC.unit (a⁻¹ * b) (a⁻¹ * c) (fun h => hab' (inv_mul_eq_one.mp h))
    (fun h => hac (inv_mul_eq_one.mp h)) (fun h => hbc' (mul_left_cancel h))
  have hvImpl := hC.unit a c ha hc hac
  omega

end Orientation

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}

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

private theorem arithmeticEq_4 (hW : ForAllDataGenCondition) (v : V) (g : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (endInProof_2 ε v g) = endInProof_2 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.2.1

private theorem gMemUniv (g : Order.DualNumberInProof (d + 2)) : g ∈ intermediateFieldGt Finset.univ := by
  unfold intermediateFieldGt
  rw [Finset.coe_univ, Set.image_univ]
  have h : Set.range (gen : Fin (d + 2) → Order.DualNumberInProof (d + 2)) =
      Set.range (PresentedGroup.of : Fin (d + 2) → Order.DualNumberInProof (d + 2)) := rfl
  rw [h, PresentedGroup.closure_range_of]
  exact Subgroup.mem_top g

private theorem uIdentity_10 (hW : ForAllDataGenCondition) (u : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε (subalgebraMatrixInl ε u g) g⁻¹ = u := by
  rw [← mulIdentity_121 hW, mul_inv_cancel, vIdentity_8 hW]

private theorem mulInvCancelEqInvOfMulEqOneRightEq (hW : ForAllDataGenCondition) (u : V) (g : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε (subalgebraMatrixInl ε u g) g⁻¹ = (endInProof_2 ε u g)⁻¹ := by
  have h := mulEqAdd_8 hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, oneIdentity_38 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem mulIdentity_811 (hW : ForAllDataGenCondition) (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (endInProof_2 ε v g * h) = endInProof_2 ε v (g * h) := by
  rw [mulEqAdd_8 hW, mulEqAdd_8 hW v g, arithmeticEq_3 hW, arithmeticEq_4 hW]

private theorem mulIdentity_782 (hW : ForAllDataGenCondition) {v : V} {g : Order.DualNumberInProof (d + 2)}
    (hg : subalgebraMatrixInl ε v g = v) (h : Order.DualNumberInProof (d + 2)) : endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε v h := by
  rw [mulEqAdd_8 hW, hg]

private theorem mulIdentity_695 (hW : ForAllDataGenCondition) {v : V} {x : Order.DualNumberInProof (d + 2)}
    (hx : subalgebraMatrixInl ε v x = v) (y z : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (x * endInProof_2 ε v y * z) = endInProof_2 ε v (x * y * z) := by
  rw [mul_assoc, mul_assoc, mulIdentity_782 hW hx, mulIdentity_782 hW hx, mulIdentity_811 hW]

private theorem uIdentityEq (hW : ForAllDataGenCondition) {v : V} {x y g : Order.DualNumberInProof (d + 2)}
    (h : endInProof_2 ε v (x * g) = endInProof_2 ε v (y * g)) : endInProof_2 ε v x = endInProof_2 ε v y := by
  have h1 : subalgebraMatrixInl ε (subalgebraMatrixInl ε v x) g = subalgebraMatrixInl ε (subalgebraMatrixInl ε v y) g := by
    rw [← mulIdentity_121 hW, ← mulIdentity_121 hW, ← arithmeticEq_3 hW v (x * g), h, arithmeticEq_3 hW]
  have hd : subalgebraMatrixInl ε v x = subalgebraMatrixInl ε v y :=
    calc subalgebraMatrixInl ε v x = subalgebraMatrixInl ε (subalgebraMatrixInl ε (subalgebraMatrixInl ε v x) g) g⁻¹ := (uIdentity_10 hW _ g).symm
      _ = subalgebraMatrixInl ε (subalgebraMatrixInl ε (subalgebraMatrixInl ε v y) g) g⁻¹ := by rw [h1]
      _ = subalgebraMatrixInl ε v y := uIdentity_10 hW _ g
  rw [mulEqAdd_8 hW, mulEqAdd_8 hW, hd] at h
  exact mul_right_cancel h

private theorem univIff_5 (hW : ForAllDataGenCondition) {v : V} {g : Order.DualNumberInProof (d + 2)} :
    subalgebraMvPolynomial ε .univ v (endInProof_2 ε v g) ↔ subalgebraMvPolynomial ε .univ v g := by
  simp only [subalgebraMvPolynomial, arithmeticEq_4 hW]

private theorem univInProof_28 (hW : ForAllDataGenCondition) {v : V} {x : Order.DualNumberInProof (d + 2)}
    (hx : subalgebraMvPolynomial ε .univ v x) (m : ℤ) : subalgebraMvPolynomial ε .univ v (x * δ ^ m) := by
  intro n hn
  apply hx (n - m)
  apply uIdentityEq hW (g := δ ^ m)
  rw [hn, ← zpow_add, sub_add_cancel]

private theorem univInProof_24 (hW : ForAllDataGenCondition) {v : V} {x : Order.DualNumberInProof (d + 2)}
    (hx : subalgebraMvPolynomial ε .univ v x) {m : ℤ} (hm : subalgebraMatrixInl ε v (δ ^ m) = v) : subalgebraMvPolynomial ε .univ v (δ ^ m * x) := by
  intro n hn
  apply hx (n - m)
  have e : endInProof_2 ε v (δ ^ n) = endInProof_2 ε v (δ ^ m) * endInProof_2 ε v (δ ^ (n - m)) := by
    rw [← mulIdentity_782 hW hm, ← zpow_add]
    congr 2
    omega
  rw [mulIdentity_782 hW hm, e] at hn
  exact mul_left_cancel hn

private theorem powEqU_3 (hW : ForAllDataGenCondition) {g : Order.DualNumberInProof (d + 2)}
    (hg : ∀ u : V, subalgebraMatrixInl ε u g = u) (m : ℤ) (u : V) : subalgebraMatrixInl ε u (g ^ m) = u := by
  have hPlaceIdentity_4 : subalgebraMatrixInl ε u g⁻¹ = u := by
    have h := uIdentity_10 hW (ε := ε) u g
    rwa [hg] at h
  induction m with
  | zero => rw [zpow_zero, vIdentity_8 hW]
  | succ n ih => rw [zpow_add_one, mulIdentity_121 hW, ih, hg]
  | pred n ih => rw [zpow_sub_one, mulIdentity_121 hW, ih, hPlaceIdentity_4]

private theorem cardEqU (hW : ForAllDataGenCondition) (hR : UnivCondition_3 ε) (u : V) :
    subalgebraMatrixInl ε u (δ ^ Fintype.card V) = u := by
  classical
  let σ : Equiv.Perm V :=
    { toFun := fun w => subalgebraMatrixInl ε w δ
      invFun := fun w => subalgebraMatrixInl ε w δ⁻¹
      left_inv := fun w => uIdentity_10 hW w _
      right_inv := fun w => by simpa using uIdentity_10 hW (ε := ε) w δ⁻¹ }
  have hpowImpl : ∀ (n : ℕ) (w : V), subalgebraMatrixInl ε w (δ ^ n) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, vIdentity_8 hW]; rfl
    | succ n ih =>
      intro w
      rw [show (δ : Order.DualNumberInProof (d + 2)) ^ (n + 1) = δ * δ ^ n from pow_succ' _ _,
        show σ ^ (n + 1) = σ ^ n * σ from pow_succ _ _, mulIdentity_121 hW, ih, Equiv.Perm.mul_apply]
      rfl
  have hColMembership : MulAction.orbit (Subgroup.zpowers σ) u = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨n, hn⟩ := hR u w
    exact ⟨⟨σ ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) n⟩, by rw [← hn, hpowImpl]; rfl⟩
  have hCardIdentity_76 : Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) = Fintype.card V :=
    Fintype.card_congr ((Set.equivOfEq hColMembership).trans (Equiv.Set.univ V))
  have hminImpl : Function.minimalPeriod (σ • ·) u = Fintype.card V := by
    rw [MulAction.minimalPeriod_eq_card, hCardIdentity_76]
  have h := (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := u)
    (n := Fintype.card V)).mpr (by rw [hminImpl])
  rw [hpowImpl]
  exact h

private theorem powEqOne_33 (orderInProof_33 : MvPolynomialReflMoveIntegerCases) {u : V} {h : Order.DualNumberInProof (d + 2)}
    (hh : subalgebraMvPolynomial ε .univ u h) {m : ℤ} (hm : 0 < m) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε u h) (endInProof_2 ε u (h * δ ^ m)) = 1 := by
  lift m to ℕ using hm.le
  rw [zpow_natCast]
  exact (((orderInProof_33 d V ε Finset.univ u).2 h (gMemUniv h) hh).2.2.1 m (by exact_mod_cast hm)).2

private theorem powEqOne_34 (orderInProof_33 : MvPolynomialReflMoveIntegerCases) {u : V} {h : Order.DualNumberInProof (d + 2)}
    (hh : subalgebraMvPolynomial ε .univ u h) (g : Order.DualNumberInProof (d + 2)) :
    ∀ᶠ n : ℕ in Filter.atTop, cardIdentity_7 epsilonInProof (endInProof_2 ε u (δ ^ n * g)) (endInProof_2 ε u h) = 1 :=
  ((orderInProof_33 d V ε Finset.univ u).2 h (gMemUniv h) hh).2.2.2.1 g

private theorem powIdentity_777 (orderInProof_33 : MvPolynomialReflMoveIntegerCases) {u : V} {g h : Order.DualNumberInProof (d + 2)}
    (hg : subalgebraMvPolynomial ε .univ u g) (hh : subalgebraMvPolynomial ε .univ u h) (n : ℤ) {w : V} (hw : subalgebraMatrixInl ε w (δ ^ n) = u) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε w (δ ^ n * g)) (endInProof_2 ε w (δ ^ n * h)) =
      cardIdentity_7 epsilonInProof (endInProof_2 ε u g) (endInProof_2 ε u h) :=
  ((orderInProof_33 d V ε Finset.univ u).2 h (gMemUniv h) hh).2.2.2.2 g (gMemUniv g) hg n w hw

private theorem powIdentity_226 (hW : ForAllDataGenCondition) (orderInProof_33 : MvPolynomialReflMoveIntegerCases)
    (hinv : ∀ g : Order.DualNumberInProof (d + 2), epsilonInProof g⁻¹ = -epsilonInProof g) {k : ℤ}
    (hk : ∀ u : V, subalgebraMatrixInl ε u (δ ^ k) = u) {v : V} {a b : Order.DualNumberInProof (d + 2)}
    (ha : endInProof_2 ε v a = a) (hao : subalgebraMvPolynomial ε .univ v a) (hb : endInProof_2 ε v b = b)
    (hab : ∀ m : ℤ, b ≠ endInProof_2 ε v (a * δ ^ m)) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε v (a * δ ^ k)) b = cardIdentity_7 epsilonInProof a b := by
  obtain ⟨w, hw⟩ : ∃ w, subalgebraMatrixInl ε v a = w := ⟨_, rfl⟩
  have hk' : subalgebraMatrixInl ε w (δ ^ (-k)) = w := by
    have h := uIdentity_10 hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hneg : endInProof_2 ε w (δ ^ (-k)) = (endInProof_2 ε w (δ ^ k))⁻¹ := by
    have h := mulInvCancelEqInvOfMulEqOneRightEq hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hPBound_8 : endInProof_2 ε w a⁻¹ = a⁻¹ := by rw [← hw, mulInvCancelEqInvOfMulEqOneRightEq hW, ha]
  have hDistBound_9 : subalgebraMatrixInl ε w a⁻¹ = v := by rw [← hw, uIdentity_10 hW]
  have hab' : endInProof_2 ε w (a⁻¹ * b) = a⁻¹ * b := by rw [mulEqAdd_8 hW, hPBound_8, hDistBound_9, hb]
  have e1 : (endInProof_2 ε v (a * δ ^ k))⁻¹ = endInProof_2 ε w (δ ^ (-k) * a⁻¹) := by
    rw [mulIdentity_782 hW hk', hneg, hPBound_8, mulEqAdd_8 hW, ha, hw, mul_inv_rev]
  have e2 : (endInProof_2 ε v (a * δ ^ k))⁻¹ * b = endInProof_2 ε w (δ ^ (-k) * (a⁻¹ * b)) := by
    rw [e1, mulIdentity_782 hW hk', mulIdentity_782 hW hk', hPBound_8, hab', mul_assoc]
  have hPrimrecSuccIdentity : subalgebraMvPolynomial ε .univ w a⁻¹ := by
    intro n hn
    rw [hPBound_8] at hn
    have hd : subalgebraMatrixInl ε w (δ ^ n) = v := by rw [← arithmeticEq_3 hW w (δ ^ n), ← hn, hDistBound_9]
    have h2 := mulInvCancelEqInvOfMulEqOneRightEq hW (ε := ε) w (δ ^ n)
    rw [hd, ← zpow_neg, ← hn, inv_inv] at h2
    exact hao (-n) (by rw [ha, h2])
  have hPrimrecSuccIdentity_2 : subalgebraMvPolynomial ε .univ w (a⁻¹ * b) := by
    intro n hn
    rw [hab'] at hn
    apply hab n
    rw [mulEqAdd_8 hW, ha, hw, ← hn, mul_inv_cancel_left]
  have step := powIdentity_777 orderInProof_33 hPrimrecSuccIdentity hPrimrecSuccIdentity_2 (-k) hk'
  rw [hPBound_8, hab', mulIdentity_462 hinv] at step
  have h3 := mulIdentity_462 hinv (endInProof_2 ε v (a * δ ^ k)) b
  rw [e2, e1, step] at h3
  omega

private theorem powEqOne_25 (hW : ForAllDataGenCondition) (orderInProof_33 : MvPolynomialReflMoveIntegerCases) {e : Order.DualNumberInProof (d + 2)}
    (hC : UnitCardIdentityLeastMulAutData epsilonInProof e) {k : ℤ} (hk : ∀ u : V, subalgebraMatrixInl ε u (δ ^ k) = u)
    {v : V} {a b : Order.DualNumberInProof (d + 2)} (ha : endInProof_2 ε v a = a) (hao : subalgebraMvPolynomial ε .univ v a)
    (hb : endInProof_2 ε v b = b) (hbo : subalgebraMvPolynomial ε .univ v b) (hab : cardIdentity_7 epsilonInProof a b = 1) :
    cardIdentity_7 epsilonInProof (endInProof_2 ε v (a * δ ^ k)) (endInProof_2 ε v (b * δ ^ k)) = 1 := by
  by_cases hrel : ∃ m : ℤ, b = endInProof_2 ε v (a * δ ^ m)
  · obtain ⟨m, hm⟩ := hrel
    have hm0 : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · exfalso
        have hba : a = endInProof_2 ε v (b * δ ^ (-m)) := by
          rw [hm, mulIdentity_811 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, ha]
        have h4 := powEqOne_33 orderInProof_33 hbo (neg_pos.mpr h)
        rw [hb, ← hba, mulInvRevInvInvEq hC.inv] at h4
        omega
      · subst h
        rw [zpow_zero, mul_one, ha] at hm
        subst hm
        rw [valueEqZero_132 hC.inv] at hab
        omega
      · exact h
    have h4 := powEqOne_33 orderInProof_33 (univInProof_28 hW hao k) hm0
    have e : endInProof_2 ε v (a * δ ^ k * δ ^ m) = endInProof_2 ε v (b * δ ^ k) := by
      rw [hm, mulIdentity_811 hW]
      congr 1
      rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm k m]
    rwa [e] at h4
  · simp only [not_exists] at hrel
    have h1 : ∀ m : ℤ, endInProof_2 ε v (b * δ ^ k) ≠ endInProof_2 ε v (a * δ ^ m) := by
      intro m hm
      apply hrel (m - k)
      rw [← hb]
      apply uIdentityEq hW (g := δ ^ k)
      rw [hm, mul_assoc, ← zpow_add, sub_add_cancel]
    have h2 : ∀ m : ℤ, a ≠ endInProof_2 ε v (b * δ ^ m) := by
      intro m hm
      apply hrel (-m)
      rw [hm, mulIdentity_811 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, hb]
    rw [powIdentity_226 hW orderInProof_33 hC.inv hk ha hao (arithmeticEq_4 hW v _) h1,
      mulInvRevInvInvEq hC.inv, powIdentity_226 hW orderInProof_33 hC.inv hk hb hbo ha h2,
      mulInvRevInvInvEq hC.inv, neg_neg, hab]

end Walks

private abbrev OrderDualNumberCarrier {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin (d + 2) → Sym2 V) (v : V) :
    Type :=
  {t : Order.DualNumberInProof (d + 2) // endInProof_2 ε v t = t ∧ subalgebraMvPolynomial ε .univ v t}

theorem chainCard : CMFieldPropertiesCondition_6 := by
  intro uniformMordellCountSharpEqRoot d V _ _ ε v hR
  have hOrdNonneg := uniformMordellCountSharpEqRoot.normalFormInProof_4
  have hNormalFormIdentity := uniformMordellCountSharpEqRoot.normalFormInProof_3
  have hW := uniformMordellCountSharpEqRoot.arithmeticCondition_4
  have skelInProof_4 := uniformMordellCountSharpEqRoot.arithmeticCondition_13
  have orderInProof_33 := uniformMordellCountSharpEqRoot.chain
  classical
  have hC : UnitCardIdentityLeastMulAutData (epsilonInProof (d := d + 2)) δ := hNormalFormIdentity d
  obtain ⟨k, hLogHeight_12⟩ : ∃ k : ℤ, (Fintype.card V : ℤ) = k := ⟨_, rfl⟩
  have hfix : ∀ (m : ℤ) (u : V), subalgebraMatrixInl ε u (δ ^ (k * m)) = u := by
    intro m u
    rw [← hLogHeight_12, zpow_mul, zpow_natCast]
    exact powEqU_3 hW (cardEqU hW hR) m u
  have hk : ∀ u : V, subalgebraMatrixInl ε u (δ ^ k) = u := fun u => by simpa using hfix 1 u
  have hk' : ∀ u : V, subalgebraMatrixInl ε u (δ ^ (-k)) = u := fun u => by simpa using hfix (-1) u
  have hkInProof : 0 < k := by
    rw [← hLogHeight_12]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hNeInProof : ∀ t : OrderDualNumberCarrier ε v, t.1 ≠ 1 := fun t h => t.2.2 0 (by rw [h, zpow_zero])
  have hIsStrictTotalOrderIdentity : IsStrictTotalOrder (OrderDualNumberCarrier ε v) (fun a b => cardIdentity_7 epsilonInProof a.1 b.1 = 1) :=
    { trichotomous := fun a b hab hba => by
        by_contra hab'
        rcases unitInlEq hC (hNeInProof a) (hNeInProof b) (fun h => hab' (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h
      irrefl := fun a h => by
        rw [valueEqZero_132 hC.inv] at h
        omega
      trans := fun a b c hab hbc => orderEqOne hC (hNeInProof a) (hNeInProof c) hab hbc }
  let _ : LinearOrder (OrderDualNumberCarrier ε v) :=
    linearOrderOfSTO (fun a b : OrderDualNumberCarrier ε v => cardIdentity_7 epsilonInProof a.1 b.1 = 1)
  have hlt : ∀ a b : OrderDualNumberCarrier ε v, a < b ↔ cardIdentity_7 epsilonInProof a.1 b.1 = 1 := fun _ _ => Iff.rfl
  have hUnivIdentity_14 : ∀ t : OrderDualNumberCarrier ε v, subalgebraMvPolynomial ε .univ v (δ ^ (-k) * t.1 * δ ^ k) := fun t => by
    rw [mul_assoc]
    exact univInProof_24 hW (univInProof_28 hW t.2.2 k) (hk' v)
  let valuationSubringValuation : OrderDualNumberCarrier ε v → OrderDualNumberCarrier ε v := fun t =>
    ⟨endInProof_2 ε v (δ ^ (-k) * t.1 * δ ^ k), arithmeticEq_4 hW _ _, (univIff_5 hW).mpr (hUnivIdentity_14 t)⟩
  have hMulIdentity_116 : ∀ t, (valuationSubringValuation t).1 = endInProof_2 ε v (δ ^ (-k) * t.1 * δ ^ k) := fun _ => rfl
  have hsplit : ∀ t : OrderDualNumberCarrier ε v,
      endInProof_2 ε v (δ ^ (-k) * t.1 * δ ^ k) = endInProof_2 ε v (δ ^ (-k) * endInProof_2 ε v (t.1 * δ ^ k)) := fun t => by
    rw [mul_assoc, mulIdentity_782 hW (hk' v), mulIdentity_782 hW (hk' v), arithmeticEq_4 hW]
  have hStrictMonoEqBy : StrictMono valuationSubringValuation := by
    intro a b hab
    rw [hlt] at hab ⊢
    rw [hMulIdentity_116, hMulIdentity_116, hsplit, hsplit, powIdentity_777 orderInProof_33 ((univIff_5 hW).mpr (univInProof_28 hW a.2.2 k))
      ((univIff_5 hW).mpr (univInProof_28 hW b.2.2 k)) (-k) (hk' v), arithmeticEq_4 hW, arithmeticEq_4 hW]
    exact powEqOne_25 hW orderInProof_33 hC hk a.2.1 a.2.2 b.2.1 b.2.2 hab
  have hSurjectiveEqBy_3 : Function.Surjective valuationSubringValuation := by
    intro t
    have hoff : subalgebraMvPolynomial ε .univ v (δ ^ k * t.1 * δ ^ (-k)) := by
      rw [mul_assoc]
      exact univInProof_24 hW (univInProof_28 hW t.2.2 (-k)) (hk v)
    refine ⟨⟨endInProof_2 ε v (δ ^ k * t.1 * δ ^ (-k)), arithmeticEq_4 hW _ _, (univIff_5 hW).mpr hoff⟩,
      Subtype.ext ?_⟩
    show endInProof_2 ε v (δ ^ (-k) * endInProof_2 ε v (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k) = t.1
    rw [mulIdentity_695 hW (hk' v)]
    have e : (δ : Order.DualNumberInProof (d + 2)) ^ (-k) * (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k = t.1 := by group
    rw [e, t.2.1]
  have hiterImpl : ∀ (n : ℕ) (t : OrderDualNumberCarrier ε v),
      (valuationSubringValuation^[n] t).1 = endInProof_2 ε v (δ ^ (k * -(n : ℤ)) * t.1 * δ ^ (k * n)) := by
    intro n
    induction n with
    | zero => intro t; simp [t.2.1]
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', hMulIdentity_116, ih, mulIdentity_695 hW (hk' v)]
      congr 1
      push_cast
      group
  have hValuedStrictBound : ∀ s t : OrderDualNumberCarrier ε v, ∃ n : ℕ, t < valuationSubringValuation^[n] s := by
    intro s t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (powEqOne_34 orderInProof_33 s.2.2 t.1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    have hp : subalgebraMatrixInl ε v (δ ^ (k * (n : ℤ))) = v := hfix _ v
    have hq : subalgebraMatrixInl ε v (δ ^ (k * -(n : ℤ))) = v := hfix _ v
    have hUnivEqBy_3 : subalgebraMvPolynomial ε .univ v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) := by
      rw [mul_assoc]
      exact univInProof_24 hW (univInProof_28 hW t.2.2 _) hp
    let t₀ : OrderDualNumberCarrier ε v := ⟨endInProof_2 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))),
      arithmeticEq_4 hW _ _, (univIff_5 hW).mpr hUnivEqBy_3⟩
    let a : OrderDualNumberCarrier ε v := ⟨endInProof_2 ε v (δ ^ (k * (n : ℤ)) * t.1), arithmeticEq_4 hW _ _,
      (univIff_5 hW).mpr (univInProof_24 hW t.2.2 hp)⟩
    have hpos : 0 < k * (n : ℤ) := mul_pos hkInProof (by omega)
    have h1 : t₀ < a := by
      rw [hlt]
      have h4 := powEqOne_33 orderInProof_33 ((univIff_5 hW).mpr hUnivEqBy_3) hpos
      rw [arithmeticEq_4 hW, mulIdentity_811 hW] at h4
      have e : endInProof_2 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ)) * δ ^ (k * (n : ℤ))) =
          endInProof_2 ε v (δ ^ (k * (n : ℤ)) * t.1) := by
        congr 1
        group
      rw [e] at h4
      exact h4
    have h2 : a < s := by
      rw [hlt]
      have hle : K ≤ Fintype.card V * n := by
        have := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [hn]
        nlinarith
      have h4 := hK _ hle
      have e : (δ : Order.DualNumberInProof (d + 2)) ^ (k * (n : ℤ)) = δ ^ (Fintype.card V * n) := by
        rw [← hLogHeight_12, ← Nat.cast_mul, zpow_natCast]
      rw [s.2.1] at h4
      show cardIdentity_7 epsilonInProof (endInProof_2 ε v (δ ^ (k * (n : ℤ)) * t.1)) s.1 = 1
      rw [e]
      exact h4
    have h3 : valuationSubringValuation^[n] t₀ = t := by
      apply Subtype.ext
      rw [hiterImpl]
      show endInProof_2 ε v (δ ^ (k * -(n : ℤ)) * endInProof_2 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) *
        δ ^ (k * (n : ℤ))) = t.1
      rw [mulIdentity_695 hW hq]
      have e : (δ : Order.DualNumberInProof (d + 2)) ^ (k * -(n : ℤ)) *
          (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) * δ ^ (k * (n : ℤ)) = t.1 := by
        group
      rw [e, t.2.1]
    rw [← h3]
    exact (hStrictMonoEqBy.iterate n) (h1.trans h2)
  let strictMonoOrderIsoOfSurjective : OrderDualNumberCarrier ε v ≃o OrderDualNumberCarrier ε v := StrictMono.orderIsoOfSurjective valuationSubringValuation hStrictMonoEqBy hSurjectiveEqBy_3
  obtain ⟨c, hc, hcz, hcg⟩ := hOrdNonneg (OrderDualNumberCarrier ε v) strictMonoOrderIsoOfSurjective hValuedStrictBound
  refine ⟨c, hc, fun s t t' ht => ?_, fun φ hφ s t s' t' hs ht => ?_⟩
  · have e : t' = strictMonoOrderIsoOfSurjective t := by
      apply Subtype.ext
      rw [ht]
      show _ = endInProof_2 ε v (δ ^ (-k) * t.1 * δ ^ k)
      rw [← hLogHeight_12, zpow_neg, zpow_natCast]
    rw [e, hcz]
  · have hclImpl := (skelInProof_4 d V ε).2.1 φ ε hφ
    have hUnivIdentity_24 : ∀ u : OrderDualNumberCarrier ε v, subalgebraMvPolynomial ε .univ v (endInProof_2 ε v (φ u.1)) := fun u =>
      (univIff_5 hW).mpr ((hclImpl.2.2 v u.1).2.mpr u.2.2)
    let f : OrderDualNumberCarrier ε v → OrderDualNumberCarrier ε v := fun u => ⟨endInProof_2 ε v (φ u.1), arithmeticEq_4 hW _ _, hUnivIdentity_24 u⟩
    have hf : StrictMono f := by
      intro a b hab
      rw [hlt] at hab ⊢
      show cardIdentity_7 epsilonInProof (endInProof_2 ε v (φ a.1)) (endInProof_2 ε v (φ b.1)) = 1
      rw [(hφ.2 v a.1).2.2 b.1, a.2.1, b.2.1]
      exact hab
    have hMvPolynomialNeRightNeZeroOfMul : ∀ m : ℤ, φ (δ ^ m) = δ ^ m := fun m => by rw [map_zpow, hφ.1]
    have hfz : ∀ u, f (strictMonoOrderIsoOfSurjective u) = strictMonoOrderIsoOfSurjective (f u) := by
      intro u
      apply Subtype.ext
      show endInProof_2 ε v (φ (endInProof_2 ε v (δ ^ (-k) * u.1 * δ ^ k))) =
        endInProof_2 ε v (δ ^ (-k) * endInProof_2 ε v (φ u.1) * δ ^ k)
      rw [mulIdentity_695 hW (hk' v),
        ((hclImpl.2.2 v (endInProof_2 ε v (δ ^ (-k) * u.1 * δ ^ k))).1 (δ ^ (-k) * u.1 * δ ^ k)).mpr
          (arithmeticEq_4 hW _ _), map_mul, map_mul, hMvPolynomialNeRightNeZeroOfMul, hMvPolynomialNeRightNeZeroOfMul]
    have mvPolynomialSubring : s' = f s := Subtype.ext hs
    have etaleLam : t' = f t := Subtype.ext ht
    rw [mvPolynomialSubring, etaleLam]
    exact hcg f hf hfz s t

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
