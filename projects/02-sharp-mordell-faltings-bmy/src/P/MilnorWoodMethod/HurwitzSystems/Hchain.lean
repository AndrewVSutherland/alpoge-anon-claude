import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

open Filter

namespace Arithmetic.MilnorWood.TranspositionSystems
open Arithmetic.MilnorWood.Order

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma valueEqZero_968 (hW : UnitCardIdentityLeastMulAutData W δ) (g : Γ) : cardIdentity_7 W g g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [cardIdentity_7, inv_mul_cancel]
  omega

private lemma valueEqZero_424 (hW : UnitCardIdentityLeastMulAutData W δ) (g : Γ) : cardIdentity_7 W 1 g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [cardIdentity_7, inv_one, one_mul]
  omega

private lemma valueEqZero_561 (hW : UnitCardIdentityLeastMulAutData W δ) (g : Γ) : cardIdentity_7 W g 1 = 0 := by
  have h1 := hW.inv 1
  have h2 := hW.inv g
  simp only [inv_one] at h1
  simp only [cardIdentity_7, mul_one]
  omega

private lemma mulInvRevInvInvEq (hW : UnitCardIdentityLeastMulAutData W δ) (g h : Γ) : cardIdentity_7 W h g = -cardIdentity_7 W g h := by
  have h1 := hW.inv (g⁻¹ * h)
  simp only [mul_inv_rev, inv_inv] at h1
  simp only [cardIdentity_7]
  omega

private lemma orderEqOne (hW : UnitCardIdentityLeastMulAutData W δ) {a b c : Γ} (hab : cardIdentity_7 W a b = 1)
    (hbc : cardIdentity_7 W b c = 1) : cardIdentity_7 W a c = 1 := by
  have ha : a ≠ 1 := by rintro rfl; rw [valueEqZero_424 hW] at hab; omega
  have hc : c ≠ 1 := by rintro rfl; rw [valueEqZero_561 hW] at hbc; omega
  have hab' : a ≠ b := by rintro rfl; rw [valueEqZero_968 hW] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [valueEqZero_968 hW] at hbc; omega
  have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
  have key : cardIdentity_7 W a c = cardIdentity_7 W a b + cardIdentity_7 W b c - cardIdentity_7 W (a⁻¹ * b) (a⁻¹ * c) := by
    simp only [cardIdentity_7, e]
    ring
  by_cases hac : a = c
  · subst hac
    rw [valueEqZero_968 hW, inv_mul_cancel, valueEqZero_561 hW] at key
    omega
  · have hne1 : a⁻¹ * b ≠ 1 := fun h => hab' (inv_mul_eq_one.mp h)
    have hne2 : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
    have hCoeffNeOneNeZero : a⁻¹ * b ≠ a⁻¹ * c := fun h => hbc' (mul_left_cancel h)
    rcases hW.unit a c ha hc hac with h | h
    · exact h
    · rcases hW.unit _ _ hne1 hne2 hCoeffNeOneNeZero with h' | h' <;> omega

end Orientation

private lemma unfoldSubgroupMem {d : ℕ} (S : Finset (Fin d)) : cardLeAdd S ∈ intermediateFieldGt S := by
  unfold cardLeAdd matrixNeNatAbs intermediateFieldGt
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem hchainInProof : ArithmeticCondition_548 := by
  intro encardEuclideanGeometry hAddIdentity_44 hchain d V _ _ ε S v h hS hoff r r' hr hVIdentity
  have hW := encardEuclideanGeometry d
  obtain ⟨-, hd1Impl, hOrientation, -, hmul⟩ := hAddIdentity_44 d V ε v
  have hcSImpl := unfoldSubgroupMem S
  obtain ⟨-, hch⟩ := hchain d V ε S v
  obtain ⟨hnc, -, hMvPolynomialEqK, logHeightLeFinrank, -⟩ := hch h hS hoff
  have hD : ∀ g, endInProof_2 ε v (cardLeAdd S ^ r * g) = endInProof_2 ε v (cardLeAdd S ^ r) * endInProof_2 ε v g := by
    intro g
    rw [(hmul _).1 g |>.2, hVIdentity]
  have hPowIdentity_949 : ∀ k : ℕ, subalgebraMatrixInl ε v (cardLeAdd S ^ (r * k)) = v := by
    intro k
    induction k with
    | zero => simpa using hd1Impl
    | succ k ih => rw [Nat.mul_succ, pow_add, ((hmul _).1 _).1, ih, hVIdentity]
  have hS' : cardLeAdd S ^ r * h ∈ intermediateFieldGt S := mul_mem (pow_mem hcSImpl r) hS
  have hoff' : subalgebraMvPolynomial ε S v (cardLeAdd S ^ r * h) := by
    intro n heq
    have e : cardLeAdd S ^ n = cardLeAdd S ^ r * cardLeAdd S ^ (n - r) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [e, hD, hD] at heq
    exact hoff (n - r) (mul_left_cancel heq)
  obtain ⟨-, -, -, -, htrImpl⟩ := hch _ hS' hoff'
  have hx0 : endInProof_2 ε v h ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, hOrientation] at this
  have hx1 : endInProof_2 ε v (cardLeAdd S ^ r * h) ≠ 1 := by
    have := hoff' 0
    rwa [zpow_zero, hOrientation] at this
  have hMulNeZeroIffIdentity : endInProof_2 ε v (cardLeAdd S ^ r * h) ≠ endInProof_2 ε v h := by
    intro heq
    rw [hD] at heq
    exact hnc ⟨r, hr, by simpa using heq⟩
  have step : ∀ k : ℕ, cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ (r * k) * h))
      (endInProof_2 ε v (cardLeAdd S ^ (r * (k + 1)) * h)) = cardIdentity_7 epsilonInProof (endInProof_2 ε v h) (endInProof_2 ε v (cardLeAdd S ^ r * h)) := by
    intro k
    have := htrImpl h hS hoff ((r * k : ℕ) : ℤ) v (by rw [zpow_natCast]; exact hPowIdentity_949 k)
    rwa [zpow_natCast, ← mul_assoc, ← pow_add, ← Nat.mul_succ] at this
  have hCardIdentityIdentity : cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ r * h)) (endInProof_2 ε v h) = 1 := by
    rcases hW.unit _ _ hx1 hx0 hMulNeZeroIffIdentity with h1 | h1
    · exact h1
    · exfalso
      have hlt : cardIdentity_7 epsilonInProof (endInProof_2 ε v h) (endInProof_2 ε v (cardLeAdd S ^ r * h)) = 1 := by
        rw [mulInvRevInvInvEq hW] at h1; omega
      have hallImpl : ∀ k : ℕ, cardIdentity_7 epsilonInProof (endInProof_2 ε v h) (endInProof_2 ε v (cardLeAdd S ^ (r * (k + 1)) * h)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hlt
        | succ k ih => exact orderEqOne hW ih ((step (k + 1)).trans hlt)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (logHeightLeFinrank h)
      have h2 := hN (r * (N + 1)) (by nlinarith)
      have h3 := hallImpl N
      rw [mulInvRevInvInvEq hW] at h2
      omega
  intro heq
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · rw [pow_zero, mul_one] at heq
    rw [heq, valueEqZero_968 hW] at hCardIdentityIdentity
    omega
  · have h2 := (hMvPolynomialEqK r' hr').2
    rw [← heq, mulInvRevInvInvEq hW] at h2
    omega

end Arithmetic.MilnorWood.TranspositionSystems
