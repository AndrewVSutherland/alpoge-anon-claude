import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private abbrev SubgroupZpowersCarrier (δ : Γ) : Type := {g : Γ // g ∉ Subgroup.zpowers δ}

private theorem valueEqZero_240 (hC : UnitCardIdentityLeastMulAutData W δ) : W 1 = 0 := by
  have h := hC.inv 1
  rw [inv_one] at h
  omega

private theorem mulInvRevInvInvEq (hC : UnitCardIdentityLeastMulAutData W δ) (g h : Γ) : cardIdentity_7 W h g = -cardIdentity_7 W g h := by
  have h1 := hC.inv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold cardIdentity_7
  omega

private theorem valueEqZero_132 (hC : UnitCardIdentityLeastMulAutData W δ) (g : Γ) : cardIdentity_7 W g g = 0 := by
  unfold cardIdentity_7
  rw [inv_mul_cancel, valueEqZero_240 hC]
  ring

private theorem addEqMul_9 (g h k : Γ) :
    cardIdentity_7 W g h + cardIdentity_7 W h k - cardIdentity_7 W g k = cardIdentity_7 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold cardIdentity_7
  rw [e]
  ring

private theorem gNeOne {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ 1 :=
  fun h => hg (h ▸ one_mem _)

private theorem gDistinct_3 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ δ⁻¹ :=
  fun h => hg (h ▸ inv_mem (Subgroup.mem_zpowers δ))

private theorem mulIdentity_1079 (hC : UnitCardIdentityLeastMulAutData W δ) (g : Γ) : W (δ⁻¹ * g * δ) = W g := by
  by_cases h1 : g = 1
  · subst h1; simp
  by_cases h2 : g = δ⁻¹
  · subst h2; simp
  have ha := hC.least (g * δ) (fun h => h2 (eq_inv_of_mul_eq_one_left h))
    (fun h => h1 (by simpa using h))
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold cardIdentity_7 at ha hb
  rw [← mul_assoc] at ha
  omega

private theorem mulIdentity_1084 (hC : UnitCardIdentityLeastMulAutData W δ) (g h : Γ) :
    cardIdentity_7 W (δ⁻¹ * g * δ) (δ⁻¹ * h * δ) = cardIdentity_7 W g h := by
  have e : (δ⁻¹ * g * δ)⁻¹ * (δ⁻¹ * h * δ) = δ⁻¹ * (g⁻¹ * h) * δ := by group
  unfold cardIdentity_7
  rw [e, mulIdentity_1079 hC, mulIdentity_1079 hC, mulIdentity_1079 hC]

private theorem mulEqOne_126 (hC : UnitCardIdentityLeastMulAutData W δ) {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    cardIdentity_7 W g (g * δ) = 1 := by
  have h1 := gNeOne hg
  have h2 := gDistinct_3 hg
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold cardIdentity_7 at hb ⊢
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  omega

private theorem mulNotMemSubgroup {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ⁻¹ * g * δ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (inv_mem (Subgroup.mem_zpowers δ))).mp
    ((mul_mem_cancel_right (Subgroup.mem_zpowers δ)).mp h))

private theorem mulNotMemSubgroup_2 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ * g * δ⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.mem_zpowers δ)).mp
    ((mul_mem_cancel_right (inv_mem (Subgroup.mem_zpowers δ))).mp h))

private theorem powNotMemSubgroup_2 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    δ ^ n * g ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n)).mp h)

private theorem powNotMemSubgroup {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    g * (δ ^ n)⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_right
    (inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n))).mp h)

private theorem isStrictTotalOrderIdentity (hC : UnitCardIdentityLeastMulAutData W δ) :
    IsStrictTotalOrder (SubgroupZpowersCarrier δ) (fun a b => cardIdentity_7 W a.1 b.1 = 1) where
  trichotomous a b hab hba := by
    by_contra hNeInProof
    rcases hC.unit a.1 b.1 (gNeOne a.2) (gNeOne b.2)
      (fun h => hNeInProof (Subtype.ext h)) with h | h
    · exact hab h
    · exact hba (by rw [mulInvRevInvInvEq hC, h]; rfl)
  irrefl a := by
    simp [valueEqZero_132 hC]
  trans a b e hab hbe := by
    have hcyc := addEqMul_9 (W := W) a.1 b.1 e.1
    have hae : a.1 ≠ e.1 := by
      intro h
      rw [← h, mulInvRevInvInvEq hC] at hbe
      omega
    have hab' : a.1 ≠ b.1 := by
      intro h
      rw [← h, valueEqZero_132 hC] at hab
      omega
    have hSubEqMvPolynomial : b.1 ≠ e.1 := by
      intro h
      rw [← h, valueEqZero_132 hC] at hbe
      omega
    have hu := hC.unit (a.1⁻¹ * b.1) (a.1⁻¹ * e.1)
      (fun h => hab' (inv_mul_eq_one.mp h)) (fun h => hae (inv_mul_eq_one.mp h))
      (fun h => hSubEqMvPolynomial (mul_left_cancel h))
    have hvImpl := hC.unit a.1 e.1 (gNeOne a.2) (gNeOne e.2) hae
    omega

theorem linearOrderLinearOrderOfSTO : ArithmeticOrderCondition_4 := by
  intro hOrdNonneg Γ _ W δ hC
  classical
  have := isStrictTotalOrderIdentity hC
  let _ : LinearOrder (SubgroupZpowersCarrier δ) := linearOrderOfSTO (fun a b => cardIdentity_7 W a.1 b.1 = 1)
  have hlt : ∀ a b : SubgroupZpowersCarrier δ, a < b ↔ cardIdentity_7 W a.1 b.1 = 1 := fun _ _ => Iff.rfl
  let z₀ : SubgroupZpowersCarrier δ → SubgroupZpowersCarrier δ := fun t => ⟨δ⁻¹ * t.1 * δ, mulNotMemSubgroup t.2⟩
  have hz₀ : StrictMono z₀ := fun a b h => by
    rw [hlt] at h ⊢
    exact (mulIdentity_1084 hC a.1 b.1).trans h
  have hsurj : Function.Surjective z₀ := fun t =>
    ⟨⟨δ * t.1 * δ⁻¹, mulNotMemSubgroup_2 t.2⟩, Subtype.ext (by simp only [z₀]; group)⟩
  let z : SubgroupZpowersCarrier δ ≃o SubgroupZpowersCarrier δ := StrictMono.orderIsoOfSurjective z₀ hz₀ hsurj
  have hMulIdentity_116 : ∀ t, (z t).1 = δ⁻¹ * t.1 * δ := fun _ => rfl
  have hiterImpl : ∀ (n : ℕ) (t : SubgroupZpowersCarrier δ), ((⇑z)^[n] t).1 = (δ ^ n)⁻¹ * t.1 * δ ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', hMulIdentity_116, ih, pow_succ]
      group
  have hdownImpl : ∀ (x : SubgroupZpowersCarrier δ) (n : ℕ),
      (⟨x.1 * (δ ^ n)⁻¹, powNotMemSubgroup x.2 n⟩ : SubgroupZpowersCarrier δ) ≤ x := by
    intro x n
    induction n with
    | zero => exact le_of_eq (Subtype.ext (by simp))
    | succ n ih =>
      refine le_trans (le_of_lt ?_) ih
      rw [hlt]
      have e : x.1 * (δ ^ n)⁻¹ = x.1 * (δ ^ (n + 1))⁻¹ * δ := by rw [pow_succ]; group
      show cardIdentity_7 W (x.1 * (δ ^ (n + 1))⁻¹) (x.1 * (δ ^ n)⁻¹) = 1
      rw [e]
      exact mulEqOne_126 hC (powNotMemSubgroup x.2 (n + 1))
  have hValuedStrictBound : ∀ s t : SubgroupZpowersCarrier δ, ∃ n : ℕ, t < (⇑z)^[n] s := by
    intro s t
    obtain ⟨n, hn⟩ := hC.algebraMapMembership_9 t.1 t.2 s.1 s.2
    refine ⟨n, ?_⟩
    let v : SubgroupZpowersCarrier δ := ⟨δ ^ n * t.1, powNotMemSubgroup_2 t.2 n⟩
    let u : SubgroupZpowersCarrier δ := ⟨v.1 * (δ ^ n)⁻¹, powNotMemSubgroup v.2 n⟩
    have hus : u < s := lt_of_le_of_lt (hdownImpl v n) ((hlt v s).mpr hn)
    have hu : (⇑z)^[n] u = t := Subtype.ext (by rw [hiterImpl]; simp only [u, v]; group)
    rw [← hu]
    exact z.strictMono.iterate n hus
  obtain ⟨c, hc, hcz, hcg⟩ := hOrdNonneg (SubgroupZpowersCarrier δ) z hValuedStrictBound
  refine ⟨c, hc, ?_, ?_⟩
  · intro s t t' ht
    have e : t' = z t := Subtype.ext (by rw [hMulIdentity_116, ht])
    rw [e, hcz]
  · intro φ hMvPolynomialNeRightNeZeroOfMul hEqInProof_52 s t s' t' hs ht
    have hmem : ∀ u : SubgroupZpowersCarrier δ, φ u.1 ∉ Subgroup.zpowers δ := by
      intro u h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      exact u.2 (Subgroup.mem_zpowers_iff.mpr ⟨k, φ.injective (by rw [map_zpow, hMvPolynomialNeRightNeZeroOfMul, hk])⟩)
    let f : SubgroupZpowersCarrier δ → SubgroupZpowersCarrier δ := fun u => ⟨φ u.1, hmem u⟩
    have hf : StrictMono f := by
      intro a b h
      rw [hlt] at h ⊢
      show cardIdentity_7 W (φ a.1) (φ b.1) = 1
      unfold cardIdentity_7 at h ⊢
      rw [← map_inv, ← map_mul, hEqInProof_52, hEqInProof_52, hEqInProof_52]
      exact h
    have hfz : ∀ u, f (z u) = z (f u) := by
      intro u
      apply Subtype.ext
      show φ (δ⁻¹ * u.1 * δ) = δ⁻¹ * φ u.1 * δ
      rw [map_mul, map_mul, map_inv, hMvPolynomialNeRightNeZeroOfMul]
    rw [show s' = f s from Subtype.ext hs, show t' = f t from Subtype.ext ht]
    exact hcg f hf hfz s t

end Arithmetic.MilnorWood.Order
