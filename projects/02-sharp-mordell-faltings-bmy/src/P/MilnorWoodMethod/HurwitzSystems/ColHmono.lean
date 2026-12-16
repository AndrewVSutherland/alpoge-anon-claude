import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open TranspositionSystems

section Circular

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma orderIdentity_15 (hW : Order.UnitCardIdentityLeastMulAutData W δ) (a b : Γ) : Order.cardIdentity_7 W b a = -Order.cardIdentity_7 W a b := by
  have h := hW.inv (a⁻¹ * b)
  rw [mul_inv_rev, inv_inv] at h
  unfold Order.cardIdentity_7
  linarith

private lemma orderEqOne (hW : Order.UnitCardIdentityLeastMulAutData W δ) {a b c : Γ} (hab : Order.cardIdentity_7 W a b = 1)
    (hbc : Order.cardIdentity_7 W b c = 1) : Order.cardIdentity_7 W a c = 1 := by
  have h1 : W 1 = 0 := by
    have h := hW.inv 1
    rw [inv_one] at h
    omega
  have ha : a ≠ 1 := by
    rintro rfl
    simp [Order.cardIdentity_7, h1] at hab
  have hb : b ≠ 1 := by
    rintro rfl
    simp [Order.cardIdentity_7, h1] at hbc
  have hc : c ≠ 1 := by
    rintro rfl
    simp [Order.cardIdentity_7, h1, hW.inv] at hbc
  have hab' : a ≠ b := by
    rintro rfl
    simp [Order.cardIdentity_7, h1] at hab
  have hbc' : b ≠ c := by
    rintro rfl
    simp [Order.cardIdentity_7, h1] at hbc
  have hac : a ≠ c := by
    rintro rfl
    have := orderIdentity_15 hW a b
    omega
  have key : Order.cardIdentity_7 W a c = Order.cardIdentity_7 W a b + Order.cardIdentity_7 W b c - Order.cardIdentity_7 W (a⁻¹ * b) (a⁻¹ * c) := by
    have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
    unfold Order.cardIdentity_7
    rw [e]
    ring
  have h2 := hW.unit (a⁻¹ * b) (a⁻¹ * c) (fun e => hab' (inv_mul_eq_one.mp e))
    (fun e => hac (inv_mul_eq_one.mp e)) (fun e => hbc' (mul_left_cancel e))
  have h3 := hW.unit a c ha hc hac
  omega

private lemma aEqOrder (hW : Order.UnitCardIdentityLeastMulAutData W δ) {a b c : Γ} (h1 : a = b ∨ Order.cardIdentity_7 W a b = 1)
    (h2 : b = c ∨ Order.cardIdentity_7 W b c = 1) : a = c ∨ Order.cardIdentity_7 W a c = 1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (orderEqOne hW h1 h2)

private lemma prodIdentity_61 {G : Type} [Group G] (hW : Order.UnitCardIdentityLeastMulAutData W δ) (f : G → Γ)
    (l : List (MulAut G)) (hl : ∀ ψ ∈ l, ∀ g, f g = f (ψ g) ∨ Order.cardIdentity_7 W (f g) (f (ψ g)) = 1)
    (g : G) : f g = f (l.prod g) ∨ Order.cardIdentity_7 W (f g) (f (l.prod g)) = 1 := by
  induction l generalizing g with
  | nil => exact Or.inl (by simp)
  | cons ψ t ih =>
    rw [List.prod_cons, MulAut.mul_apply]
    exact aEqOrder hW (ih (fun ψ' hψ' => hl ψ' (List.mem_cons_of_mem _ hψ')) g)
      (hl ψ (by simp) (t.prod g))

end Circular

theorem colHmono : CMFieldPropertiesCondition_9 := by
  intro uniformMordellCountSharpEqRoot hO d V _ _ ε m col φ l hm hdvd hmono hφ hl hfix i v
  have hC := uniformMordellCountSharpEqRoot.normalFormInProof_3
  have hW := uniformMordellCountSharpEqRoot.arithmeticCondition_4
  have hN := uniformMordellCountSharpEqRoot.arithmeticCondition_23
  have hF := uniformMordellCountSharpEqRoot.arithmeticCondition_20
  by_contra hclImpl
  obtain ⟨h, hCardEqBy_2, hoff⟩ := hO d V ε (elimEqMatrix col i) v hclImpl
  have step : ∀ ψ : MulAut (Order.DualNumberInProof (d + 2)), (∃ col', Monotone col' ∧ GenColCondition col' m ψ) → ∀ g,
      endInProof_2 ε v g = endInProof_2 ε v (ψ g) ∨ Order.cardIdentity_7 Order.epsilonInProof (endInProof_2 ε v g) (endInProof_2 ε v (ψ g)) = 1 := by
    rintro ψ ⟨col', hSubmoduleIdentity_8, hψ⟩ g
    rcases (hF d V ε m col' ψ hdvd hSubmoduleIdentity_8 hψ v g).2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  have hOrder_4 : endInProof_2 ε v (φ h) = endInProof_2 ε v h := by
    have e := hfix v h
    rw [MulAut.mul_apply] at e
    rcases step φ ⟨col, hmono, hφ⟩ h with e1 | e1
    · exact e1.symm
    · rcases prodIdentity_61 (hC d) (endInProof_2 ε v) l (fun ψ hψ => step ψ (hl ψ hψ)) (φ h) with e2 | e2
      · rw [e] at e2
        exact e2
      · rw [e] at e2
        have := orderIdentity_15 (hC d) (endInProof_2 ε v h) (endInProof_2 ε v (φ h))
        omega
  have hconj : ∀ g ∈ intermediateFieldGt (elimEqMatrix col i),
      φ g = (Order.cardLeAdd (elimEqMatrix col i) ^ m)⁻¹ * g * Order.cardLeAdd (elimEqMatrix col i) ^ m := by
    intro g hg
    unfold intermediateFieldGt at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : elimEqMatrix col j = elimEqMatrix col i := by
        simp only [elimEqMatrix, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        ext k
        simp [elimEqMatrix, hj]
      rw [hφ j, hb]
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]; group
    | inv x _ hx => rw [map_inv, hx]; group
  have hpowImpl : ∀ (y : Order.DualNumberInProof (d + 2)) (n : ℕ), subalgebraMatrixInl ε v y = v → subalgebraMatrixInl ε v (y ^ n) = v := by
    intro y n hy
    induction n with
    | zero => simpa using (hW d V ε v).2.1
    | succ n ih => rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 y).1, ih, hy]
  have hx : subalgebraMatrixInl ε v (Order.cardLeAdd (elimEqMatrix col i) ^ m) = v := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    exact hpowImpl _ k ((hW d V ε v).2.2.2.2 _).2.2.2.2.1
  have hRedIdentity_4 : ∀ g, endInProof_2 ε v (Order.cardLeAdd (elimEqMatrix col i) ^ m * g) =
      endInProof_2 ε v (Order.cardLeAdd (elimEqMatrix col i) ^ m) * endInProof_2 ε v g := by
    intro g
    rw [(((hW d V ε v).2.2.2.2 _).1 g).2, hx]
  refine hN d V ε (elimEqMatrix col i) v h hCardEqBy_2 hoff m m hm hx ?_
  rw [hRedIdentity_4, ← hOrder_4, hconj h hCardEqBy_2, ← hRedIdentity_4]
  congr 1
  group

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
