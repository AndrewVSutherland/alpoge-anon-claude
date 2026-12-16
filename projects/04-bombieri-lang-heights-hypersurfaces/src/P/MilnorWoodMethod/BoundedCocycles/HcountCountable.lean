import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

variable {d : ℕ}

private lemma genEqOrder (i : Fin d) : gen i * gen i = 1 := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma genIdentity_10 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_left (genEqOrder i)

private lemma mulIdentity_80 (u v : List (Fin d)) : matrixNeNatAbs (u ++ v) = matrixNeNatAbs u * matrixNeNatAbs v := by
  simp [matrixNeNatAbs, List.map_append, List.prod_append]

private lemma reverseIdentity_2 (l : List (Fin d)) : matrixNeNatAbs l.reverse = (matrixNeNatAbs l)⁻¹ := by
  rw [matrixNeNatAbs, matrixNeNatAbs, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, genIdentity_10]

private lemma polynomialIdentityIdentity_95 (x y : Option (Fin d)) : polynomialIdentity_2 y x = -polynomialIdentity_2 x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [polynomialIdentity_2, ← Int.sign_neg]

private lemma polynomialIdentityIdentity_24 (a : Fin d) (l : List (Fin d)) :
    toFunInvFun (a :: l) = polynomialIdentity_2 (some a) l.head? + toFunInvFun l := by
  cases l with
  | nil => simp [toFunInvFun, polynomialIdentity_2]
  | cons b t => simp [toFunInvFun]

private lemma polynomialIdentityIdentity_89 (u v : List (Fin d)) :
    toFunInvFun (u ++ v) = toFunInvFun u + polynomialIdentity_2 u.getLast? v.head? + toFunInvFun v := by
  induction u with
  | nil => simp [toFunInvFun, polynomialIdentity_2]
  | cons a t ih =>
    rw [List.cons_append, polynomialIdentityIdentity_24, ih, polynomialIdentityIdentity_24 a t]
    cases t with
    | nil => simp [toFunInvFun, polynomialIdentity_2]
    | cons b s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      ring

private lemma reverseIdentity_3 (l : List (Fin d)) : toFunInvFun l.reverse = -toFunInvFun l := by
  induction l with
  | nil => simp [toFunInvFun]
  | cons a t ih =>
    rw [List.reverse_cons, polynomialIdentityIdentity_89, ih, List.getLast?_reverse, polynomialIdentityIdentity_24 a t,
      List.head?_cons, polynomialIdentityIdentity_95 (some a) t.head?, show toFunInvFun [a] = 0 from rfl]
    ring

private lemma reverseInProof_2 {l : List (Fin d)} (h : KillingFormToSubmoduleCondition l) : KillingFormToSubmoduleCondition l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma lIdentityEq (hN : MvPolynomialHouseExpHouseData) {l : List (Fin d)} (hl : KillingFormToSubmoduleCondition l) :
    epsilonInProof (matrixNeNatAbs l) = toFunInvFun l := by
  have hs := Classical.epsilon_spec (p := fun l' => KillingFormToSubmoduleCondition l' ∧ matrixNeNatAbs l' = matrixNeNatAbs l) ⟨l, hl, rfl⟩
  obtain ⟨_, _, huniq⟩ := hN d (matrixNeNatAbs l)
  unfold epsilonInProof
  rw [(huniq _ hs).trans (huniq l ⟨hl, rfl⟩).symm]

private lemma mvPowerSeriesEqZero (l l' : List (Fin d)) :
    ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a := by
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', by simp, by simp, by simp⟩
  | cons a t ih =>
    cases l' with
    | nil => exact ⟨[], a :: t, [], by simp, by simp, by simp⟩
    | cons b t' =>
      by_cases hab : a = b
      · obtain ⟨u, v, w, h1, h2, h3⟩ := ih t'
        exact ⟨a :: u, v, w, by simp [h1], by simp [h2, hab], h3⟩
      · exact ⟨[], a :: t, b :: t', by simp, by simp, by simp [Ne.symm hab]⟩

theorem hcountCountable : CardConditionSchemeSettingCondition_3 := by
  intro hN d
  refine ⟨fun l hl => lIdentityEq hN hl, polynomialIdentityIdentity_89, ?_, mvPowerSeriesEqZero, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hN d g
    rw [← reverseIdentity_2, lIdentityEq hN (reverseInProof_2 hl), lIdentityEq hN hl, reverseIdentity_3]
  · intro u v w huv huw hvw
    have hvImpl : KillingFormToSubmoduleCondition v := (List.isChain_append.1 huv).2.1
    have hw : KillingFormToSubmoduleCondition w := (List.isChain_append.1 huw).2.1
    have hvw' : KillingFormToSubmoduleCondition (v.reverse ++ w) := by
      refine List.isChain_append.2 ⟨reverseInProof_2 hvImpl, hw, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      rintro rfl
      exact hvw x hx hy
    have hprodImpl : (matrixNeNatAbs (u ++ v))⁻¹ * matrixNeNatAbs (u ++ w) = matrixNeNatAbs (v.reverse ++ w) := by
      rw [mulIdentity_80, mulIdentity_80, mulIdentity_80, reverseIdentity_2]
      group
    unfold cardIdentity_7
    rw [hprodImpl, lIdentityEq hN huv, lIdentityEq hN huw, lIdentityEq hN hvw', polynomialIdentityIdentity_89, polynomialIdentityIdentity_89,
      polynomialIdentityIdentity_89, reverseIdentity_3, List.getLast?_reverse]
    ring

end Arithmetic.MilnorWood.Order
