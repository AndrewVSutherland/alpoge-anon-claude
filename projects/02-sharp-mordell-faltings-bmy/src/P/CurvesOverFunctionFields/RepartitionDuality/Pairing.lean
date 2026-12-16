import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField

theorem comapBound {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (hC : CardInjectiveSupportMonomialPrimes)
    (P : PlaceImpl k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k)
    (hab : ∀ c, a (algebraMap k F c) = algebraMap k F (b c)) (hz : a P.aevalIff_4 ∈ P.R) {u : F}
    (hu : u ∈ P.R) : a u ∈ P.R :=
  (hC.ratFunc_11 k F P P.aevalIff_4 a b (P.evalIdentity_6 hC.ratFunc_3) hab).1.2 hz u hu

theorem pairingInProof : CombConditionCondition_5 := by
  intro evalEqPow k F _ _ _ _ X hV
  have hC := evalEqPow.aevalEqAlgebraMap
  have sigmaInProof_5 := evalEqPow.pairing
  have hM := hC.unfoldVAdd
  have hK0 := hC.ratFunc
  have hR := hC.placeCondition_2
  have hP := hC.ratFunc_3
  have hZImpl := hC.ratFunc_4
  have hI := hC.placeCondition
  have hE := hC.frameCondition
  have hO := hC.derivationCondition
  have eReal_11 := hC.ratFunc_9
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := by
    intro c h
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  have hx0 : X.x ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have htrImpl : Transcendental k X.x := by
    intro halg
    have : IsAlgClosed k := IrreducibleSubmoduleCondition.isAlgClosedInProof (F := F)
    have : FiniteDimensional k k⟮X.x⟯ := adjoin.finiteDimensional halg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮X.x⟯)).2
      ⟨X.x, mem_adjoin_simple_self k X.x⟩
    exact hnc c (congrArg Subtype.val hc).symm
  let L : EqnLocallyOpensToBaseData k F := Finsupp.mapRange (fun m : ℤ => max 0 (-m)) (by simp) (evalLePow k X.x)
  have hLP : ∀ P : PlaceImpl k F, L P = max 0 (-P.valuationIdentity X.x) := by
    intro P
    simp only [L, Finsupp.mapRange_apply, valuationIdentityIdentity_4 hZImpl hx0 P]
  have hu : ∀ P : PlaceImpl k F, ∃ u : F, u ∈ P.R ∧ X.D u ≠ 0 ∧
      P.valuationIdentity (X.D u) = 2 * max 0 (-P.valuationIdentity X.x) ∧ ∀ a : Derivation ℤ F F, a X.x = 0 → a u = 0 := by
    intro P
    by_cases hgeImpl : P.oneLeFinrank 0 X.x
    · refine ⟨X.x, (hR k F P _).2 hgeImpl, by rw [X.hD]; exact one_ne_zero, ?_, fun a ha => ha⟩
      have h0 := (P.valuationIdentityIff hx0).1 hgeImpl
      rw [X.hD, P.valuationIdentityIffExp hM, max_eq_left (by omega : -P.valuationIdentity X.x ≤ 0)]
      ring
    · have hlt : P.valuationIdentity X.x < 0 := by
        by_contra h
        exact hgeImpl (Or.inr (by omega))
      refine ⟨X.x⁻¹, (hR k F P _).2 (Or.inr (by rw [P.orderIdentity hM hx0]; omega)), ?_, ?_, ?_⟩
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0)
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, P.valuationIdentityIdentity_6 hM,
          P.orderIdentity_3 hM (inv_ne_zero hx0), P.orderIdentity hM hx0,
          max_eq_right (by omega : (0 : ℤ) ≤ -P.valuationIdentity X.x)]
        push_cast
        ring
      · intro a ha
        rw [Derivation.leibniz_inv, ha, smul_zero]
  have hKL : ∀ P : PlaceImpl k F, 0 ≤ X.K P + 2 * max 0 (-P.valuationIdentity X.x) := by
    intro P
    obtain ⟨u, hSpecEqFromSpec, hValuationEqOne, hValuationIdentityIdentity_20, -⟩ := hu P
    have hz1Impl := P.evalIdentity_6 hP
    obtain ⟨hDz, hKP⟩ := Frame.valuationIdentityDistinct hK0 hE hO eReal_11 X P hz1Impl
    let a' : Derivation ℤ F F := ((X.D P.aevalIff_4)⁻¹ • X.D).restrictScalars ℤ
    have ha' : ∀ f, a' f = (X.D P.aevalIff_4)⁻¹ * X.D f := fun f => rfl
    have hk : a' P.aevalIff_4 ∈ P.R := by
      rw [ha', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hab : ∀ c, a' (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c
      rw [ha', Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
    have h1 := comapBound hC P a' 0 hab hk hSpecEqFromSpec
    rw [hR k F P] at h1
    have hNeInProof : a' u ≠ 0 := by rw [ha']; exact mul_ne_zero (inv_ne_zero hDz) hValuationEqOne
    have h2 := (P.valuationIdentityIff hNeInProof).1 h1
    rw [ha', hM k F P _ _ (inv_ne_zero hDz) hValuationEqOne, P.orderIdentity hM hDz, hValuationIdentityIdentity_20] at h2
    rw [hKP]
    linarith
  have hq : ∀ h ∈ pImpl k (X.K - (2 : ℤ) • L), h ∈ X.R 2 0 := by
    intro h hh
    rw [hI k F] at hh
    show h ∈ pImpl k ((2 : ℤ) • X.K + 0)
    rw [hI k F]
    intro P
    have h1 := hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at h1
    simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
    exact P.leTransInProof (by linarith [hKL P]) h1
  have htermImpl : ∀ (d : Derivation ℤ k k) (a₀ : Derivation ℤ F F), RedAlgebraMapMapAlgebraMapOnFunData d a₀ → a₀ X.x = 0 →
      ∀ h ∈ pImpl k (X.K - (2 : ℤ) • L), ∀ P : PlaceImpl k F,
        X.finrankBound P (h * a₀ P.aevalIff_4 / X.D P.aevalIff_4) = 0 := by
    intro d a₀ hl ha0 h hh P
    obtain ⟨u, hSpecEqFromSpec, hValuationEqOne, hValuationIdentityIdentity_20, hau⟩ := hu P
    have hz1Impl := P.evalIdentity_6 hP
    obtain ⟨hDz, hKP⟩ := Frame.valuationIdentityDistinct hK0 hE hO eReal_11 X P hz1Impl
    let b₀ : Derivation ℤ F F := a₀ - ((a₀ P.aevalIff_4 * (X.D P.aevalIff_4)⁻¹) • X.D).restrictScalars ℤ
    have hb₀ : ∀ f, b₀ f = a₀ f - a₀ P.aevalIff_4 * (X.D P.aevalIff_4)⁻¹ * X.D f := fun f => rfl
    have hbz : b₀ P.aevalIff_4 ∈ P.R := by
      rw [hb₀, mul_assoc, inv_mul_cancel₀ hDz, mul_one, sub_self]
      exact P.R.zero_mem
    have hbc : ∀ c, b₀ (algebraMap k F c) = algebraMap k F (d c) := by
      intro c
      rw [hb₀, Derivation.map_algebraMap, mul_zero, sub_zero]
      exact hl c
    have hbu := comapBound hC P b₀ d hbc hbz hSpecEqFromSpec
    rw [hb₀, hau a₀ ha0, zero_sub] at hbu
    have hs : P.oneLeFinrank 0 (a₀ P.aevalIff_4 * (X.D P.aevalIff_4)⁻¹ * X.D u) := by
      have h1 := P.R.neg_mem _ hbu
      rw [neg_neg] at h1
      exact (hR k F P _).1 h1
    apply hC.ratFunc_16 k F X P
    have hh' := (hI k F _ h).1 hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at hh'
    have hfac : P.oneLeFinrank 0 (h / (X.D u * X.D P.aevalIff_4)) := by
      by_cases h0 : h = 0
      · exact Or.inl (by simp [h0])
      · refine Or.inr ?_
        rw [P.valuationIdentityIdentity_2 hM h0 (mul_ne_zero hValuationEqOne hDz), hM k F P _ _ hValuationEqOne hDz, hValuationIdentityIdentity_20]
        have h3 := (P.valuationIdentityIff h0).1 hh'
        linarith
    have heq : h * a₀ P.aevalIff_4 / X.D P.aevalIff_4 =
        (h / (X.D u * X.D P.aevalIff_4)) * (a₀ P.aevalIff_4 * (X.D P.aevalIff_4)⁻¹ * X.D u) * X.D P.aevalIff_4 := by
      field_simp
    rw [heq, hKP, neg_neg]
    have h4 := P.algebraMapInProof_3 hM (P.algebraMapInProof_3 hM hfac hs) ((P.valuationIdentityIff hDz).2 le_rfl)
    simpa using h4
  have hbot : ∀ h ∈ pImpl k (X.K - (2 : ℤ) • L), h = 0 := by
    intro h hh
    have hqm := hq h hh
    refine hV h hqm ?_
    intro d a hla
    obtain ⟨hlift, θ, hθ, -⟩ := sigmaInProof_5 k F X
    obtain ⟨a₀, ⟨hAlgebraMapNeZero, ha0⟩, -⟩ := hlift d 0
    have e1 : flipCondition X a h = θ d ⟨h, hqm⟩ := hθ d a hla ⟨h, hqm⟩
    have e0 : flipCondition X a₀ h = θ d ⟨h, hqm⟩ := hθ d a₀ hAlgebraMapNeZero ⟨h, hqm⟩
    rw [e1, ← e0]
    unfold flipCondition
    rw [finsum_congr (fun P => htermImpl d a₀ hAlgebraMapNeZero ha0 h hh P)]
    exact finsum_zero
  have hFinrankIdentity_16 : finrank k (pImpl k (X.K - (2 : ℤ) • L)) = 0 := by
    have h1 : pImpl k (X.K - (2 : ℤ) • L) = ⊥ := (Submodule.eq_bot_iff _).2 hbot
    rw [h1, finrank_bot]
  have hCardLeR := hC.saturationInProof k F X ((2 : ℤ) • L)
  have hAlgebraMapEqBy_2 : L.asIdealEqP = (finrank k⟮X.x⟯ F : ℤ) := by
    rw [← (hC.sumMax k F X.x hnc).2]
    unfold EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  rw [hFinrankIdentity_16, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hAlgebraMapEqBy_2] at hCardLeR
  have := hC.ratFunc_5 k F ((2 : ℤ) • L)
  have hmem : ∀ i : Fin 3, X.x ^ (i : ℕ) ∈ pImpl k ((2 : ℤ) • L) := by
    intro i
    rw [hI k F]
    intro P
    refine Or.inr ?_
    rw [P.orderIdentity_3 hM hx0]
    simp only [Finsupp.smul_apply, smul_eq_mul, hLP]
    have hi : ((i : ℕ) : ℤ) ≤ 2 := by have := i.isLt; omega
    have hi0Impl : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    rcases le_or_gt 0 (P.valuationIdentity X.x) with h | h
    · rw [max_eq_left (by omega : -P.valuationIdentity X.x ≤ 0)]
      nlinarith
    · rw [max_eq_right (by omega : (0 : ℤ) ≤ -P.valuationIdentity X.x)]
      nlinarith
  have hli : LinearIndependent k (fun i : Fin 3 => X.x ^ (i : ℕ)) := by
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval X.x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 htrImpl))
    have h2 := h1.comp (fun i : Fin 3 => (i : ℕ)) Fin.val_injective
    convert h2 using 1
    funext i
    simp [Polynomial.coe_basisMonomials]
  let v : Fin 3 → pImpl k ((2 : ℤ) • L) := fun i => ⟨X.x ^ (i : ℕ), hmem i⟩
  have hvImpl : LinearIndependent k v := LinearIndependent.of_comp (pImpl k ((2 : ℤ) • L)).subtype hli
  have h3 := hvImpl.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3
  push_cast at hCardLeR
  omega

end Arithmetic.FunctionFieldCurves.PointsImpl
