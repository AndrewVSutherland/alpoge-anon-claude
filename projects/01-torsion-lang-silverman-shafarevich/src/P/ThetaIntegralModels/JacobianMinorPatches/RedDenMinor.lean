module
public import P.ThetaIntegralModels.JacobianMinorPatches.FractionRingRedCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition

open MvPolynomial PDerivationLifts Matrix Arithmetic.CharZeroOpensCondition MinorPatches

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {k : Type} [Field k] {ρ : F.NumberFieldFinrankCondition k}

theorem existsCardIdentityLetI [CharZero K] [Fintype (OpenRedCarrier ρ)] (h₁ : InjectiveAlgebraMapCondition)
    (h₂ : IsDomainIsFractionRingCondition_3) (h₃ : CharZeroIsLocalizationCondition_2) (h₄ : OrderCarrierCondition) (h₅ : CharZeroIsLocalizationCondition)
    (h₆ : ScaleAlgebraMapCondition) (hg : 0 < g)
    (G : RedAlgebraAlgebraMapEqData ρ (∏ a : OpenRedCarrier ρ, a.denMinor) (FractionRing ρ.Red))
    (h0 : ∏ a : OpenRedCarrier ρ, a.denMinor ≠ 0) : ∃ Γ : G.cardIdentity.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun,
      (letI := G.algebra; ScaleAlgebraMapCondition_2 (𝒟 := G.subgroupGtArithmeticAction) Γ) ∧
      (∀ f i, algebraMap R (localizationAwayMap K _) (F.frame f i) ∈ Γ.integerInProof_6 1) ∧
        ∀ t, Nonempty (G.cardIdentity.ModelRedGradeData Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : OpenRedCarrier ρ, a.denMinor)) =
      2 ^ e * algebraMap R K (∏ a : OpenRedCarrier ρ, a.denMinor) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.hScaleEqAlgebraMap a.1.1
      refine ⟨d + (F.integerInProof_2 + g * F.naturalInProof_5), ?_⟩
      rw [OpenRedCarrier.denMinor, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.subgroupGtArithmeticAction _ e he G.standard
  exact ⟨Γ, hΓ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.hScaleEqAlgebraMap_2 f i),
    algebraCardIdentity h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

theorem redDenMinor (h₁ : InjectiveAlgebraMapCondition) (h₂ : OpenRedCondition) (h₃ : ArithmeticAbelianHeightsCondition_108)
    (h₄ : ArithmeticAbelianHeightsCondition_161) (h₅ : ArithmeticAbelianHeightsCondition_112) (h₆ : IsDomainIsFractionRingCondition_3)
    (h₇ : CharZeroIsLocalizationCondition_2) (h₈ : OrderCarrierCondition) (h₉ : OpenDenCondition) (h₁₀ : RedIsFractionRingCondition)
    (h₁₁ : OrderCarrierArithmeticCondition) (h₁₂ : OrderCarrierCondition_3) (h₁₃ : CharZeroIsLocalizationCondition) (redInProof_17 : ScaleAlgebraMapCondition)
    (c₁ : RedDenCondition) (c₂ : RedCondition) (c₃ : FractionRingRedCondition) :
    ThetaNullHeight.IsNoetherianRingCharZeroCondition := by
  intro R K E Θ _ _ _ _ _ _ g hg F ι Λ k _ ρ ⟨i₀⟩ hHrankHform
  classical
  obtain ⟨E₀, distInProof_12⟩ := aevalNeZero_2 h₉ ρ.red i₀ (ρ.hRedNeZero_2 i₀)
  let H : R := ∏ a : OpenRedCarrier ρ, a.denMinor
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.redNeZero
  have hH0 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : OpenRedCarrier ρ, a.denMinor ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), distInProof_12⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : OpenRedCarrier ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.denMinor) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.denMinor), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : OpenRedCarrier ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.denMinor) (hunit _ a.redNeZero),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.redNeZero)).eq_iff]
  have hP := fun a : OpenRedCarrier ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.denMinor _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.denMinor))
  have P := fun a => (hP a).some
  choose res hres using fun a => mvPolynomialIdentity_226 h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) hH0
    (hdvd a)
  obtain ⟨Γ, hRed_4, hΓ, hs⟩ := existsCardIdentityLetI h₁ h₆ h₇ h₈ h₁₃ redInProof_17 hg G hH0
  have hDenEqDvdMulRight_2 : ∃ o, F.den o ∣ H := ⟨i₀, (dvd_mul_right _ _).trans (hdvd ⟨(i₀, E₀), distInProof_12⟩)⟩
  have hDenEqDvdMulRight : ∀ a : OpenRedCarrier ρ, ∃ o, F.den o ∣ a.denMinor := fun a => ⟨a.1.1, dvd_mul_right _ _⟩
  have hDivPosIdentity : ∀ a : OpenRedCarrier ρ, a.denMinor ≠ 0 := fun a h => a.redNeZero (by rw [h, map_zero])
  obtain ⟨cG, rangeConst⟩ := c₁ R K E Θ g F ι Λ k ρ H _ G hg hH0 hDenEqDvdMulRight_2 hHrankHform
  choose countablePolynomial hcP using fun a => c₁ R K E Θ g F ι Λ k ρ a.denMinor _ (P a) hg (hDivPosIdentity a) (hDenEqDvdMulRight a) hHrankHform
  have hex : ∀ z : FractionRing ρ.Red, (∀ a, ∃ w, (res a).mvPolynomialInProof_36 w = z) →
      ∃ w, G.cardIdentity.coord w = z := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => by
    obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, hvImpl⟩ := IsLocalization.Away.surj (ρ.red (OpenRedCarrier.denMinor ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) hvImpl
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  let 𝒜 : GenIndexLocRedData (F.sNeToFinset ρ) := {
    Gen := FractionRing ρ.Red
    Index := OpenRedCarrier ρ
    Loc := Loc
    gen := G.cardIdentity
    loc := fun a => (P a).cardIdentity
    res := res
    coord_injective := IsFractionRing.injective ρ.Red _
    univLeAdd := hex
    isUnitGen := fun f => hunit _ (ρ.hRedNeZero f)
    split := fun a => (P a).split h₁₁
    depInProof_18 := Γ
    hAlgebraMapMemDep := hΓ
    toAlgebraSubtype := fun t => (hs t).some }
  have hcov : BaseDimGenRedData 𝒜 Λ := {
    gen := cG
    loc := countablePolynomial
    res := fun a e => by
      change (res a).matrix *ᵥ _ = _
      rw [rangeConst, hcP a]
      exact c₂ R K E g F ι k ρ _ _ _ _ (P a) G (res a) e
    toAlgebraSubtype := fun t e => by
      change ((hs t).some).matrix *ᵥ _ = _
      rw [rangeConst]
      exact c₃ R K E g F ι k ρ H G Γ hRed_4 hHrankHform.1 t (hs t).some e }
  refine ⟨𝒜, ⟨hcov⟩, ?_, ?_⟩
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : OpenRedCarrier ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.denMinor)) := hx
    obtain ⟨y, hy⟩ := algebraMapIdentity_285 (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.denMinor) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := aevalNeZero_2 h₉ (x.comp ρ.red) i hx
    let a : OpenRedCarrier ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.denMinor)) := IsUnit.mk0 _ (by
      rw [OpenRedCarrier.denMinor, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := algebraMapIdentity_285 (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).funcGtCardIdentity h₁₂ y⟩

end Arithmetic.AbelianHeights.ThetaNullHeight.IsNoetherianRingCharZeroCondition
