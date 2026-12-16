module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {k : Type} [Field k] (ρ : F.NumberFieldFinrankCondition k)

structure RedAlgebraAlgebraMapEqData (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] where
  [algebra : Algebra (localizationAwayMap K h) T]
  algebraMap_eq : ∀ r, algebraMap (localizationAwayMap K h) T (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r)
  patch : GenData F (localizationAwayMap K h)
  subgroupGtArithmeticAction : OrderCoordCarrier F (localizationAwayMap K h) T
  funcDualNumber : OrderCarrier subgroupGtArithmeticAction
  good : OriginOrderCondition F (localizationAwayMap K h) T
  standard : patch.BaseAlgebraMapCondition subgroupGtArithmeticAction
  patchInProof : patch.FuncCoordCondition funcDualNumber
  formForms : funcDualNumber.IsAlgClosedPrimeCondition F.rank

variable {ρ}

abbrev RedAlgebraAlgebraMapEqData.cardIdentity {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : RedAlgebraAlgebraMapEqData ρ h T) : ModelInProof (F.sNeToFinset ρ) T :=
  letI := P.algebra
  { carrierInProof_5 := localizationAwayMap K h
    Lift := submoduleLeSum (localizationAwayMap K h) F.coord
    Total := T ⊗[localizationAwayMap K h] submoduleLeSum (localizationAwayMap K h) F.coord
    algebraMapToAlgebra_4 := inferInstanceAs (Algebra R (localizationAwayMap K h))
    subgroupGtArithmeticAction := P.subgroupGtArithmeticAction
    coord := IsScalarTower.toAlgHom k ρ.Red T
    hBaseEqCoord := fun r => (congrArg (fun f : localizationAwayMap K h →+* T => f (algebraMap R _ r))
      P.standard.1).trans (P.algebraMap_eq r)
    smooth := P.patch.formallySmoothInProof_2
    formallySmoothBase := P.patch.formallySmoothBase
    partDerivative := P.patch.partDerivative
    funcDualNumber := P.funcDualNumber
    formForms := P.formForms }

def OpenRedCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (k : Type) [Field k] (ρ : F.NumberFieldFinrankCondition k) (i : F.Open) (E : Fin g → F.carrierInProof_4) (h : R)
    (T : Type) [CommRing T] [Algebra ρ.Red T] (j : T →ₐ[ρ.Red] FractionRing ρ.Red),
    Function.Injective j → F.den i * F.minor E ∣ h → IsUnit (algebraMap ρ.Red T (ρ.red h)) →
      Nonempty (RedAlgebraAlgebraMapEqData ρ h T)

theorem injectiveIsLocalization (h₁ : InjectiveAlgebraMapCondition) (h₂ : OpenDenCondition_2) (h₃ : OpenRedCondition_2)
    (h₄ : LinearOrderChartCondition) (h₅ : ArithmeticAbelianHeightsCondition_411) (h₆ : OrderCarrierCondition_2) (h₇ : RankConditionInProof) :
    OpenRedCondition := by
  intro R K _ _ _ g F k _ ρ i E h T _ _ j hj hd hu
  have h0 : h ≠ 0 := by
    rintro rfl
    simpa using hu.map j
  have := (h₁ R K F.injective h h0).1
  let φ : localizationAwayMap K h →+* T := IsLocalization.Away.lift (g := (algebraMap ρ.Red T).comp ρ.red) h hu
  have hφ : ∀ r, φ (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r) :=
    fun r => IsLocalization.Away.lift_eq h hu r
  let := φ.toAlgebra
  let := ((j : T →+* FractionRing ρ.Red).comp φ).toAlgebra
  obtain ⟨π, -⟩ := h₂ R K g F i E h h0 hd
  obtain ⟨e, he⟩ := π.exists_point (FractionRing ρ.Red) (algebraMap _ _)
  have hr := h₃ R K g F k ρ i h (FractionRing ρ.Red) h0 ((dvd_mul_right _ _).trans hd) fun r =>
    (congrArg j (hφ r)).trans (j.commutes _)
  have hg : OriginOrderCondition F (localizationAwayMap K h) T := h₄ _ K _ T (FractionRing ρ.Red) F.coord F.valueNeZero_16
    F.origin F.order ⟨j, fun _ => rfl⟩ e hj he π.submoduleIdentity
    (fun c => have := π.smooth c; inferInstance) hr (π.evalEqZero_6 T)
  obtain ⟨𝒟, hMinpolyIdentity_4⟩ := h₅ R K g F _ T π hg
  obtain ⟨μ, hμ⟩ := h₆ R K g F _ T π 𝒟 hg hMinpolyIdentity_4
  exact ⟨⟨hφ, π, 𝒟, μ, hg, hMinpolyIdentity_4, hμ, h₇ R K g F _ T π 𝒟 μ hg hMinpolyIdentity_4 hμ⟩⟩

theorem mvPolynomialIdentity_226 (h₁ : InjectiveAlgebraMapCondition) (h₂ : ArithmeticAbelianHeightsCondition_108)
    (h₃ : ArithmeticAbelianHeightsCondition_161) (h₄ : ArithmeticAbelianHeightsCondition_112) (hg : 0 < g) {h h' : R} {T T' : Type}
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : RedAlgebraAlgebraMapEqData ρ h T)
    (P' : RedAlgebraAlgebraMapEqData ρ h' T') (j : T →ₐ[ρ.Red] T') (hj : Function.Injective j) (h0 : h' ≠ 0)
    (hd : h ∣ h') : ∃ φ : P.cardIdentity.ModelOnBaseAlgebraMapRedData P'.cardIdentity, ∀ w, φ.mvPolynomialInProof_36 w = j w := by
  let := P.algebra
  let := P'.algebra
  have := (h₁ R K F.injective h (ne_zero_of_dvd_ne_zero h0 hd)).1
  let β := Subalgebra.inclusion ((h₁ R K F.injective h' h0).2 h hd)
  have hβ : (j : T →+* T').comp (algebraMap (localizationAwayMap K h) T) =
      (algebraMap (localizationAwayMap K h') T').comp (β : localizationAwayMap K h →+* localizationAwayMap K h') :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => by
      simp [P.algebraMap_eq, P'.algebraMap_eq])
  obtain ⟨φ, e₁, e₂, hφ⟩ := h₂ R K g F _ T P.patch _ T' P'.patch P.subgroupGtArithmeticAction P'.subgroupGtArithmeticAction β j
    (fun _ => rfl) (RingHom.congr_fun hβ) P.standard P'.standard
  have e₃ : ∀ r, φ.onBase (algebraMap R _ r) = algebraMap R _ r := fun r => by
    rw [e₁]
    exact β.commutes r
  have e₄ : ∀ w, φ.mvPolynomialInProof_36 w = j w := RingHom.congr_fun e₂
  exact ⟨⟨φ, e₃, fun a => (e₄ _).trans (j.commutes a), fun a b hab =>
    hj ((e₄ a).symm.trans (hab.trans (e₄ b))),
    h₃ R K g F _ T P.patch _ T' P'.patch P.subgroupGtArithmeticAction P'.subgroupGtArithmeticAction P.funcDualNumber P'.funcDualNumber φ P.good
      P.standard P'.standard P.patchInProof P'.patchInProof e₃ hφ,
    h₄ R K g F _ T P.patch _ T' P'.patch P.subgroupGtArithmeticAction P'.subgroupGtArithmeticAction φ hg e₃ hφ⟩, e₄⟩

theorem algebraCardIdentity [CharZero K] (h₁ : InjectiveAlgebraMapCondition) (h₂ : IsDomainIsFractionRingCondition_3)
    (h₃ : CharZeroIsLocalizationCondition_2) (h₄ : OrderCarrierCondition) (hg : 0 < g) {h : R}
    (P : RedAlgebraAlgebraMapEqData ρ h (FractionRing ρ.Red)) (h0 : h ≠ 0) (Γ : P.cardIdentity.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun)
    (hΓ : letI := P.algebra; ScaleAlgebraMapCondition_2 (𝒟 := P.subgroupGtArithmeticAction) Γ) (t : kˣ) :
    Nonempty (P.cardIdentity.ModelRedGradeData Γ t) := by
  let := P.algebra
  have := (h₁ R K F.injective h h0).1
  obtain ⟨s, σ, hs, hσ⟩ := h₂ k ρ.Red (FractionRing ρ.Red) ρ.grade t
  let u := Units.map (algebraMap k (FractionRing ρ.Red)).toMonoidHom t
  have hu : ∀ d : ℤ, ((u ^ d : (FractionRing ρ.Red)ˣ) : FractionRing ρ.Red) =
      algebraMap k _ ((t : k) ^ d) := fun d => by simp [u]
  have hr : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap (localizationAwayMap K h) _ (algebraMap R _ r)) =
        (u : FractionRing ρ.Red) ^ d * algebraMap (localizationAwayMap K h) _ (algebraMap R _ r) := by
    intro d r hd
    rw [P.algebraMap_eq, hσ, hs d _ (ρ.hRedMemGrade d r hd), Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, map_pow]
    rfl
  obtain ⟨φ, e, hφ⟩ := h₃ R K g F _ _ P.patch P.subgroupGtArithmeticAction h Γ u σ P.standard hΓ hr
  obtain ⟨c₁, c₂⟩ := h₄ R K g F _ _ P.patch P.subgroupGtArithmeticAction P.funcDualNumber u φ hg P.good P.standard
    P.patchInProof (e ▸ hr) hφ
  rw [hu] at c₁ c₂
  refine ⟨⟨φ, s, hs, fun a => (RingHom.congr_fun e _).trans (hσ a), fun d v hvImpl => ?_, ?_, c₂⟩⟩
  · change φ.onFun (P.subgroupGtArithmeticAction.red v) = algebraMap k (FractionRing ρ.Red) _ • P.subgroupGtArithmeticAction.red v
    rw [P.standard.2.1, hφ.1 d 1 v ((hΓ.2 d v).1 hvImpl), map_one, hu, smul_tmul', smul_eq_mul]
  · have : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.sNeToFinset ρ).integerInProof_5) = 1 := by
      simp [OpenFrameMemberRedData.sNeToFinset]
    rw [this]
    exact c₁

variable (ρ) in
abbrev OpenRedCarrier : Type := {p : F.Open × (Fin g → F.carrierInProof_4) // ρ.red (F.minor p.2) ≠ 0}

def OpenRedCarrier.denMinor (a : OpenRedCarrier ρ) : R := F.den a.1.1 * F.minor a.1.2

theorem OpenRedCarrier.redNeZero (a : OpenRedCarrier ρ) : ρ.red a.denMinor ≠ 0 := by
  rw [OpenRedCarrier.denMinor, map_mul]
  exact mul_ne_zero (ρ.hRedNeZero_2 _) a.2

theorem aevalNeZero_2 (h : OpenDenCondition) {A : Type} [CommRing A] [IsDomain A] (x : R →+* A)
    (i : F.Open) (hx : x (F.den i) ≠ 0) : ∃ E, x (F.minor E) ≠ 0 := by
  obtain ⟨m, hm⟩ := h R K g F i
  by_contra! hE
  have : Ideal.span (Set.range F.minor) ≤ RingHom.ker x :=
    Ideal.span_le.2 (by rintro _ ⟨E, rfl⟩; exact hE E)
  exact pow_ne_zero m hx (by simpa using this hm)

theorem algebraMapIdentity_285 {S A : Type} (T : Type) [CommRing S] [CommRing A] [CommRing T]
    [Algebra S T] (x : S →+* A) (s : S) [IsLocalization.Away s T] (hs : IsUnit (x s)) :
    ∃ y : T →+* A, ∀ w, y (algebraMap S T w) = x w :=
  ⟨IsLocalization.Away.lift s hs, IsLocalization.Away.lift_eq s hs⟩

theorem RedAlgebraAlgebraMapEqData.split (h₁ : OrderCarrierArithmeticCondition) {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    [Algebra k T] [IsScalarTower k ρ.Red T] (P : RedAlgebraAlgebraMapEqData ρ h T) : P.cardIdentity.funcDualNumber.ArithmeticCondition :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.subgroupGtArithmeticAction P.funcDualNumber P.good P.standard P.patchInProof

theorem RedAlgebraAlgebraMapEqData.funcGtCardIdentity (h₁ : OrderCarrierCondition_3) {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] (P : RedAlgebraAlgebraMapEqData ρ h T) {A : Type}
    [Field A] (y : T →+* A) :
    (∃ e : P.cardIdentity.subgroupGtArithmeticAction.chartImpl P.cardIdentity.subgroupGtArithmeticAction.origin →+* A, ∀ w, e (algebraMap _ _ w) = y w) ∧
      ∃ β : Fin (F.sNeToFinset ρ).rank → (F.sNeToFinset ρ).Func, LinearIndependent A fun b =>
        P.cardIdentity.funcDualNumber.finrankEqLogHeight y (P.cardIdentity.subgroupGtArithmeticAction.formsInProof (P.cardIdentity.funcDualNumber.func (β b))) :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.subgroupGtArithmeticAction P.funcDualNumber P.good P.standard P.patchInProof A y
    (by simpa using (map_ne_zero (y.comp (algebraMap k T))).2 ρ.hValueNeZero_8)

theorem RedAlgebraAlgebraMapEqData.algebraMapMemCardIdentity [CharZero K] [Fintype (OpenRedCarrier ρ)] (h₁ : InjectiveAlgebraMapCondition)
    (h₂ : IsDomainIsFractionRingCondition_3) (h₃ : CharZeroIsLocalizationCondition_2) (h₄ : OrderCarrierCondition) (h₅ : CharZeroIsLocalizationCondition)
    (h₆ : ScaleAlgebraMapCondition) (hg : 0 < g)
    (G : RedAlgebraAlgebraMapEqData ρ (∏ a : OpenRedCarrier ρ, a.denMinor) (FractionRing ρ.Red))
    (h0 : ∏ a : OpenRedCarrier ρ, a.denMinor ≠ 0) : ∃ Γ : G.cardIdentity.subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun,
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
  exact ⟨Γ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.hScaleEqAlgebraMap_2 f i),
    algebraCardIdentity h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

set_option maxHeartbeats 800000 in
theorem redDenMinor_2 (h₁ : InjectiveAlgebraMapCondition) (h₂ : OpenRedCondition) (h₃ : ArithmeticAbelianHeightsCondition_108)
    (h₄ : ArithmeticAbelianHeightsCondition_161) (h₅ : ArithmeticAbelianHeightsCondition_112) (h₆ : IsDomainIsFractionRingCondition_3)
    (h₇ : CharZeroIsLocalizationCondition_2) (h₈ : OrderCarrierCondition) (h₉ : OpenDenCondition) (h₁₀ : RedIsFractionRingCondition)
    (h₁₁ : OrderCarrierArithmeticCondition) (h₁₂ : OrderCarrierCondition_3) (h₁₃ : CharZeroIsLocalizationCondition) (redInProof_17 : ScaleAlgebraMapCondition) :
    IsNoetherianRingCharZeroCondition_2 := by
  intro R K _ _ _ _ _ g hg F k _ ρ ⟨i₀⟩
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
  obtain ⟨Γ, hΓ, hs⟩ := G.algebraMapMemCardIdentity h₁ h₆ h₇ h₈ h₁₃ redInProof_17 hg hH0
  refine ⟨{
    Gen := FractionRing ρ.Red
    Index := OpenRedCarrier ρ
    Loc := Loc
    gen := G.cardIdentity
    loc := fun a => (P a).cardIdentity
    res := res
    coord_injective := IsFractionRing.injective ρ.Red _
    univLeAdd := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => ?_
    isUnitGen := fun f => hunit _ (ρ.hRedNeZero f)
    split := fun a => (P a).split h₁₁
    depInProof_18 := Γ
    hAlgebraMapMemDep := hΓ
    toAlgebraSubtype := fun t => (hs t).some }, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, hvImpl⟩ := IsLocalization.Away.surj (ρ.red (OpenRedCarrier.denMinor ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) hvImpl
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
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

end Arithmetic.AbelianHeights.MinorPatches
