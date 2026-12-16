import P.SiegelThetaBounds.ThetaCharacteristics.ColIdentityInl
import P.SiegelThetaBounds.ThetaCharacteristics.ZpowMulDvdSum
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.R (algebraicIndependentIffLinear isOpenLtContinuousConst mulGt_13 subGt_10 powGt_15 analyticOnNhdConstIsOpenLtGt orderBound valuationLtOne_45 isUnitIdentity subringIdentityEqOne)

theorem coeffMembershipIdentity_15 {a b : matrixSymplecticGroup (g + r) ℤ} (ha : ∀ j, a *ᵥ low ℤ g j = low ℤ g j)
    (hb : ∀ j, b (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) : coeffMembership (a * b) = coeffMembership a * coeffMembership b := by
  have cn : ∀ (i : Fin g) (k : Fin r), Fin.castAdd r i ≠ Fin.natAdd g k := fun i k e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  ext i j
  have h1 : ∀ k, a (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (.inl (Fin.natAdd g k)) = 0 := fun k => by
    have := congrFun (ha k) (Sum.map (Fin.castAdd r) (Fin.castAdd r) i)
    rw [low, mulVec_single_one, Pi.single_eq_of_ne (by rcases i with i | i <;> simp [cn])] at this
    exact this
  have h2 : ∀ k, b (.inr (Fin.natAdd g k)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j) = 0 := fun k => by
    rw [hb, Pi.single_eq_of_ne (by rcases j with j | j <;> simp [cn])]
  simp only [coeffMembership, submatrix_apply, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Sum.map_inl, Sum.map_inr]
theorem matrixInProof_774 (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M) {γ : submoduleAddSubmonoid (g + r)} (h : mvPolynomialInProof_2 M γ) (L : ℕ) : matrixInProof_40 L γ.1 :=
  (hA g r M lw (fun _ => ⟨0, mPos lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
theorem valuationLeT (l : submoduleFrame) (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M) {γ δ : submoduleAddSubmonoid (g + r)} (h : mvPolynomialInProof_2 M γ) (h' : mvPolynomialInProof_2 M δ) : mvPolynomialInProof_2 M (γ * δ) :=
  ⟨mul_mem h.1 h'.1, ThetaGaloisAction.subalgebraIffIdeal.2 (by
    rw [Submonoid.coe_mul, coeffMembershipIdentity_15 (baseVarInProof_2 l h.1) fun j => ((matrixInProof_774 hA lw h' 1).2.2 j).1, map_mul, ThetaGaloisAction.subalgebraIffIdeal.1 h.2,
      ThetaGaloisAction.subalgebraIffIdeal.1 h'.2, ← map_mul, mul_one])⟩
theorem mvPolynomialIdentity_610 (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M) (c₀ : toLexInProof g M) {γ : submoduleAddSubmonoid (g + r)} (h : mvPolynomialInProof_2 M γ) {L : ℕ} (hL : 0 < L) : ∃ k : ℕ,
    ∀ T ∈ detEqUniv g r, OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ a, mulNotMemNonunits L c₀ T a = ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k * mulNotMemNonunits L c₀ (arithmeticActionImpl γ.1 T) (γ.1 *ᵥ a) :=
  let ⟨_, _, k, hk⟩ := hA g r M lw c₀ γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)
  ⟨k, fun T h1 h2 => (hk T h1 h2 L hL).1⟩
theorem tendstoGtAtTop_88 (b1Impl : B1Impl) {β : ℂ → Pt (g + r)} {b : Pt (g + r)} (h : TendstoAtTopCondition β b) {c₀ : toLexInProof g M}
    (h0 : OptimalSubvarieties.co M b (none, c₀) ≠ 0) (L : ℕ) (a : LtImpl (g + r)) :
    Tendsto (fun t : ℝ => mulNotMemNonunits L c₀ (β (t * I)) a) atTop (𝓝 (mulNotMemNonunits L c₀ b a)) :=
  (tendstoGtAtTop_85 b1Impl h _).div (tendstoGtAtTop_85 b1Impl h _) h0

set_option maxHeartbeats 600000 in
theorem evalIffColIdentity (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (l : submoduleFrame) (b1Impl : B1Impl) (hM : MBImpl) (matrixCastPos : SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation) (hA : SubgroupCoreConditionCondition_2) (H : MatrixCoreConditionCondition) (adjoinIffSubmodule : OddValuationSubringCondition)
    (hi : ValuationSubringValueGroupCondition) : CharZeroIsAlgClosedCondition_46 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y MatrixCenDecData 𝒮 Γ ρ s y k β mapsToIdentity R i γ κ u₀ O p n₀ 𝓗 D C P o evalIff_4 colIdentity lp LowGenExceptionalUncurryData
    castAddInProof_13 q
  have matrixIdentity_5 := l.lieCondition
  have M0 := mPos lw
  have hLeOfDvdIdentity_7 := Nat.le_of_dvd M0 lw.1
  have idealMvPolynomial_2 : Odd (p ^ n₀) := (lp.odd_of_ne_two (by omega)).pow
  have isRelPrimeBind : ∀ x : ℤ, 0 < x → x < p → IsCoprime x (p ^ n₀ : ℕ) := fun x h1 h2 => by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 lp).coprime_iff_not_dvd.2 fun d => absurd (Int.le_of_dvd h1 d)
      (not_le.2 h2)).symm.pow_right
  generalize p ^ n₀ = L at *
  have hLNonneg := idealMvPolynomial_2.pos
  have B := P.colIdentity i
  have B' : AnalyticOnNhdSubfieldCondition 𝒮 s y fun u => inrIdentity γ.1 (β i u) := ⟨fun u hu => (AnalyticAt.comp (g := submoduleInProof_13 γ.1)
      (f := fun u => (β i u).1) ((withReducibleInProof_5 _ _).2 _ ((C.comapIffValuation.evalEqFderiv.mem _ (B.2 u hu)).2 _ γ.2)).1
      (analyticAt_fst.comp (B.1 u hu))).prod (analyticAt_snd.comp (B.1 u hu)),
    fun u hu => C.comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers _ γ.2 _ (B.2 u hu)⟩
  obtain ⟨e₀, he₀⟩ := powMemSubring_2 hi lw D C
  have mulIdentity_9 : Differentiable ℂ fun u => (s : ℂ) * ex u := by unfold ex; fun_prop
  have hIsLeftBound : ∀ {β : ℂ → ZModTailDistSigData (subgroupEquiv g r) (Fin m)}, AnalyticOnNhdSubfieldCondition 𝒮 s y β → ∀ j a E, submoduleInProof_39 L a → (t.isLeft ∨ e₀ r ≤ E) →
      AnalyticOnNhdPolynomialCondition s y fun u => (s * ex u) ^ E * mulNotMemNonunits L c₀ (tj j (β u).1) a := fun {β} B j a E h1 h2 =>
    algebraicIndependentIffLinear.2 ⟨fun u hu => ((mulIdentity_9.analyticAt u).pow E).mul (AnalyticAt.comp (g := fun v => mulNotMemNonunits L c₀ (tj j v) a)
      (f := fun u => (β u).1) (analyticAtGt_17 b1Impl j (condDistinct C j (B.2 u hu)).1 (condDistinct C j (B.2 u hu)).2.1 L a)
      (analyticAt_fst.comp (B.1 u hu))), fun u hu => he₀ _ (B.2 u hu) j L r E a hLNonneg (inrLeMul_2 h1) h2⟩
  have hq : (mvPolynomialEqLam s y u₀, q) ∈ 𝒮 := B'.2 _ o.1
  have h₀ := B.2 _ o.1
  obtain ⟨ty, -, natDegreeBound⟩ := subringEqMvPolynomial D C hq
  have le : ∀ i, O.valuation (q.2 i) ≤ 1 := fun i => by have := orderBound matrixCastPos o (analyticAtPiIffAnalyticAtSndGt D C B' i); exact this
  obtain ⟨t1, t2, t3Impl⟩ := condDistinct C true hq
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨realInProof_50, b, l1, l2Impl⟩ := colIdentity
    obtain ⟨c', 𝒯, valuationLtOne, -⟩ := lw.2.1 g (.inl rfl)
    obtain ⟨_, -, lc⟩ := tendstoNeCond b1Impl matrixCastPos (hM g r M c' 𝒯 valuationLtOne) D C B
    have commuteInProof_58 : q.2 I.ζ = ThetaGaloisOrbits.mvPolynomialInProof_7 M := (C.pts _ hq).1.2.2.2.2.1
    have hValuationEqOne_6 : O.valuation (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = 1 := SiegelModularVarieties.hPowIdentity_8.oneIdentity_27 _ (by positivity) (subringIdentityEqOne M0)
    have hPowIdentity_86 : ∀ k : ℕ, AnalyticOnNhdPolynomialCondition s y fun _ => ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k := fun k =>
      powGt_15 (isOpenLtContinuousConst (analyticAtPiIffAnalyticAtSndGt D C B I.ζ) fun u hu => (C.pts _ (B.2 u hu)).1.2.2.2.2.1) k
    have A0Impl : ∀ j a, submoduleInProof_39 L a → AnalyticOnNhdPolynomialCondition s y fun u => mulNotMemNonunits L c₀ (tj j (β i u).1) a := fun j a h =>
      isOpenLtContinuousConst (hIsLeftBound B j a 0 h (.inl rfl)) fun u _ => by rw [pow_zero, one_mul]
    have siImpl : mvPolynomialInProof_2 M (ρ false γ)⁻¹ := map_inv (ρ false) γ ▸ C.st false γ⁻¹
    have mulBoundInProof : mvPolynomialInProof_2 M (ρ true γ * κ * (ρ false γ)⁻¹) := valuationLeT l hA lw (valuationLeT l hA lw (C.st _ _) realInProof_50) siImpl
    obtain ⟨k₁, j1Impl⟩ := mvPolynomialIdentity_610 hA lw c₀ siImpl hLNonneg
    obtain ⟨k₂, j2Impl⟩ := mvPolynomialIdentity_610 hA lw c₀ realInProof_50 hLNonneg
    obtain ⟨k₃, hValuationSubringGtPowerSeries⟩ := mvPolynomialIdentity_610 hA lw c₀ (C.st true γ) hLNonneg
    have back : arithmeticActionImpl (ρ false γ)⁻¹.1 (tj false q.1) = tj false (β i u₀).1 := by
      have a1 := inrIdentityEqArithmeticAction withReducibleInProof_5 matrixIdentity_5 C γ⁻¹ hq false
      have a2 := mulIdentity_33 withReducibleInProof_5 C γ⁻¹ γ h₀
      rw [inv_mul_cancel] at a2
      rw [← map_inv, ← a1]
      exact congrArg (tj false) ((congrArg Prod.fst a2).symm.trans (withReducibleInProof_5 _ _).1)
    have rel : ∀ x, submoduleInProof_39 L x → O.valuation (mulNotMemNonunits L c₀ (tj false q.1) x - ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (k₁ + k₂ + k₃) *
        mulNotMemNonunits L c₀ (tj true q.1) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x hx => by
      rw [j1Impl _ (condDistinct C false hq).1 (condDistinct C false hq).2.1, back, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec,
        ← mulVec_mulVec, pow_add, mul_assoc, show tj true q.1 = _ from inrIdentityEqArithmeticAction withReducibleInProof_5 matrixIdentity_5 C γ h₀ true,
        ← hValuationSubringGtPowerSeries _ (condDistinct C true h₀).1 (condDistinct C true h₀).2.1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, hValuationEqOne_6, one_pow,
        one_mul]
      have ha := (submoduleIff_41 hA lw siImpl).2 hx
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a at ha
      have t0 := (tendstoGtAtTop_88 b1Impl l1 (lc _ _ l1).1 L a).sub
        ((tendstoGtAtTop_88 b1Impl l2Impl (lc _ _ l2Impl).1 L (κ.1 *ᵥ a)).const_mul (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k₂))
      rw [← j2Impl _ l1.1 (lc _ _ l1).1, sub_self] at t0
      have := valuationLtOne_45 matrixCastPos o (subGt_10 (A0Impl false a ha) (mulGt_13 (hPowIdentity_86 k₂) (A0Impl true _ ((submoduleIff_41 hA lw realInProof_50).2 ha)))) t0
      exact this
    rw [commuteInProof_58]
    refine ⟨?_, fun h => ⟨_, mulBoundInProof, ⟨_, rel⟩, h⟩⟩
    rintro ⟨γ', s', ⟨k', uniformBounds_27⟩, h⟩
    have h0 : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (k₁ + k₂ + k₃) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hML : (M * L : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 hLNonneg.ne')
    refine castAddInProof_13 _ _ ⟨1, isCoprime_one_left, fun _ => rfl, ?_⟩ h
    rw [one_smul]
    refine (adjoinIffSubmodule g r M L c₀ lw.1 idealMvPolynomial_2 _ t1 (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k' / ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (k₁ + k₂ + k₃)) O _ _
      (isUnitIdentity (by have := orderBound matrixCastPos o (analyticOnNhdConstIsOpenLtGt (M * L)); push_cast at this; exact this)
        (by have := orderBound matrixCastPos o (analyticOnNhdConstIsOpenLtGt (M * L)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hML))
      (by rw [map_div₀, map_pow, map_pow, hValuationEqOne_6]; simp)
      ⟨fun c => t3Impl c ▸ (O.valuation_le_one_iff _).1 (le _), U, ty.1, fun c hc =>
        t3Impl c ▸ valuationEqOne_85 (le _) (fun _ => le _) ty.2.2.1 hc⟩ (matrixInProof_774 hA lw mulBoundInProof L) (matrixInProof_774 hA lw s' L) fun x hx => ?_).1
    have := O.valuation.map_sub_lt (uniformBounds_27 x hx) (rel x hx)
    rwa [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k') h0, mul_assoc (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (k₁ + k₂ + k₃)), ← mul_sub,
      map_mul, map_pow, hValuationEqOne_6,
      one_pow, one_mul] at this
  · obtain ⟨Q, -, hQ⟩ := D.div
    have vAddRingChar : (s : ℂ) * ex u₀ = q.2 I.z * MvPolynomial.aeval q.2 Q := natDegreeBound Q hQ
    have finsuppStrictBound : (s : ℂ) * ex u₀ ≠ 0 := valueNeZero_104 C hq
    have z0 : q.2 I.z ≠ 0 := left_ne_zero_of_mul (vAddRingChar ▸ finsuppStrictBound)
    have subringInProof_25 : AnalyticOnNhdPolynomialCondition s y fun u => (s : ℂ) * ex u := algebraicIndependentIffLinear.2 ⟨fun u _ => mulIdentity_9.analyticAt u, fun u _ => IntegralClosureBounds.aMembershipSubringMembershipMem (mvPolynomialEqLam s y u) none⟩
    have equivPerm : TendstoComapCondition (fun u => (s : ℂ) * ex u) 1 := ⟨s, ofReal_ne_zero.2 P.pos.ne', tendsto_const_nhds.congr fun u => by
      rw [Rat.cast_one, one_mul, mul_div_cancel_right₀ _ (OfAssociativeAlgebraOfAssociativeTheory.valueNeZero u)]⟩
    have wz : O.valuation (s * ex u₀) ≤ O.valuation (q.2 I.z) := by
      rw [vAddRingChar, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
        (IntegralClosureBounds.aevalMemAdjoin O (fun i => (O.valuation_le_one_iff _).1 (le i)) Q))
    have g0Impl : 0 < O.valuation (s * ex u₀) := zero_lt_iff.2 ((map_ne_zero _).2 finsuppStrictBound)
    have g1 : O.valuation (s * ex u₀) ≠ 1 := (lt_of_le_of_lt wz evalIff_4).ne
    have az := analyticAtPiIffAnalyticAtSndGt D C B I.z
    obtain ⟨s₀, s0, sz⟩ := matrixCastPos _ s y _ az ⟨u₀, o.1, z0⟩
    have hValuationEqSubring : VoImpl (O.valuation (s * ex u₀)) (O.valuation (q.2 I.z)) s₀ := valuationInProof_34 o subringInProof_25 equivPerm az s0 sz
    have s1 : s₀ ≤ 1 := (o.2.2 _ _ _ _ subringInProof_25 az equivPerm sz).1 wz
    have s2 : 0 < s₀ := not_le.1 fun h => absurd evalIff_4 (not_lt.2 (by
      simpa using (o.2.2 _ _ _ _ (SiegelModularVarieties.GaloisOrbitLemmas.analyticOnNhdConstPolynomialGt s y).1 az (SiegelModularVarieties.GaloisOrbitLemmas.analyticOnNhdConstPolynomialGt s y).2 sz).2 h))
    obtain ⟨e0, e1, e2⟩ := P.mapsToIdentity i
    obtain ⟨μ, hμ⟩ := OfAssociativeAlgebraOfAssociativeTheory.addEqW (w := 0) (T := mapsToIdentity i) sz fun u a => by
      rw [e2 u a, ← Int.cast_zero, Rat.cast_intCast, OfAssociativeAlgebraOfAssociativeTheory.mulEqPow, one_mul]; rfl
    rw [add_zero] at hμ
    have mvPolynomialInProof_12 : mapsToIdentity i ≤ Y := by exact_mod_cast e1
    have valueNeZero_2 : 0 < μ := by
      have : (0 : ℚ) < μ := hμ ▸ mul_pos s2 (by exact_mod_cast e0)
      exact_mod_cast this
    have μ1 : μ ≤ mapsToIdentity i := by
      have : (μ : ℚ) ≤ mapsToIdentity i := hμ ▸ mul_le_of_le_one_left (by positivity) s1
      exact_mod_cast this
    have c2 := isRelPrimeBind 2 two_pos (by omega)
    have twoInProof : IsCoprime (-2 * μ) L := c2.neg_left.mul_left (isRelPrimeBind μ valueNeZero_2 (by omega))
    have eRImpl : ρ true (γ * R i * γ⁻¹) = ρ true γ * ρ true (R i) * (ρ true γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c3Impl, ofNatCond⟩ := SiegelModularVarieties.GaloisOrbitLemmas.R.mulIdentity_635 (ρ true γ) _ (P.aevalIdentity i true).1 (P.aevalIdentity i true).2
    rw [← eRImpl] at c3Impl ofNatCond
    have ord : ∀ a η, addSubgroupInProof L a → mulNotMemNonunits L c₀ (tj true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η) ≠ 0 → ∃ σ : ℚ, ∀ (D : ℕ) (k : ℤ),
        (O.valuation (mulNotMemNonunits L c₀ (tj true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η)) ^ D = O.valuation (q.2 I.z) ^ k ↔
          D * σ = k * s₀) ∧ (D * σ = k * s₀ → AevalIdentitySubmoduleSystem L ((ρ true (γ * R i * γ⁻¹)).1 - 1) (-2 * μ) a D k) := fun a η ha h0 => by
      have algebraicIndependentElim := hIsLeftBound B' true _ _ (submoduleInProof_503 ha (2 * L) η) (.inr le_rfl)
      obtain ⟨σ, hValueNonneg_29, mulBoundInProof⟩ := matrixCastPos _ s y _ algebraicIndependentElim ⟨u₀, o.1, mul_ne_zero (pow_ne_zero _ finsuppStrictBound) h0⟩
      have v : VoImpl (O.valuation (s * ex u₀)) (O.valuation (s * ex u₀) ^ e₀ r *
          O.valuation (mulNotMemNonunits L c₀ (tj true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η))) σ := by
        rw [← map_pow, ← map_mul]; exact valuationInProof_34 o subringInProof_25 equivPerm algebraicIndependentElim hValueNonneg_29 mulBoundInProof
      refine ⟨_, fun D k => ⟨powIffMul g0Impl g1 (linearCombinationZpowSub g0Impl v) hValuationEqSubring D k, mPosDvd hA H lw (e := mapsToIdentity i)
        (τ := fun u => tj true (inrIdentity γ.1 (β i u)).1) (C.st true _) c3Impl hLNonneg (c2.mul_left (isRelPrimeBind M (by omega) (by omega)))
        (fun u hu => ⟨(condDistinct C true (B'.2 u hu)).1, (condDistinct C true (B'.2 u hu)).2.1, ?_⟩) hμ (powNeZeroOfRealNeZero P.pos mulBoundInProof)⟩⟩
      have a1 := mulIdentity_33 withReducibleInProof_5 C γ (R i) (B.2 u hu)
      have a2 := mulIdentity_33 withReducibleInProof_5 C (γ * R i * γ⁻¹) γ (B.2 u hu)
      rw [inv_mul_cancel_right, a1] at a2
      refine Eq.trans ?_ (inrIdentityEqArithmeticAction withReducibleInProof_5 matrixIdentity_5 C (γ * R i * γ⁻¹) (B'.2 u hu) true)
      rw [e2 u hu]
      exact congrArg (fun x : ZModTailDistSigData (subgroupEquiv g r) (Fin m) => tj true x.1) a2
    constructor
    · rintro ⟨N', s', h1, h2, h3, h4⟩
      have natDegreeBound := equivPermAevalIdentity (A := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1) - (-2 * μ) • N') hLNonneg c2 (fun a b => by
        generalize (ρ true (γ * R i * γ⁻¹)).1 - 1 = ν at ofNatCond
        rw [show (s' • ν - (-2 * μ) • N')ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * (s' • ν - (-2 * μ) • N') =
          s' • (νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν) +
            (2 * μ) • (N'ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N') by
            simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
          show νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν = 0 from ofNatCond, smul_zero, zero_add]
        exact (h2.1 a b).mul_left _) fun a ha => by
        obtain ⟨η, D', k', ⟨d0, d1⟩, d2⟩ := h4 a ha
        obtain ⟨σ, hσ⟩ := ord a η ha fun e => by
          rw [e, map_zero, zero_pow d0.ne'] at d1
          exact zpow_ne_zero k' ((map_ne_zero _).2 z0) d1.symm
        exact aevalIdentityDivisibility d0 ((hσ D' k').2 ((hσ D' k').1.1 d1)) d2
      exact castAddInProof_13 ((ρ true (γ * R i * γ⁻¹)).1 - 1) _ (mulLeftMulOne (y := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1))
        (mulCommCast ⟨s', h1, by simp, ThetaGaloisAction.subalgebraIffIdeal.2 rfl⟩) ⟨_, twoInProof, by simp, natDegreeBound⟩) h3
    · refine fun h => ⟨(ρ true (γ * R i * γ⁻¹)).1 - 1, _, twoInProof, ⟨fun a b => ?_, fun j a => ?_⟩, h, fun a ha => ?_⟩
      · exact Dvd.intro 0 ((mul_zero _).trans (congrFun (congrFun ofNatCond a) b).symm)
      · rw [sub_mulVec, one_mulVec, (C.comapIffValuation.grp _).2.2 true j, sub_self]; exact dvd_zero _
      · obtain ⟨η, hη⟩ := (OptimalSubvarieties.hPowIdentity_8.subringMatrix_6 H hLNonneg.ne' t1 t2).2 ((4 : ℤ) • a)
        obtain ⟨σ, hσ⟩ := ord a η ha hη
        have e : ((σ / s₀).den : ℚ) * σ = (σ / s₀).num * s₀ := by
          rw [← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ s2.ne']
        exact ⟨η, _, _, ⟨(σ / s₀).pos, (hσ _ _).1.2 e⟩, (hσ _ _).2 e⟩
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
