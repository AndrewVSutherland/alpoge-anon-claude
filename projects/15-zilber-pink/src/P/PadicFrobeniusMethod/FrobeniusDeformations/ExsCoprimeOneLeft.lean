import P.PadicFrobeniusMethod.FrobeniusDeformations.ExsTriv
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.CoprimeX
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L M N d : ℕ} {r : subringPadicAlgCl e.toLoc} {𝔞 : AdImpl r N}
  {P P' Q Q' Q₁ Q₂ : Pt e} {γ : memPts D.n}
variable (e) in
structure RedFrameMvPolynomialTopExsData : Prop extends MvPowerSeriesIsReducedIdealRescale e where
  psImpl : InjectiveInlCondition e
  etaleLamMatrix : redFrame (rfl : MvPolynomialTopCondition_33 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e
  fractionRingAlgebraMap : ∀ r N (𝔞 : AdImpl (e := e) r N), ∃ d i I π, mvPowerSeries (d := d) 𝔞 i I π
theorem mvPolynomialTop_14 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) MvPowerSeriesIsReducedIdealRescale) (etaleLamMatrix : MvPolynomialTopCondition_33) (ofRealEqZero : MvPolynomialTopCondition_32) (twoPosMono : MvPolynomialTopCondition_27) (den : MvPolynomialSubringCondition_6) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e => InjectiveInlCondition e → RedFrameMvPolynomialTopExsData e := PureShimura.PadicFrobenius.X.ExponentiationCondition.up (
  (k.depGt (ExponentiationCondition.depGt etaleLamMatrix ((mvPolynomialNat ofRealEqZero).depGt ((mvPolynomialToLoc_2 twoPosMono).depGt (mvPolynomialToLoc_2 (den 0)))))).mono
  fun {_ _ p _} e ⟨κ, u, ⟨_, ofRealEqZero⟩, ⟨_, twoPosMono⟩, _, den⟩ psImpl => ⟨κ, psImpl, u, fun r N 𝔞 => by
    obtain ⟨j, pl, -⟩ := den r ⊤ N _ _ _ _ _ _ 𝔞.ok
    obtain ⟨-, mem, -, twoPosMono⟩ := twoPosMono r
    obtain ⟨u, π, hu, hπ, pd, ex, sep⟩ := twoPosMono (2 * j) j le_rfl
    have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast mvPolynomialIsHomogeneous.one_lt)
    refine ⟨2 * j, r.ι.codRestrict _ (mem _), _, π, rfl, pd, ?_, sep, fun t ev ⟨t1, t2, t3Impl, univPiFinset⟩ => ?_,
      fun L c a ha a' ha' _ f f' k k' _ _ l ⟨_, _, F⟩ ⟨_, _, F'⟩ => ofRealEqZero r psImpl L c a ha a' ha' N _ f f' _ k k' j _ l
        ((κ.valuationLtOne κ.pS).pairInProof_2 (κ.mulEqSum r N 𝔞).1).up (by rintro _ (rfl | rfl); exacts [⟨F.1, F.2.1⟩, ⟨F'.1, F'.2.1⟩]) pl le_rfl _ u π rfl hu hπ⟩
    · obtain ⟨t, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (2 * j).succ_pos
      have q := congrArg e.v.ν h
      rw [map_pow, e.v.hp.2] at q
      have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) (2 * j).succ_ne_zero).1 (q ▸ p1)
      exact ⟨⟨t, (e.valuationLePow_2 t).2 l.le⟩, ex _ l (q ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos fun z => mvPolynomialIsHomogeneous.ne_zero
        (Nat.cast_eq_zero.1 (h.symm.trans (by rw [z]; exact zero_pow (2 * j).succ_ne_zero)))) l (Nat.lt_succ_self _))⟩
    have x : ev ⟨r.ι (X 0), mem _ _⟩ = t := (congrArg ev (Subtype.ext r.finrankEqSubmodule.2.2.symm)).trans (univPiFinset (r.finrankEqSubmodule.2.2 ▸ mem _ _))
    refine ⟨(valuationBound _ _).2 ?_, RingHom.ext fun c => t3Impl c _, fun s => ?_⟩
    · have : π * ⟨r.ι (X 0), mem _ _⟩ ^ j = p := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hπ, ← r.finrankEqSubmodule.2.2, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rfl)
      have := congrArg (fun z => e.v.ν (ev z).1) this
      simp only [map_mul, map_pow, x, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      refine lt_of_mul_lt_mul_right (a := e.v.ν t.1 ^ j) ?_ (pow_nonneg (e.v.ν.nonneg _) j)
      rw [this, one_mul]
      exact (e.v.hp.2.trans_lt t2).trans_le (pow_le_pow_of_le_one (e.v.ν.nonneg _) t1.le (by omega))
    · obtain ⟨g, h⟩ := constantCoeffDivisibility s
      have := congrArg (ev.comp (r.ι.codRestrict _ (mem _))) h
      rw [map_sub, map_mul] at this
      exact (congrArg (_ - ·) (t3Impl _ _).symm).trans this ▸ Ideal.mul_mem_right _ _ (x.symm ▸ (valuationBound _ _).2 t1 : ev _ ∈ _)⟩)
variable {a a' b a₁ a₂ : EtaleCoordinates e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W} {x₁ : a₁.R →+* e.W} {x₂ : a₂.R →+* e.W}
namespace RedFrameMvPolynomialTopExsData
open PureShimura.PadicFrobenius.X.SubringDenExsData
variable (κ : RedFrameMvPolynomialTopExsData e) (cp : L.Coprime p)
include κ
theorem coprimeOneLeftOver (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : DenEqvCondition D D 1 α) (o : Over a' b η g α) (m : Q'.a ∈ existsSingle D p 3)
    (v : Q'.y = algebraicIndependentEqZero α Q.y ∧ Q'.a = matrixInProof_10 p α * Q.a ∧ Q'.E * idealEqFinrank α = Q.E) : 𝔞.MatrixTranslateIsSymmPhaseCases a b x (x'.comp η) P Q' :=
  κ.haDvdMulRight (θ := 1) s s.1 hb (Nat.coprime_one_left p) (by simp) botLtIdentity h overInProof_6 o s.2.2.1 m matrixIdentity_378
    ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩
theorem coprimeOneLeftOver_2 (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : DenEqvCondition D D 1 α) (o : Over a b η g α) (m : P'.a ∈ existsSingle D p 3)
    (v : P'.y = algebraicIndependentEqZero α P.y ∧ P'.a = matrixInProof_10 p α * P.a ∧ P'.E * idealEqFinrank α = P.E) : 𝔞.MatrixTranslateIsSymmPhaseCases b a' (x.comp η) x' P' Q :=
  κ.haDvdMulRight (θ := 1) s hb s.2.1 (Nat.coprime_one_left p) (by simp) h botLtIdentity o overInProof_6 m s.2.2.2.1 ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩ matrixIdentity_378
theorem eIdentitySubmoduleSubgroupEq_2 (ha : a ∈ e.𝒜 _) {f k f' k'} (T : PrimeOverCondition a r P 𝔞.h 𝔞.G f k) (T' : PrimeOverCondition a r P 𝔞.h 𝔞.G f' k')
    (h : constantCoeff.comp f' = constantCoeff.comp f) : f' = f ∧ k' = k := by
  obtain ⟨F, E, o, t⟩ := T
  obtain ⟨F', E', o', t'⟩ := T'
  obtain rfl := eIdentity_6 κ.submoduleSubgroup (dvd_mul_right 3 L) o (h ▸ o')
  exact Prod.mk.inj ((κ.finrankBound_3 ha (κ.mulEqSum r N 𝔞).1.wn.1 (famLoc F constantCoeff (constantCoeffIdentity r))).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨F', h, Matrix.map_injective (f := e.W.subtype) Subtype.val_injective ((IsUnit.of_mul_eq_one _ (κ.dotProductInProof (κ.mulEqSum r N 𝔞).2.1.1).1).mul_left_cancel
      (Matrix.map_injective (f := e.K.subtype) Subtype.val_injective (overEqLift o (t'.symm.trans t))))⟩ ⟨F, rfl, rfl⟩)
include cp
theorem yMemTarget (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x' P Q) (t : Eq Q Q') (m : Q'.a ∈ existsSingle D p 3) (hb : b ∈ e.𝒜 _) {z E} (o : b.subringInProof_3 z Q'.y E) :
    ∃ z₀, z = e.ι.comp z₀ ∧ 𝔞.MatrixTranslateIsSymmPhaseCases a b x z₀ P Q' := by
  obtain ⟨γ, u, v⟩ := coprimeOneLeftCoprimeMatrix κ.submoduleSubgroup t s.2.2.2.1 m
  obtain ⟨_, o'⟩ := (subringInProof_134 s).2
  obtain ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, q, rfl⟩ := evalEqFderiv cp s.2.1 hb u o' (v.1 ▸ o)
  obtain ⟨w, rfl⟩ := κ.existsBasis h s.2.1 v₀ q
  obtain rfl : w.comp η = x' := xIdentity_15 q
  exact ⟨_, rfl, κ.coprimeOneLeftOver (κ.coprimeOneLeftOver (κ.coprimeX κ.etaleLamMatrix cp h v₀ o₂ s) h' botLtIdentity v₂ s.2.2.2.1 triv) hb (subMembershipAddIff u) v₁ m v⟩
theorem pre (s₁ : 𝔞.MatrixTranslateIsSymmPhaseCases a a₁ x x₁ P Q₁) (s₂ : 𝔞.MatrixTranslateIsSymmPhaseCases a a₂ x x₂ P Q₂) {i I π} (R : mvPowerSeries (d := d) 𝔞 i I π) : ∃ f₁ k₁ z₁ Y₁ f₂ k₂ z₂ Y₂,
    rangeInProof_4 𝔞 Q₁ a₁ x₁ i I π f₁ k₁ z₁ Y₁ ∧ rangeInProof_4 𝔞 Q₂ a₂ x₂ i I π f₂ k₂ z₂ Y₂ ∧ ∀ t ev, r.subringInProof_10 d t ev → ∃ γ ∈ D.subMembership 3,
      SubfieldCoprimeCondition (3 * L) (matrixInProof_10 p (algebraMapIffMul γ)) (Q₂.a * Q₁.a⁻¹) ∧ ∃ y E E', a₁.subringInProof_3 (ev.comp z₁) y E ∧ a₂.subringInProof_3 (ev.comp z₂) (algebraicIndependentEqZero (algebraMapIffMul γ) y) E' ∧
        E' * idealEqFinrank (algebraMapIffMul γ) = ((Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev).map e.w.V.subtype * E := by
  obtain ⟨ha, h₁, endInProof_4, m₁, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, W₁⟩, l₁⟩ := s₁
  obtain ⟨-, h₂, -, m₂, f', k', f₂, k₂, q, rfl, T', ⟨F₂, W₂⟩, l₂⟩ := s₂
  obtain ⟨rfl, rfl⟩ := κ.eIdentitySubmoduleSubgroupEq_2 ha T T' q
  obtain ⟨z₁, Y₁, n₁, t₁, ψ₁, -⟩ := R.ofRealEqZero L cp a ha a₁ h₁ _ _ _ _ _ _ _ l₁ T.1 F₁
  obtain ⟨z₂, Y₂, n₂, t₂, ψ₂, -⟩ := R.ofRealEqZero L cp a ha a₂ h₂ _ _ _ _ _ _ _ l₂ T.1 F₂
  obtain ⟨A₁, B₁, -⟩ := topIff.1 F₁
  obtain ⟨A₂, B₂, -⟩ := topIff.1 F₂
  refine ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, ⟨rfl, A₁, B₁, W₁, n₁, t₁⟩, ⟨rfl, A₂, B₂, W₂, n₂, t₂⟩, fun t ev v => ?_⟩
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.existsIsUnit_2 ha T.1 hs
  have U₁ := addMemIsUnitNonsingInvIff (κ.subalgebraIdeal h₁ R.pd n₁ t₁).1 (aevalIdentity_7 (isAlgebraicValuation A₁) i)
  have U₂ := addMemIsUnitNonsingInvIff (κ.subalgebraIdeal h₂ R.pd n₂ t₂).1 (aevalIdentity_7 (isAlgebraicValuation A₂) i)
  have hEvalDistinctEqPull := existsSingleMembership κ.submoduleSubgroup endInProof_4
  have ψ := κ.psImpl.aevalIdentity L cp a ha _ _ _ (ringHomDFunLike r) N _ _ a₁ h₁ a₂ h₂ _ (mulMemExistsSingle m₁ hEvalDistinctEqPull) _ (mulMemExistsSingle m₂ hEvalDistinctEqPull) _ _ _ _ fr u
    (aevalIdentity_7 (addMemIsUnitNonsingInvIff U₂ (isAlgebraicValuation U₁)) (r.A d).subtype).1.1 ψ₁ (by
      rwa [← Matrix.map_mul, mul_assoc k₁⁻¹, Matrix.map_mul (L := k₁⁻¹), ← mul_assoc Y₁, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet U₁), mul_assoc, ← Matrix.map_mul, ← mul_assoc k₂⁻¹])
  rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc Q₂.a, mulEqOne_4 κ.submoduleSubgroup hEvalDistinctEqPull.1, mul_one, ← R.hi] at ψ
  have := bindEqAlgebraMap_2 ev (mapZeroMapPow (j := i.comp C) (r.A d).subtype Subtype.val_injective (dvdZeroMatrixIff r.ringHomDFunLike.1 ψ))
  obtain ⟨α, y, h, c, E, E', o, o', w⟩ := κ.psImpl.proveClosedDistanceConstraints L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)
  obtain ⟨γ, g, rfl⟩ := ratLog h (Nat.coprime_one_left p) three_pos (c3Impl κ.submoduleSubgroup) (matrixMemExistsSingle_3 h c (mulMemExistsSingle m₂ (existsSingleMembership κ.submoduleSubgroup m₁)))
  exact ⟨γ, g, c, y, E, E', o, o', (one_smul ℂ _).symm.trans w⟩
theorem existsExistsSingle_2 {x₁ x₂ : a'.R →+* e.W} (s₁ : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x₁ P Q₁) (s₂ : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x x₂ P Q₂)
    (m : distLeAdd (maximalIdeal _) (e.ι.comp x₁) (e.ι.comp x₂)) (c : SubfieldCoprimeCondition (3 * L) Q₁.a Q₂.a) : ∃ k ∈ existsSingle D p (3 * L), Eq Q₁ (Q₂.existsDetNatAbs k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.fractionRingAlgebraMap r N 𝔞
  obtain ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  have m₁ := s₁.2.2.2.1
  have m₂ := s₂.2.2.2.1
  have ha := s₁.2.1
  have h : ∀ t ev, r.subringInProof_10 d t ev → ev.comp z₁ = ev.comp z₂ ∧ (Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev = 1 := fun t ev v => by
    obtain ⟨γ, u, q, y, E, E', o, o', w⟩ := h t ev v
    obtain ⟨δ, u', s⟩ := ratLog (subMembershipAddIff u) (Nat.coprime_one_left p) (powIdentity_29 ((c3Impl κ.submoduleSubgroup).mul_left cp)) ((c3Impl κ.submoduleSubgroup).mul_left cp)
      ⟨(matrixMemExistsSingle_2 u).1, normIff_2.2 fun l => (normIff_2.1 q l).trans (mulEqOne_4 κ.submoduleSubgroup m₁.1 ▸ (normIff_2.1 c l).symm.coeffMemW (haPowZero (norm_nonneg _))
        (norm_nonneg _) (existsSingleNormNonneg m₂) (iffSubZeroCastOne.1 m₁.2.2 l)), (matrixMemExistsSingle_2 u).2.2⟩
    rw [s] at o' w
    have o' := subringInProof_195 u' o'
    have z := statement_eq_proof_type o o' (matrixInProof_85 (negSubNegMem (R.finrankEqProd H₁ v)) (matrixInProof_85 m (R.finrankEqProd H₂ v)))
    rw [← z] at o'
    rw [eIdentity_6 κ.submoduleSubgroup (dvd_mul_right 3 L) o o'] at w
    exact ⟨z, Matrix.map_injective (f := e.w.V.subtype) Subtype.val_injective ((overEqLift o (w.symm.trans (Matrix.one_mul E).symm)).trans
      (Matrix.map_one _ rfl rfl).symm)⟩
  obtain rfl : z₁ = z₂ := RingHom.ext fun s => sub_eq_zero.1 (R.sep _ fun t ev v =>
    (map_sub ev _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (h t ev v).1 s)))
  have g : Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹ = 1 := Matrix.ext fun s s' => sub_eq_zero.1 (R.sep _ fun t ev v => (map_sub ev _ _).trans
    (sub_eq_zero.2 (congrFun₂ ((h t ev v).2.trans (Matrix.map_one _ (map_zero ev) (map_one ev)).symm) s s')))
  obtain ⟨rfl, A₁, B₁, ⟨E₁, o₁, w₁⟩, n₁, t₁⟩ := H₁
  obtain ⟨rfl, A₂, B₂, ⟨E₂, o₂, w₂⟩, n₂, t₂⟩ := H₂
  have n := matrixInProof_85 n₁ (negSubNegMem n₂)
  obtain ⟨Y, t⟩ := κ.existsValuationBoundX ha R.pd n
  obtain rfl := κ.yIdentity_12 ha R.pd n₁ (κ.xInProof_5 ha R.pd n t n₂ t₂) t₁
  have u₁ := aevalIdentity_7 (isAlgebraicValuation A₁) i
  have g : k₂⁻¹.map i = Y * k₁⁻¹.map i := (κ.subalgebraIdeal ha R.pd n₂ t₂).1.1.1.mul_left_cancel (by
    rw [← nonsing_inv_mul_cancel_right _ (Y₂ * _) (analyticAtGtDet (addMemIsUnitNonsingInvIff (κ.subalgebraIdeal ha R.pd n₁ t₁).1 u₁)), g, one_mul, mul_assoc])
  obtain ⟨q, rfl⟩ := κ.normLePadicAlgCl ha R.pd n t (aIdentityAddMem (kerRange (insertDistinct B₁ (analyticAtGtDet A₁)) i) (analyticAtGtDet u₁).isRegular (g ▸ kerRange (insertDistinct B₂ (analyticAtGtDet A₂)) i))
  have ii : Function.Injective i := .of_comp (f := (r.A d).subtype) (R.hi ▸ κ.injectiveInProof_39 r : Function.Injective ((r.A d).subtype.comp i))
  obtain rfl : f₁ = f₂ := RingHom.ext fun s => ii (DFunLike.congr_fun q s)
  obtain rfl : k₂ = k₁ := inv_inj (Matrix.map_injective ii (g.trans (one_mul _))) (analyticAtGtDet A₂)
  obtain ⟨γ, u, y, w⟩ := (subringIffEval o₁).1 o₂
  have continuousLinearMapInProof := mulMemExistsSingle (matrixMemExistsSingle_2 (p := p) (subMembershipLePow (dvd_mul_right 3 L) u)) m₁
  exact ⟨_, (existsSingleIff κ.submoduleSubgroup continuousLinearMapInProof m₂).1 (normIff_2.2 fun l => one_mul Q₂.a ▸ (normIff_2.1 (matrixMemExistsSingle_2 u).2.1 l).coeffMemW (normIff_2.1 c l) (norm_nonneg _)
    (matrixInProof_127 _) (existsSingleNormNonneg m₂)), coprimeOneLeftEqRefl u ⟨y, (mul_assoc _ _ _).symm.trans (by rw [mulEqOne_4 κ.submoduleSubgroup m₂.1, one_mul]),
      show Q₂.E * _ = _ by rw [w₂, w₁, Matrix.mul_assoc, w]⟩⟩
theorem existsExistsSingle (s₁ : 𝔞.MatrixTranslateIsSymmPhaseCases a a₁ x x₁ P Q₁) (s₂ : 𝔞.MatrixTranslateIsSymmPhaseCases a a₂ x x₂ P Q₂) : ∃ k ∈ existsSingle D p (3 * L), Eq Q₁ (Q₂.existsDetNatAbs k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.fractionRingAlgebraMap r N 𝔞
  obtain ⟨_, _, _, _, _, _, _, _, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨γ, u, q, y, E, E', o, o', -⟩ := h t ev v
  obtain ⟨_, o₁⟩ := (subringInProof_134 s₁).2
  have c1 := Nat.coprime_one_left p
  have m₁ := s₁.2.2.2.1
  obtain ⟨z, ⟨⟨_, w⟩, n⟩, -⟩ := metricStrictBound o' (matrixInProof_187 ((e.oneLtLog.towerImpl L 0 cp).2.2 1 c1 _ _ _ (subMembershipAddIff u) (by
    rw [one_pow, mul_one]; exact aMemSpectrum o₁ o (R.finrankEqProd H₁ v))))
  have t := valueEqZero_74 (P := Q₁) (subMembershipAddIff u) c1
  obtain ⟨z, rfl, s⟩ := κ.yMemTarget cp s₁ t (mulMemExistsSingle (matrixMemExistsSingle_2 u) m₁) s₂.2.1 w
  obtain ⟨k, m, g⟩ := κ.existsExistsSingle_2 cp s s₂ (matrixInProof_85 n (negSubNegMem (R.finrankEqProd H₂ v))) (normIff_2.2 fun l => by
    have := (normIff_2.1 q l).coeffMemW (haPowZero (a := Q₁.a) (norm_nonneg _)) (norm_nonneg _) (matrixInProof_127 _) (existsSingleNormNonneg m₁)
    rwa [mul_assoc, mulEqOne_5 κ.submoduleSubgroup m₁.1, mul_one] at this)
  exact ⟨k, m, mulLeftMulIdentity t g⟩
omit cp
theorem xIdentity_22 (exs : redFrame (rfl : MvPolynomialTopCondition_34 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (c : M.Coprime p) (f : frameInProof P 𝔞.h 𝔞.b) (h : 𝔞.FrobeniusLinkedAtLevel M P Q) (m : P.a ∈ existsSingle D p 3)
    (m' : Q.a ∈ existsSingle D p 3) {a a' : EtaleCoordinates e.w 𝒞 e.s (3 * M ^ 2)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {x E x' E'} (o : a.subringInProof_3 x P.y E)
    (o' : a'.subringInProof_3 x' Q.y E') : ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.MatrixTranslateIsSymmPhaseCases a a' x₀ x₀' P Q := by
  obtain ⟨P', Q', b, b', z, z', u, v, s⟩ := h
  have cp := c.pow_left 2
  obtain ⟨γ, g, u⟩ := coprimeOneLeftCoprimeMatrix κ.submoduleSubgroup u m s.2.2.1
  obtain ⟨_, o₁⟩ := (subringInProof_134 s).1
  obtain ⟨c₁, h, c', h', η, g₀, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, rfl, q⟩ := evalEqFderiv cp ha s.1 g o (u.1 ▸ o₁)
  obtain ⟨w, -, rfl, -⟩ := κ.xIdentity_25 f (κ.mulEqSum r N 𝔞).2.1 m c h o₂
  obtain rfl : (w.comp η₂).comp η₁ = z := xIdentity_15 q
  obtain ⟨a₂, x₂, Q₂, s₂⟩ := exs r κ.psImpl N 𝔞 P f m M c c₁ h w _ o₂
  obtain ⟨k, mk, t⟩ := κ.existsExistsSingle cp s (κ.coprimeOneLeftOver_2 (κ.coprimeOneLeftOver_2 s₂ h' botLtIdentity v₂ m triv) s.1 (subMembershipAddIff g) v₁ s.2.2.1 u)
  obtain ⟨z₀, rfl, s₃⟩ := κ.yMemTarget cp (κ.haDvdMulRight_2 (κ.coprimeOneLeftOver_2 s₂ ha botLtIdentity v₀ m triv) mk) (mulIdentityAdjoinIff (mulLeftMulIdentity v t)) m' ha' o'
  exact ⟨_, _, rfl, rfl, s₃⟩
end RedFrameMvPolynomialTopExsData
theorem mvPolynomialTop_30 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e => InjectiveInlCondition e → RedFrameMvPolynomialTopExsData e) (exs : MvPolynomialTopCondition_34) : MvPolynomialTopCondition_52 := PureShimura.PadicFrobenius.ToLocCondition_2.up ( (k.depGt exs).mono
  fun _ ⟨κ, u⟩ _ psImpl _ _ _ _ _ c f h m m' _ ha _ ha' _ _ _ _ => (κ psImpl).xIdentity_22 u c f h m m' ha ha')
end PureShimura.PadicFrobenius.X
