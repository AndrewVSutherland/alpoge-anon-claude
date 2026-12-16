import P.PadicFrobeniusMethod.FrobeniusDeformations.MatrixInjectivePolynomialSubringK
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.RedColIdentity
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTopCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.RedFrame
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : FlipCondition n A}
end
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N : ℕ} {κ : FlipCondition D.n (expAevalIdentity p)} {A B : Type} [CommRing A] [CommRing B]
variable (e) in
structure MatrixInjectivePolynomialRedFrame : Prop extends MvPowerSeriesIsReducedIdealRescale e where
  W : matrixInProof_18 p e.H e.μ ⊤
  tendstoGtCompletion : AddSubmonoidProjCondition
  injectivePolynomial : redFrame (rfl : MvPolynomialTopCondition_141 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e
  liftPair : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : FlipCondition _ B), IsRegularIsAdicCompleteCondition p B → Lift p φ → IsSaturatedSubalgebraCondition p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (coeffEqSum e.H e.μ G) → IsUnit (coeffEqSum e.H e.μ G') → ∃ Z, SubmoduleCondition e.H e.μ ⊤ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H ((p : B) • Z) * constInProof φ G Γ N)
  constantCoeffEqAlgebraMap : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : SubmoduleSystemMatrixCondition m e.W →+* SubmoduleSystemMatrixCondition m e.W) G₁ hScIdentity Γ, LiftDerivationConditionCondition p φ ψ →
    MetricBallCondition p e.H e.μ ⊤ ψ G G' γ G₁ hScIdentity Γ → Pair p e.H e.μ ⊤ ψ N G₁ hScIdentity Γ
theorem mvPolynomialTop_15 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) MvPowerSeriesIsReducedIdealRescale) (W : MvPolynomialTopCondition_171) (psImpl : PrimeLiftCondition) (cp : AddSubmonoidProjCondition) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 11)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) MatrixInjectivePolynomialRedFrame := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( (k.depGt (W.depGt (ExponentiationCondition.depGt (coprimeOneLeftObta W psImpl) ((mvPolynomialMono redColIdentity).depGt (mvPolynomialMono (idealMemSpanSingletonSelf psImpl)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.pW a).2.2 m ψ _ _ _ w b).1⟩)
namespace MatrixInjectivePolynomialRedFrame
open PureShimura.PadicFrobenius.FrobeniusMatrices.MatrixInjectivePolynomialSubringK1
variable (J : MatrixInjectivePolynomialRedFrame e)
include J
theorem gIdentity_22 {b h G G'} (w : e.Wf ⊤ b h G) (w' : e.Wf ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.dotProductInProof w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem depInProof_6 (ok : InjectiveInlCondition e) (c : L.Coprime p) {a a' : matrixInProof_3.EtaleCoordinates e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ existsSingle D p 3) {j : e.W →+* A} {φ : A →+* A} (t : ExpExpSymCondition e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : IsRegularIsAdicCompleteCondition p B) (l : Lift p ψ) (s : IsSaturatedImpl p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (f3Impl : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (coeffEqSum e.H e.μ G)) (u' : IsUnit (coeffEqSum e.H e.μ G')) (F : MatrixLiftCondition_3 a ψ G x k)
    (F' : MatrixLiftCondition_3 a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : FrameCastCondition a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * constInProof ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    FrameCastCondition a a' N κ i x x' (k'⁻¹ * constInProof ψ G Γ N * k) := by
  obtain ⟨k1Impl, k2Impl, G₁, b, c₁⟩ := topIff.1 F
  obtain ⟨k1', matrixIdentity_41, hScIdentity, b', c₁'⟩ := topIff.1 F'
  have E := J.valuationLtOne P
  have q := E.pairInProof_2 pr
  obtain ⟨Z, z, f⟩ := J.liftPair B ψ N G G' Γ P l (fun v d => s v (powerSeries_18 t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * constInProof ψ G Γ N * k) P.1 (arithmeticEqMvPolynomial P) k1' matrixIdentity_41 z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet k1'), ← mul_assoc]; exact mulEqSubmodule f k2Impl)
  exact J.injectivePolynomial ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ hScIdentity _ Y P l s bi f1 f2 f3Impl b b'
    (isUnitInProof_19 E.w P c₁ (J.submoduleInProof_116 ha P l b) (analyticAtGtDet k1Impl) k2Impl u) ⟨⟨J.submoduleInProof_116 ha P l b, J.submoduleInProof_116 ha' P l b'⟩, mvPolynomialInProof_115 (isAlgebraicValuation k1') q.up k1Impl,
      coeffMemW c₁ (coeffMemW q.mvPolynomialNeAeval (continuousAtGtOfReal c₁' (analyticAtGtDet k1')))⟩ y g h
theorem existsSubmodulePhiReplace_2 {a : matrixInProof_3.EtaleCoordinates e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : subringPadicAlgCl e.toLoc) {φ₂ : SubmoduleSystemMatrixCondition 2 e.W →+* SubmoduleSystemMatrixCondition 2 e.W} (w : LiftDerivationConditionCondition p e.toRingHomSubtype φ₂)
    {axImpl : SubmoduleSystemMatrixCondition 2 e.W →+* SubmoduleSystemMatrixCondition 1 e.W} (h1 : r.φ₁.comp axImpl = axImpl.comp φ₂) (h2 : constantCoeff.comp axImpl = constantCoeff) {G f k}
    (wn : submoduleInProof_38 p e.H e.μ ⊤ G) (F : MatrixLiftCondition_3 a r.φ₁ (G.map axImpl) f k) : ∃ f₂ k₂, MatrixLiftCondition_3 a φ₂ G f₂ k₂ ∧ axImpl.comp f₂ = f ∧ k₂.map axImpl = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := submoduleInProof_18.phiReplace e ha l₀
  have subfieldInProof_4 := famInProof_15 F constantCoeff (constantCoeffIdentity r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.famEqConstantCoeff o J.finrankIdentityNeZero w wn (by rw [← h2]; exact subfieldInProof_4)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.famEqConstantCoeff o J.finrankIdentityNeZero r.finrankEqSubmodule.1 (comapIdentity_4 wn axImpl) subfieldInProof_4).unique (y₁ := (axImpl.comp f₂, k₂.map axImpl))
    (y₂ := (f, k)) ⟨famInProof_15 F₂ axImpl h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end MatrixInjectivePolynomialRedFrame
set_option maxHeartbeats 1000000 in
theorem mvPolynomialTop_17 (J : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 11)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) MatrixInjectivePolynomialRedFrame) (two : MvPolynomialTopCondition_62) : MvPolynomialTopCondition_53 := PureShimura.PadicFrobenius.ToLocCondition_2.up ( (J.depGt (mvPolynomialToLoc_2 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, factInProof_3, δ, v, v', t', -, hAnalyticAtPiIffIdentity, o, o'⟩ := id k₂
  obtain rfl := J.gIdentity_22 w v
  obtain rfl := J.gIdentity_22 w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.dotProductInProof w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, axImpl, pj, β, w₂, st, b0Impl, boundedDegreeMvPolynomial_6, hPowBound_110, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := algebraicIndependentAlgebraic J.pW.1 hx ar hAnalyticAtPiIffIdentity
  have p₂ := J.constantCoeffEqAlgebraMap _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.finrankIdentityNeZero p 2 _ _ J.W.hp.1 J.pW J.liftInProof
  obtain ⟨isoInProof_2, φ', -, f1, f2⟩ := (J.finrankIdentityNeZero p 0 _ _ J.W.hp.1 r.ringHomDFunLike.1 r.ringHomDFunLike.2.1).2.2.2.2.2.2.2
  rw [pointGtHIdentityGt] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, linearIndependentInProof_56, hCommuteIsRegularIff, u, s₁, rfl, f3Impl, i₂⟩ := liftEqIsUnit J.tendstoGtCompletion J.W.hp.1 P₂.1 (l₂ _ w₂) (coeffEqSum e.H e.μ S * coeffEqSum e.H e.μ S')
    isoInProof_2 st (hPowBound_110 φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun b0Impl _).symm ▸ (by
      rw [map_mul]; exact (subInProof_41 n).mul (subInProof_41 n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.ringHomDFunLike.1 (r.ι.comp (axImpl 1))
    (by rw [map_mul]; exact (subInProof_41 o).mul (subInProof_41 o'))
  rw [map_mul, IsUnit.mul_iff, ← pointGtHIdentityGt, ← pointGtHIdentityGt] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, prodEqZero⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.existsSubmodulePhiReplace_2 ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.existsSubmodulePhiReplace_2 ha' r w₂ (hx 0).1 (hx 0).2.1 (comapIdentity_4 p₂.wn.2 (φ₂ ^ N)) ((powIdentity_62 (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (axImpl 1) = constantCoeff.comp (axImpl 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : SubmoduleSystemMatrixCondition 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * constInProof χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * constInProof φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, succMatrixEq q, evalIff_3 (analyticAtGtDet (topIff.1 F₃).1)]
  have linearIndependentInProof_56 := idealSpanIdealBound (J.depInProof_6 ok (c.pow_left 2) ha ha' (K.mulMemExistsSingle m' (K.existsSingleMembership J.submoduleSubgroup m)) (ringHomDFunLike r) (i := i.comp C) PB linearIndependentInProof_56 s₁ (RingHom.ext boundedDegreeMvPolynomial_6)
    f1 f2 f3Impl (spanMembership_2 p₂ hCommuteIsRegularIff) u.1 u.2 (famLoc F₂ i hCommuteIsRegularIff) (powIdentity_62 hCommuteIsRegularIff N S' ▸ famLoc F₃ i hCommuteIsRegularIff) (by
      rw [g _ i ψ hCommuteIsRegularIff]
      have : FrameCastCondition a a' N _ _ ((r.ι.comp (axImpl 0)).comp f) ((r.ι.comp (axImpl 0)).comp f') (Matrix.map _ (r.ι.comp (axImpl 0))) :=
        (congrArg (ToLocCondition a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp prodEqZero
      rw [← b0Impl] at this
      exact this)) β₂
  rw [g _ i ψ hCommuteIsRegularIff] at linearIndependentInProof_56
  replace linearIndependentInProof_56 : FrameCastCondition a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := linearIndependentInProof_56
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at linearIndependentInProof_56
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (axImpl 1).comp f, k.map (axImpl 1), (axImpl 1).comp f', k'.map (axImpl 1), rfl, rfl,
    ⟨famLoc F₂ _ (hx 1).1, (congrArg (fun τ : SubmoduleSystemMatrixCondition 2 e.W →+* e.W => SubringSubmoduleCondition_2 a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨powIdentity_62 (hx 1).1 N S' ▸ famLoc F₃ _ (hx 1).1, (congrArg (fun τ : SubmoduleSystemMatrixCondition 2 e.W →+* e.W => SubringSubmoduleCondition_2 a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (ToLocCondition a a' r N _ ((axImpl 1).comp f) ((axImpl 1).comp f')) (g _ _ _ (hx 1).1)).mpr linearIndependentInProof_56⟩)
end PureShimura.PadicFrobenius.FrobeniusMatrices
