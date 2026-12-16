import P.PadicFrobeniusMethod.FrobeniusDeformations.PdK
import P.PadicFrobeniusMethod.FrobeniusDeformations.RescaleToLoc

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : FlipCondition n A}
theorem powIdentity_62 (e : ψ.comp τ = τ.comp φ) (N : ℕ) (G : FlipCondition n A) : (G.map (φ ^ N : A →+* A)).map τ = (G.map τ).map (ψ ^ N : B →+* B) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [← unfoldSystemEq, ← unfoldSystemEq, ← ih]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem succMatrixEq (e : ψ.comp τ = τ.comp φ) : (constInProof φ G Γ N).map τ = constInProof ψ (G.map τ) (Γ.map τ) N := by
  rw [constInProof, constInProof, Matrix.map_mul, powIdentity_62 e]
  congr 1
  induction N with
  | zero => exact Matrix.map_one _ (map_zero τ) (map_one τ)
  | succ N ih => rw [addEqPow_3, addEqPow_3, Matrix.map_mul, powIdentity_62 e, ih]
theorem spanMembership_2 (a : Pair p H μ Λ φ N G G' Γ) (e : ψ.comp τ = τ.comp φ) : Pair p H μ Λ ψ N (G.map τ) (G'.map τ) (Γ.map τ) :=
  ⟨⟨comapIdentity_4 a.wn.1 τ, comapIdentity_4 a.wn.2 τ⟩, mvPolynomialInProof_73 a.up τ, mvPolynomialInProof_41 a.mvPolynomialNeAeval τ e⟩
theorem mulIdentity_249 (a : CommuteIsHomogeneousCondition φ G₁ G c) : constInProof φ G₁ (Γ * c) N = constInProof φ G Γ N * c := by
  rw [constInProof, constInProof, Matrix.map_mul, mul_assoc, mul_assoc, mulEqPow_6 a]
theorem powerSeries_18 (h : (Ideal.span {(p : A)}).IsMaximal) (p0 : p ≠ 0) : IsSaturatedSubalgebraCondition p (PowerSeries A) := fun f ⟨g, e⟩ => by
  have := h.isPrime
  have z := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) e
  rw [map_pow, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul, pow_eq_zero_iff p0] at z
  choose w hw using fun k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((PowerSeries.coeff_map _ k f).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact ⟨PowerSeries.mk w, PowerSeries.ext fun k => by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw]⟩
theorem liftEqIsUnit (cp : AddSubmonoidProjCondition) (hp : p.Prime) (r : IsRegular (p : A)) (l : Lift p φ) (h : A) (P : IsRegularIsAdicCompleteCondition p B) (s : IsSaturatedImpl p τ)
    (e : ψ.comp τ = τ.comp φ) (u : IsUnit (τ h)) (Q : IsRegularIsAdicCompleteCondition p R) (ρ : A →+* R) (v : IsUnit (ρ h)) :
    ∃ (T : Type) (_ : CommRing T) (i : A →+* T) (χ : T →+* T) (β : T →+* B) (β' : T →+* R), IsRegularIsAdicCompleteCondition p T ∧ Lift p χ ∧
      χ.comp i = i.comp φ ∧ IsUnit (i h) ∧ IsSaturatedImpl p β ∧ β.comp i = τ ∧ ψ.comp β = β.comp χ ∧ β'.comp i = ρ := by
  obtain ⟨T, _, i, χ, h1, h2, h3, h4, h5, -, h6Impl⟩ := cp p A φ h hp r l
  obtain ⟨β, rfl, -⟩ := h6Impl B τ P.2 u
  obtain ⟨β', h7, -⟩ := h6Impl R ρ Q.2 v
  refine ⟨T, _, i, χ, β, β', h1, h2, h3, h4, fun b d => ?_, rfl, (h6Impl B (ψ.comp (β.comp i)) P.2 (u.map ψ)).unique rfl
    (by rw [e, RingHom.comp_assoc, h3]; rfl), h7⟩
  obtain ⟨a, k, d'⟩ := h5 b
  have d1 := map_dvd β d'
  rw [map_natCast, map_sub, map_mul] at d1
  have d2 := map_dvd i (s a ((dvd_sub_right (d.mul_left _)).1 d1))
  rw [map_natCast] at d2
  exact (h4.pow k).dvd_mul_left.1 ((dvd_sub_left d2).1 d')
theorem algebraicIndependentAlgebraic (r : IsRegular (p : A)) {φ₁ : SubmoduleSystemMatrixCondition 1 A →+* SubmoduleSystemMatrixCondition 1 A} {φ₂ : SubmoduleSystemMatrixCondition 2 A →+* SubmoduleSystemMatrixCondition 2 A} {axImpl : Fin 2 → SubmoduleSystemMatrixCondition 2 A →+* SubmoduleSystemMatrixCondition 1 A}
    {pr : Fin 2 → SubmoduleSystemMatrixCondition 1 A →+* SubmoduleSystemMatrixCondition 2 A} (h : ∀ i, φ₁.comp (axImpl i) = (axImpl i).comp φ₂ ∧ constantCoeff.comp (axImpl i) = constantCoeff ∧
      (pr i).comp C = C ∧ ∀ j, (axImpl i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff)
    {U U' V U₁ flipCondition_15 V₁ : FlipCondition n (SubmoduleSystemMatrixCondition 1 A)} (a : MetricBallCondition p H μ Λ φ₁ G G' Γ U U' V) (b : MetricBallCondition p H μ Λ φ₁ G G' Γ U₁ flipCondition_15 V₁) :
    ∃ S S' T, MetricBallCondition p H μ Λ φ₂ G G' Γ S S' T ∧ (S.map (axImpl 0) = U ∧ S'.map (axImpl 0) = U' ∧ T.map (axImpl 0) = V) ∧
      S.map (axImpl 1) = U₁ ∧ S'.map (axImpl 1) = flipCondition_15 ∧ T.map (axImpl 1) = V₁ := by
  obtain ⟨g, α, α', β, β', rfl, a, a1, a2, rfl, a3, rfl⟩ := a
  obtain ⟨g', γ, γ', δ, δ', e, b, b1Impl, b2Impl, rfl, b3Impl, rfl⟩ := b
  obtain rfl := gIdentity_3 r e
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at a b
  have toKInProof : ∀ i (M : FlipCondition n A), (M.map C).map (pr i) = M.map C := fun i M => congrArg (fun f : A →+* _ => M.map f) (h i).2.2.1
  have ap : ∀ i j (M : FlipCondition n (SubmoduleSystemMatrixCondition 1 A)), (M.map (pr j)).map (axImpl i) = if i = j then M else (M.map constantCoeff).map C := fun i j M =>
    (congrArg (fun f : SubmoduleSystemMatrixCondition 1 A →+* _ => M.map f) ((h i).2.2.2 j)).trans (by split_ifs <;> rfl)
  have ofRealIdentity_2 : ∀ i (M : FlipCondition n A), (M.map C).map (axImpl i) = M.map C := fun i M => by rw [← toKInProof i M, ap, ite_eq_left rfl]
  have k : ∀ u v : FlipCondition n (SubmoduleSystemMatrixCondition 1 A), DerivationSubmoduleDiagonalCondition H Λ u ∧ u.map constantCoeff = 1 → DerivationSubmoduleDiagonalCondition H Λ v ∧ v.map constantCoeff = 1 →
      (DerivationSubmoduleDiagonalCondition H Λ (u.map (pr 0) * v.map (pr 1)) ∧ (u.map (pr 0) * v.map (pr 1)).map constantCoeff = 1) ∧
      (u.map (pr 0) * v.map (pr 1)).map (axImpl 0) = u ∧ (u.map (pr 0) * v.map (pr 1)).map (axImpl 1) = v := fun u v a b => by
    have e0 : (u.map (pr 0) * v.map (pr 1)).map (axImpl 0) = u := by simp [Matrix.map_mul, ap, b.2, -Matrix.map_map]
    exact ⟨⟨addMemIsUnitNonsingInvIff (aevalIdentity_7 a.1 _) (aevalIdentity_7 b.1 _), by rw [← (h 0).2.1]; exact (congrArg (·.map constantCoeff) e0).trans a.2⟩, e0,
      by simp [Matrix.map_mul, ap, a.2, -Matrix.map_map]⟩
  have q : ∀ (u u' v v' w : FlipCondition n (SubmoduleSystemMatrixCondition 1 A)) (z : FlipCondition n (SubmoduleSystemMatrixCondition 2 A)), (∀ i, w.map (pr i) = z) → u' * w = w * u → v' * w = w * v →
      u'.map (pr 0) * v'.map (pr 1) * z = z * (u.map (pr 0) * v.map (pr 1)) := fun u u' v v' w z e s t => by
    rw [mul_assoc, ← e 1, ← Matrix.map_mul, t, Matrix.map_mul, e, ← mul_assoc, ← e 0, ← Matrix.map_mul, s, Matrix.map_mul, mul_assoc]
  obtain ⟨c1, d1, f1⟩ := k _ _ a.1 b.1
  obtain ⟨c2, d2, f2⟩ := k _ _ a.2.1 b.2.1
  obtain ⟨c3Impl, d3, f3Impl⟩ := k _ _ a.2.2.1 b.2.2.1
  obtain ⟨ofNatCond, mulLePow, f4⟩ := k _ _ a.2.2.2 b.2.2.2
  have e1 := q _ _ _ _ _ _ (toKInProof · Γ) a1 b1Impl
  have e2 := q _ _ _ _ _ (Γ.map C * derivationSubmodule p H μ _) (fun i => by rw [Matrix.map_mul, toKInProof, derivationSubmoduleIdentity]) a2 b2Impl
  generalize α.map (pr 0) * γ.map (pr 1) = x at *
  generalize α'.map (pr 0) * γ'.map (pr 1) = x' at *
  generalize β.map (pr 0) * δ.map (pr 1) = y at *
  generalize β'.map (pr 0) * δ'.map (pr 1) = y' at *
  have t : ∀ i, (y.map φ₂).map (axImpl i) = (y.map (axImpl i)).map φ₁ := fun i => (congrArg (fun f : SubmoduleSystemMatrixCondition 2 A →+* _ => y.map f) (h i).1).symm
  refine ⟨_, G'.map C * x' * y'⁻¹, _, ⟨g, x, x', y, y', rfl, by simp [c1, c2, c3Impl, ofNatCond], e1, e2, rfl,
    nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet ofNatCond.1), rfl⟩, ?_⟩
  simp only [Matrix.map_mul, derivationSubmoduleIdentity, evalIff_3 (analyticAtGtDet ofNatCond.1), evalIff_3 (analyticAtGtDet (aevalIdentity_7 c3Impl.1 φ₂)), t, ofRealIdentity_2, d1, d2, d3, mulLePow, f1, f2, f3Impl, f4, true_and,
    and_true]
  exact ⟨by rw [← a3, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet a.2.2.2.1)], by rw [← b3Impl, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet b.2.2.2.1)]⟩
end

variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N : ℕ} {κ : FlipCondition D.n (expAevalIdentity p)} {A B : Type} [CommRing A] [CommRing B]
theorem idealSpanIdealBound {a a' : matrixInProof_3.EtaleCoordinates e.w 𝒞 e.s L} {j : e.W →+* A} {x x' Γ} (h : FrameCastCondition a a' N κ j x x' Γ) (τ : A →+* B) :
    FrameCastCondition a a' N κ (τ.comp j) (τ.comp x) (τ.comp x') (Γ.map τ) :=
  let ⟨_, _, t, s⟩ := h
  ⟨_, _, idealSpan_14 t τ (idealBound τ), by rw [← Matrix.map_mul]; exact algebraMapEqCastRingHom τ s⟩
variable (e) in
structure MatrixInjectivePolynomialSubringK1 : Prop extends MvPowerSeriesIsReducedIdealRescale e where
  W : matrixInProof_18 p e.H e.μ ⊤
  tendstoGtCompletion : AddSubmonoidProjCondition
  injectivePolynomial : SubalgebraSubtypeCondition (rfl : BijOnClosedCondition = subringInProof_10 _) e
  liftPair : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : FlipCondition _ B), IsRegularIsAdicCompleteCondition p B → Lift p φ → IsSaturatedSubalgebraCondition p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (coeffEqSum e.H e.μ G) → IsUnit (coeffEqSum e.H e.μ G') → ∃ Z, SubmoduleCondition e.H e.μ ⊤ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H ((p : B) • Z) * constInProof φ G Γ N)
  constantCoeffEqAlgebraMap : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : SubmoduleSystemMatrixCondition m e.W →+* SubmoduleSystemMatrixCondition m e.W) G₁ hScIdentity Γ, LiftDerivationConditionCondition p φ ψ →
    MetricBallCondition p e.H e.μ ⊤ ψ G G' γ G₁ hScIdentity Γ → Pair p e.H e.μ ⊤ ψ N G₁ hScIdentity Γ
theorem mulEqAdd (k : subringInProof_10 MvPowerSeriesIsReducedIdealRescale) (W : SubringMatrixCondition_11) (psImpl : PrimeLiftCondition) (cp : AddSubmonoidProjCondition) : subringInProof_10 MatrixInjectivePolynomialSubringK1 := (k.depGt (W.depGt (subringInProof_10.depGt (injectivePolynomial W psImpl) ((laurentPolynomial valuationIdentity).depGt (laurentPolynomial (mulEqSum psImpl)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.pW a).2.2 m ψ _ _ _ w b).1⟩
namespace MatrixInjectivePolynomialSubringK1
variable (J : MatrixInjectivePolynomialSubringK1 e)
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
end MatrixInjectivePolynomialSubringK1

set_option maxHeartbeats 1000000 in
theorem depGtTwo (J : subringInProof_10 MatrixInjectivePolynomialSubringK1) (two : MeasurableSpaceMeasureCondition) : MvPolynomialSubringCondition_8 := (J.depGt (subInProof_4 two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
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
    (congrArg (ToLocCondition a a' r N _ ((axImpl 1).comp f) ((axImpl 1).comp f')) (g _ _ _ (hx 1).1)).mpr linearIndependentInProof_56⟩

end PureShimura.PadicFrobenius.FrobeniusMatrices
