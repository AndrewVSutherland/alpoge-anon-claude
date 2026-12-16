import P.PadicFrobeniusMethod.WeightSupportedMatrices.SpanSingletonLeSpanSingletonX
import P.PadicFrobeniusMethod.WeightSupportedMatrices.ModularFormCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices K A
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d M M' M'' : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q : Pt e} {α : FlipCondition D.n ℚ} {η : FlipCondition D.n (expAevalIdentity p)}
  {a : EtaleCoordinates e.w C e.s M} {b : EtaleCoordinates e.w C e.s M'} {c c' : EtaleCoordinates e.w C e.s 3} {h h' : FlipCondition e.s.N ℂ} {φ : b.R →+* a.R} {Γ : FlipCondition e.s.N a.R}

variable (e) in
abbrev comapIffValuation : FlipCondition e.s.N e.w.V →+* FlipCondition e.s.N ℂ := e.w.V.subtype.mapMatrix
variable (a) in
def subMemSubmodule : HasDerivAtCondition e.s.N e.s.m a.R := e.subMemSubmodule a (Classical.epsilon (matrixInProof_3.Lift a))
theorem natDegreeEqQ (m : a ∈ e.𝒜 M) : matrixInProof_3.Lift a (Classical.epsilon (matrixInProof_3.Lift a)) := Classical.epsilon_spec (existsMatrixLift e m)
theorem subalgebraSubring (m : a ∈ e.𝒜 M) : (subMemSubmodule a).SubringLamCondition p e.H e.μ ⊤ := phiReplace e m (natDegreeEqQ m)
variable (e) in
structure ackIterateSuccApply : Prop where
  K : ∀ Λ, submoduleSubmonoidEnd p e.H e.μ Λ
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ x, (∃! G, repEqZero p e.H (subMemSubmodule a) e.toRingHomSubtype x G) ∧ ∀ G, repEqZero p e.H (subMemSubmodule a) e.toRingHomSubtype x G → submoduleInProof_38 p e.H e.μ ⊤ G ∧
    ∀ x' G' Y, repEqZero p e.H (subMemSubmodule a) e.toRingHomSubtype x' G' → PrimrecPrimrecRelCondition e.H (subMemSubmodule a) (Ideal.span {(p : e.W)}) x x' Y → CommuteIsHomogeneousCondition e.toRingHomSubtype G G' Y
  G : ∃ c, matrixInProof_61 e.H c ∧ IsUnit (c.factorial : e.W)
  elimBound : SubringCountableCondition
  hk : ∀ (P : Pt e) c x h, RelativeInequalityAt P c x h → ∀ η ∈ e.subfieldOneMem, (∃ c' x' h', RelativeInequalityAt (P.existsDetNatAbs η) c' x' h') ∧
    ∀ c' x' h', RelativeInequalityAt (P.existsDetNatAbs η) c' x' h' → ∃ k ∈ ChevalleyGroups.G e.H ⊤ e.w.V.toSubring, AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k ∧ h = h' * k
  comapInProof_2 : ∀ P Q : Pt e, KillingFormToSubmoduleCondition P Q → ∀ η ∈ subgroupZMod D p, KillingFormToSubmoduleCondition (P.existsDetNatAbs η) (Q.existsDetNatAbs η)
theorem algebraMapIdentity_6 (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (auImpl : ChevalleyGroups.SubfieldCountableCondition) (elimBound : SubringCountableCondition) (red : SubmoduleIsHomogeneousCondition) : SubgroupTopCondition_2 fun e _ => ackIterateSuccApply e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := subfieldInProof_5 ty nat idealIdentity _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨c3Impl, h3⟩ := matrixValuationSubring auImpl g.hH.1
  obtain ⟨ofNatCond, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + c3Impl + ofNatCond, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := elimBound.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7), fun M a m x => (h2 ⊤ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ _ _ (subalgebraSubring m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨c3Impl, h3, isUnitFactorial_4 mvPolynomialIsHomogeneous (by omega) w.2.1⟩, elimBound,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (a b φ Γ) in
structure subringMvPolynomial_3 (α : FlipCondition D.n ℚ) : Prop where
  aut : DerivationSubmoduleDiagonalCondition e.H ⊤ Γ
  sumLeMul : mulIdentity_60 e.toLoc (subMemSubmodule a) (subMemSubmodule b) φ Γ
  ul : submoduleInProof_103 p φ
  fb : ∀ x G G', repEqZero p e.H (subMemSubmodule a) e.toRingHomSubtype x G → repEqZero p e.H (subMemSubmodule b) e.toRingHomSubtype (x.comp φ) G' → CommuteIsHomogeneousCondition e.toRingHomSubtype G G' (Γ.map x)
  on : ∀ x y E, a.subringInProof_3 x y E → ∃ E', b.subringInProof_3 (x.comp φ) (algebraicIndependentEqZero α y) E' ∧ E' * idealEqFinrank α = comapIffValuation e (Γ.map x) * E
theorem wittVectorIdentity {x x' y E E'} (u : a.subringInProof_3 x y E) (v : a.subringInProof_3 x' y E') (n : rangeIoiDivisorsImage_2 x x') : x = x' :=
  ((a.metricStrictBound x y E u y).1 (matrixInProof_272 (subringMatrix_2 u))).unique ⟨⟨E, u⟩, rangeIoiDivisorsImage_2.reflImpl⟩ ⟨⟨E', v⟩, n⟩
theorem intermediateFieldEqTop_2 {x x' : a.R →+* e.w.V} (n : rangeIoiDivisorsImage_2 x x') : ∃ π : e.w.V, e.v.ν π < 1 ∧ π ∣ p ∧ distLeAdd (Ideal.span {π}) x x' := by
  obtain ⟨f, hf, ht⟩ := a.etaleLam
  letI := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin e.s.m) (ZMod p)) (a.R ⧸ Ideal.span {(p : a.R)}) := hf
  obtain ⟨k, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := MvPolynomial (Fin e.s.m) (ZMod p))
    (S := a.R ⧸ Ideal.span {(p : a.R)})).1 inferInstance
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (.X i))
  obtain ⟨π, c, d, d'⟩ := valuationBound (e := e.toLoc) p fun i => x' (Sum.elim a.t r i) - x (Sum.elim a.t r i)
  have z : ∀ y : a.R →+* e.w.V, ∀ s ∈ Ideal.span {(p : a.R)}, (Ideal.Quotient.mk (Ideal.span {π})).comp y s = 0 := fun y s m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_singleton_le_span_singleton.2 d (idealBound_4 y (Ideal.mem_map_of_mem y m)))
  have q : ∀ i, Ideal.Quotient.lift _ _ (z x') (Ideal.Quotient.mk _ (Sum.elim a.t r i)) =
      Ideal.Quotient.lift _ _ (z x) (Ideal.Quotient.mk _ (Sum.elim a.t r i)) := fun i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d' i))
  have : Ideal.Quotient.lift _ _ (z x') = Ideal.Quotient.lift _ _ (z x) := (RingHom.cancel_right (f := g.toRingHom) hg).1
    (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (RingHom.ext_zmod _ _) fun i => by
      have := q (.inl i)
      rwa [Sum.elim_inl, ← ht, show f (.X i) = g (.C (.X i)) from (g.commutes _).symm] at this) fun i => by
      have := q (.inr i)
      rwa [Sum.elim_inr, hr] at this)
  exact ⟨π, c.elim (fun u => by rw [u, valuationLePow_4]; exact valuationEqOne_3 (e := e.toLoc)) fun ⟨i, u⟩ => u ▸ subIff_9.2 n _, d, fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))⟩
theorem hk1Impl (P : Pt e) : P.existsDetNatAbs 1 = P := congrArg (Pt.mk P.y · P.E) (mul_one _)
theorem oneMembership_2 : 1 ∈ e.subfieldOneMem := ⟨1, 1, 1, oneMemExistsSingle, botLtIdentity, by rw [matrixIdentity_22, mul_one], fun _ _ _ _ _ _ =>
  ⟨1, one_mem _, by rw [singleIdentity_4, Matrix.mul_one, Matrix.one_mul]⟩⟩
theorem subgroupZModMembership (m : η ∈ e.subfieldOneMem) : η ∈ subgroupZMod D p := let ⟨_, _, _, k, u, v, _⟩ := m; v ▸ mulMemSubgroupZMod (matrixMemSubgroupZMod u) k.1
theorem matrixMemExistsSingle_5 (h3 : 3 < p) (u : DenEqvCondition D D d α) (k : η ∈ existsSingle D p (3 * (d * d))) : matrixInProof_10 p α * (η * matrixInProof_10 p α⁻¹) ∈ existsSingle D p 3 := by
  have s : ∀ κ ∈ existsSingle D p (3 * (d * d)), SubfieldCoprimeCondition 3 (matrixInProof_10 p α * (κ * matrixInProof_10 p α⁻¹)) 1 := fun κ k => by
    have := valuePosNe u.1 u.1 (fun _ => matrixInProof_229 u) (fun _ => matrixInProof_229 (addIff u)) k.2.1
    rwa [one_mul, matrixEqOne_13 u] at this
  refine ⟨mulMemSubgroupZMod (matrixMemSubgroupZMod u) (mulMemSubgroupZMod k.1 (matrixMemSubgroupZMod (addIff u))), s _ k, iffSubZeroCastOne.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, matrixIdentity_45 u, inv_eq_right_inv (matrixEqOne_8 u), mul_assoc]
  exact (normIff_2.1 (s _ (existsSingleMembership h3 k)) q).subAddCancelMono (normLeHouse q 3) outEqF

variable (E : ackIterateSuccApply e)
include E
theorem ackIterateSuccApply.submoduleSubgroup : 3 < p := (E.K ⊤).hp.2
theorem ackIterateSuccApply.v : IsRegularIsAdicCompleteCondition p e.w.V := (E.elimBound.2 p e.toLoc).2.2.1
theorem ackIterateSuccApply.valuationInProof_2 : IsRegularIsAdicCompleteCondition p e.W := (E.elimBound.2 p e.toLoc).2.1
theorem ackIterateSuccApply.pderivEqTotalDegree : RangeIsAlgClosedCondition p (Ideal.span {(p : e.W)}) p := factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup E.valuationInProof_2
theorem ackIterateSuccApply.valuationBound : IsLocalRing.maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, h⟩ := (E.elimBound.2 p e.toLoc).1.2; h.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem ackIterateSuccApply.isIntegralIdeal {R : Type} [CommRing R] {x x' : R →+* e.W} (n : rangeIoiDivisorsImage_2 (e.ι.comp x) (e.ι.comp x')) : distLeAdd (Ideal.span {(p : e.W)}) x x' :=
  fun f => E.valuationBound ▸ fun u => (subIff_9.2 n f).not_ge ((map_one e.v.ν).ge.trans (rootsIffNatDegree.1 ((map_sub e.ι _ _ ▸ u.map e.ι :).dvd (a := 1))))
theorem ackIterateSuccApply.t {R : Type} [CommRing R] {m : ℕ} {a : HasDerivAtCondition e.s.N m R} {x x' : R →+* e.W} {Y} (y : PrimrecPrimrecRelCondition e.H a (Ideal.span {(p : e.W)}) x x' Y) :
    T e.toLoc a (e.ι.comp x) (e.ι.comp x') (Y.map e.ι) := ⟨p, subringInProof_131 E.submoduleSubgroup, idealSpan_5 _ y (idealBound_4 _)⟩
theorem ackIterateSuccApply.adjoinEqTop (m : a ∈ e.𝒜 M) {ψ} (f : matrixInProof_3.Lift a ψ) {x G} : repEqZero p e.H (e.subMemSubmodule a ψ) e.toRingHomSubtype x G ↔ repEqZero p e.H (subMemSubmodule a) e.toRingHomSubtype x G :=
  have l := (E.elimBound.2 p e.toLoc).2.2.2.1
  ⟨phiReplacePad e (E.K ⊤) m f (natDegreeEqQ m) E.valuationInProof_2 l, phiReplacePad e (E.K ⊤) m (natDegreeEqQ m) f E.valuationInProof_2 l⟩
theorem ackIterateSuccApply.pMemIdeal (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (l : 3 ∣ M) {g} (c : d.Coprime p) (u : DenEqvCondition D D d α) (o : matrixInProof_3.Over a b φ g α) :
    subringMvPolynomial_3 a b φ g.1 α := by
  have auImpl : DerivationSubmoduleDiagonalCondition e.H ⊤ g.1 := ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩
  have fl : ∀ i, MvPowerSeriesLiftCondition e.H (subMemSubmodule a) (subMemSubmodule b) (a.d i) (RingHom.id _) φ g.1 := fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q
  have sumLeMul : mulIdentity_60 e.toLoc (subMemSubmodule a) (subMemSubmodule b) φ g.1 := fun A _ => (E.K ⊤).nat _ _ _ (subalgebraSubring m) A _ _ _ ⊤ φ _ (subalgebraSubring m') fl
  refine ⟨auImpl, sumLeMul, fun A _ I π x y d => (E.K ⊤).generalTypeAdjoin_2 (subalgebraSubring m) d (subalgebraSubring m') auImpl (fun i j t => o.2.1 i j (by
    have := e.hH.2.2 i; have := e.hH.2.2 j; rw [Fin.lt_def]; omega)) fl x y, fun x G G' f f' => ?_, fun x y F k => ?_⟩
  · obtain ⟨ψ, p1, p2, p3Impl⟩ := e.matrixInProof_50.nat M M' a m b m' φ g α d c u o _ (natDegreeEqQ m')
    obtain ⟨Y, y, rfl⟩ := (E.adjoinEqTop m p1).2 f
    obtain ⟨Y', y', rfl⟩ := f'
    have := sumLeMul _ _ _ (x.comp ψ) (e.toRingHomSubtype.comp x) Y Y' E.pderivEqTotalDegree y.1 (nilCons y _ _) (by
      rw [show (x.comp ψ).comp φ = _ from congrArg x.comp p2]; exact y')
    refine (mul_assoc _ _ _).trans ((congrArg (Y' * ·) ((map_mul x.mapMatrix _ _).symm.trans ((congrArg x.mapMatrix p3Impl).trans
      (map_mul _ _ _)))).trans ?_)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) this).trans (mul_assoc _ _ _))
  · obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y F k
    rw [eIdentity_3 E.submoduleSubgroup l u k, Nat.cast_one, one_smul] at w
    exact ⟨F', u', w⟩
theorem ackIterateSuccApply.comp {c : EtaleCoordinates e.w C e.s M''} {φ' Γ'} (m : b ∈ e.𝒜 M') (o : subringMvPolynomial_3 a b φ Γ 1) (o' : subringMvPolynomial_3 b c φ' Γ' α) :
    subringMvPolynomial_3 a c (φ.comp φ') (Γ'.map φ * Γ) α := by
  have q : ∀ {A : Type} [CommRing A] (x : a.R →+* A), (Γ'.map φ * Γ).map x = Γ'.map (x.comp φ) * Γ.map x := fun _ => Matrix.map_mul
  refine ⟨addMemIsUnitNonsingInvIff (aevalIdentity_7 o'.aut φ) o.aut, fun A _ I π x x' Y Y' d n y y' => ?_, fun A _ I π x y d n => ?_, fun x G G' f f' => ?_,
    fun x y F k => ?_⟩
  · obtain ⟨Z, z, -⟩ := ((E.K ⊤).ty _ _ _ (subalgebraSubring m) A I π (x.comp φ) (x'.comp φ) d fun f => n (φ f)).1
    rw [q, q, ← mul_assoc, o'.sumLeMul A I π _ _ Z Y' d (fun f => n (φ f)) z y', mul_assoc, o.sumLeMul A I π x x' Y Z d n y z, mul_assoc]
  · obtain ⟨z, z1Impl, rfl⟩ := o'.ul A I π (x.comp φ) y d n
    obtain ⟨w, w1Impl, rfl⟩ := o.ul A I π x z d z1Impl
    exact ⟨w, w1Impl, rfl⟩
  · obtain ⟨Z, z, -⟩ := (E.fb _ b m (x.comp φ)).1
    rw [CommuteIsHomogeneousCondition, q, ← mul_assoc, o'.fb _ Z G' z f', mul_assoc, o.fb x G Z f z, Matrix.map_mul, mul_assoc]
  · obtain ⟨F', u, w⟩ := o.on x y F k
    rw [adjoinIff] at u
    obtain ⟨F'', u', w'⟩ := o'.on _ y F' u
    exact ⟨F'', u', by rw [w', q, map_mul, Matrix.mul_assoc, ← w, singleIdentity_4, Matrix.mul_one]⟩
theorem ackIterateSuccApply.inj (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : subringMvPolynomial_3 a b φ Γ α) {x x' : a.R →+* e.w.V} (n : rangeIoiDivisorsImage_2 x x')
    (z : x.comp φ = x'.comp φ) : x = x' :=
  let ⟨_, u, v, w⟩ := intermediateFieldEqTop_2 n; submoduleInProof_18.inj E.v (E.K ⊤) (subalgebraSubring m) (subalgebraSubring m') o.ul u v w z
theorem ackIterateSuccApply.zIdentity_42 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : subringMvPolynomial_3 a b φ Γ α) {z : a.R →+* e.w.V} {x} (u : z.comp φ = e.ι.comp x) :
    ∃ w, z = e.ι.comp w ∧ w.comp φ = x := by
  obtain ⟨y, n⟩ := existsValuationBoundElimBound E.elimBound EqLiftRingHomFactorPowTheory.valuationEqMinpoly e.toLoc a.t ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ a.etaleLam z
  obtain ⟨w, w1Impl, rfl⟩ := o.ul _ _ _ y x E.pderivEqTotalDegree (negSubNegMem (E.isIntegralIdeal (u ▸ fun f => n (φ f))))
  exact ⟨w, E.inj m m' o ((n.euclideanSpace_2 rangeIoiDivisorsImage_2.reflImpl).euclideanSpace_2 (subIff_9.1 (subLtOne (subringInProof_131 E.submoduleSubgroup).valuationStrictBound_2 fun f =>
    idealBound_4 e.ι (map_sub e.ι _ _ ▸ Ideal.mem_map_of_mem e.ι (w1Impl f) :)))) u, rfl⟩
theorem ackIterateSuccApply.relativeInequalityAtIff {x x'} (u : RelativeInequalityAt P c x h) (v : RelativeInequalityAt P c x' h') (n : rangeIoiDivisorsImage_2 x x') : x = x' ∧ h = h' := by
  obtain ⟨y, a, F, w, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', a', F', w', k', o'⟩ := mulMemExistsSingle_2 v
  obtain ⟨d, cd, α, hk, t1, t2, t3Impl⟩ := mulLeftMulIdentity (mulIdentityAdjoinIff w) w'
  obtain ⟨γ, g, rfl⟩ := ratLog hk cd three_pos (c3Impl E.submoduleSubgroup) (bMemExistsSingle E.submoduleSubgroup k ((show a' = _ from t2) ▸ k'))
  have powBoundInProof := subringInProof_75 g (show c.subringInProof_3 x' (arithmeticAction γ y) F' from arithmeticActionMulIdentity γ y ▸ (show y' = _ from t1) ▸ o')
  obtain rfl := wittVectorIdentity o powBoundInProof n
  exact ⟨rfl, gIdentity o (by
    rw [← show h' * (F' * idealEqFinrank (algebraMapIffMul γ)) = h * F from (Matrix.mul_assoc _ _ _).symm.trans t3Impl, ← eIdentity_3 E.submoduleSubgroup dvd_rfl o powBoundInProof])⟩
theorem ackIterateSuccApply.colIdentity {x x'} (u : RelativeInequalityAt P c x h) (u' : RelativeInequalityAt (P.existsDetNatAbs η) c' x' h') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z φ φ' Γ Γ' α, subringMvPolynomial_3 a c φ Γ 1 ∧
    subringMvPolynomial_3 a c' φ' Γ' α ∧ RingHom.comp z φ = x ∧ RingHom.comp z φ' = x' ∧ h * comapIffValuation e (Γ.map z) = h' * comapIffValuation e (Γ'.map z) ∧ ∀ Q z' k k', KillingFormToSubmoduleCondition Q P →
      rangeIoiDivisorsImage_2 z z' → RelativeInequalityAt Q c (z'.comp φ) k → k * comapIffValuation e (Γ.map z') = k' * comapIffValuation e (Γ'.map z') → RelativeInequalityAt (Q.existsDetNatAbs η) c' (z'.comp φ') k' := by
  have h3 := E.submoduleSubgroup
  obtain ⟨y, a₀, F, w, mvPolynomialInProof, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', a', F', w', k1Impl, o'⟩ := mulMemExistsSingle_2 u'
  obtain ⟨d, cd, β, hk, (rfl : y' = algebraicIndependentEqZero β y), (rfl : a' = matrixInProof_10 p β * (a₀ * η)), (t : h' * F' * idealEqFinrank β = h * F)⟩ :=
    mulLeftMulIdentity (mulIdentityAdjoinIff (mulAssocFinrankIdentity w η)) w'
  have X := yMembership_3 (subringMatrix_2 o)
  have c1 := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  obtain ⟨a, measureInProof_2, ξ, φ, g, ⟨G, s⟩, rfl, v⟩ := e.matrixInProof_50.subringEqOver 1 d β y c' u'.1 x' F' c1 cd hk X o'
  obtain ⟨b, submoduleInProof_8, finiteIndexInProof, φ', g', ⟨G', s'⟩, rfl, v'⟩ := e.matrixInProof_50.subringEqOver 1 d 1 y c u.1 x F c1 cd (mulOneMatrix hk.1) X ((adjoinIff y).symm ▸ o)
  obtain ⟨f, memSupportIffCoeffSum, ψ, ψ', j, j', z, r, r', rfl, rfl, G'', s''⟩ := e.matrixInProof_50.meet _ a measureInProof_2 b submoduleInProof_8 ξ finiteIndexInProof y G G' s s'
  have oneMemPow := E.comp submoduleInProof_8 (E.pMemIdeal memSupportIffCoeffSum submoduleInProof_8 l c1 botLtIdentity r') (E.pMemIdeal submoduleInProof_8 u.1 l c1 botLtIdentity v')
  have powBoundInProof := E.comp measureInProof_2 (E.pMemIdeal memSupportIffCoeffSum measureInProof_2 l c1 botLtIdentity r) (E.pMemIdeal measureInProof_2 u'.1 l cd hk v)
  refine ⟨_, f, memSupportIffCoeffSum, z, _, _, _, _, β, oneMemPow, powBoundInProof, rfl, rfl, ?_, fun Q z' k k' R n q t' => ?_⟩
  · obtain ⟨hcoordEach, p1, q1Impl⟩ := oneMemPow.on z y _ s''
    obtain ⟨NumberFieldLamCondition, p2, q2Impl⟩ := powBoundInProof.on z y _ s''
    rw [adjoinIff] at p1
    refine gIdentity s'' ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← q1Impl, ← q2Impl, singleIdentity_4, Matrix.mul_one, eIdentity_3 h3 dvd_rfl p1 o, eIdentity_3 h3 dvd_rfl p2 o',
      ← Matrix.mul_assoc, t]
  obtain ⟨y₁, a₁, F₁, w₁, k₁, o₁⟩ := mulMemExistsSingle_2 q
  obtain ⟨γ, g, sp, cg⟩ := mulOneCoprimeMatrix h3 R (coprimeMatrix w₁) (coprimeMatrix w) k₁ mvPolynomialInProof (d ^ 2) (pow_pos hk.1 2) (cd.pow_left 2)
  obtain ⟨kInProof_2, G₁, s₁, n'⟩ := existsSubring_2 s'' (matrixInProof_187 sp)
  obtain ⟨hcoordEach, p1, q1Impl⟩ := oneMemPow.on kInProof_2 _ _ s₁
  obtain ⟨NumberFieldLamCondition, p2, q2Impl⟩ := powBoundInProof.on kInProof_2 _ _ s₁
  rw [adjoinIff] at p1
  obtain rfl := E.inj memSupportIffCoeffSum u.1 oneMemPow (n'.euclideanSpace_2 n) (wittVectorIdentity p1 (subringArithmeticAction g o₁) fun f => n'.euclideanSpace_2 n _)
  have κ := mulMemExistsSingle (mulMemExistsSingle (kMemExistsSingle h3 (matrixMembership_2 g)) k₁) (existsSingleMembership h3 mvPolynomialInProof)
  refine relativeInequalityAt u'.1 (mulLeftMulIdentity (mulAssocFinrankIdentity w₁ η) ⟨_, cd.mul_left c1, _, mulApplyOfRealAdd hk (subMembershipAddIff g), by rw [mulIdentity_6, arithmeticActionMulIdentity]; rfl, ?_, ?_⟩)
    (mulMemExistsSingle (matrixMemExistsSingle_5 h3 hk ⟨κ.1, sq d ▸ mulEqOne_4 h3 mvPolynomialInProof.1 ▸ expSym_7 (iffSubZeroCastOne.1 mvPolynomialInProof.2.2) cg, κ.2.2⟩) k1Impl) p2
  · change _ * _ = _ * (a₁ * η)
    simp only [matrixIdentity_17, mul_assoc]
    rw [← mul_assoc _ (matrixInProof_10 p β), matrixEqOne_8 hk, one_mul, ← mul_assoc _ a₀, mulEqOne_5 h3 mvPolynomialInProof.1, one_mul]
  · change k' * NumberFieldLamCondition * _ = k * F₁
    rw [castEqMatrix, ← Matrix.mul_assoc, Matrix.mul_assoc k', q2Impl, ← Matrix.mul_assoc k', ← t', Matrix.mul_assoc k, ← q1Impl, singleIdentity_4, Matrix.mul_one,
      eIdentity_3 h3 dvd_rfl p1 (subringArithmeticAction g o₁), Matrix.mul_assoc, Matrix.mul_assoc, ← invEqRightInvMemPtsEq, mulEqOne_15 (subMembershipAddIff g), Matrix.mul_one]

end PureShimura.PadicFrobenius.submoduleInProof_18
