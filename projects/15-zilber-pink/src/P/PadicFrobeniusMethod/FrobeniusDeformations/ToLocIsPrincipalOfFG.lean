import P.PadicFrobeniusMethod.FrobeniusDeformations.AtTopMemSubMembership
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.FrobeniusDeformations.SMODIsPrecomplete
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Restrict

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
theorem subringGtTop {Q : ∀ {n l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l → ℕ → ChevalleyGroups.LtImpl l → Prop} (h : ChevalleyGroups.ForAllDataInProof Q) : subringInProof_10 fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem laurentPolynomial {Q : ∀ (_ : ℕ) {n l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop} (h : CharZeroLieRingCondition Q) :
    subringInProof_10 fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := (subringGtTop h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ mvPolynomialIsHomogeneous l (finsuppLeN e.tosubmoduleInProof_7)⟩
theorem subInProof_4 {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : CharZeroCondition_3 Q) : subringInProof_10 fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h g.tosubmoduleInProof_7; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem subringGt_12 {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} (h : SubgroupTopCondition_2 Q) : subringInProof_10 fun e => ∃ c, Q e c :=
  fun D C g s => let ⟨c, h0, u⟩ := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
variable (e) in
structure submoduleSubmonoidEnd : Prop where
  k : submoduleInProof_18.submoduleSubmonoidEnd p e.H e.μ ⊤
  fb : ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition _ m R), a.SubringLamCondition p e.H e.μ ⊤ → LiftSubmoduleCondition p e.H e.μ ⊤ a
  elimBound : SubringCountableCondition
  rel : ∀ (F : Type) [CommRing F] (A : Subring F) (j : e.W →+* F), (∀ w, j w ∈ A) → ∀ g ∈ ChevalleyGroups.G e.H ⊤ A,
    Lie.IsUnitCondition e.H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ ChevalleyGroups.G e.H ⊤ A, g * g' = 1
theorem subringInProof_56 (w : SubringCountableCondition) {c : ℕ} (l : c < p) {F : Type} [CommRing F] {A : Subring F} (j : e.W →+* F) (h : ∀ w, j w ∈ A) : ChevalleyGroups.SubringLamCondition c A := by
  obtain ⟨a, b, t⟩ : IsCoprime (c.factorial : e.W) p := Nat.Coprime.cast (mvPolynomialIsHomogeneous.coprime_factorial_of_lt l).symm
  obtain ⟨u, s⟩ := (isUnit_of_mul_isUnit_right (submoduleInProof_18.matrixBound_22 (z := a * c.factorial) (w.2 p e.toLoc).2.1.2
    (Ideal.mem_span_singleton'.2 ⟨-b, by linear_combination -t⟩))).exists_left_inv
  exact ⟨j u, h u, by simpa using congrArg j s⟩
theorem subfieldInProof_5 (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (w : SubringCountableCondition) : subringInProof_10 submoduleSubmonoidEnd := ((laurentPolynomial (submoduleInProof_18.subfieldInProof_5 ty nat idealIdentity)).depGt ((laurentPolynomial fb).depGt
  (subringGtTop ChevalleyGroups.genSubmodule))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (subringInProof_56 w l j h)).2.1⟩
variable {L L' d : ℕ} {a : EtaleCoordinates e.w 𝒞 e.s L} {b : EtaleCoordinates e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : FlipCondition e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : FlipCondition D.n ℚ}
theorem submoduleNilCons {φ₀} (h : PrimrecPrimrecRelCondition e.H (e.subMemSubmodule a φ₀) I x x' Y) : SubringSubtypeCondition_2 a I x x' Y := fun _ => submoduleInProof_18.nilCons h _ _
theorem idealSpan_14 (h : SubringSubtypeCondition_2 a I x x' Y) (τ : A →+* B) {J : Ideal B} (l : I ≤ J.comap τ) : SubringSubtypeCondition_2 a J (τ.comp x) (τ.comp x') (Y.map τ) :=
  fun φ => idealSpan_5 (h φ) τ l
theorem topIff : MatrixLiftCondition_3 a φ G x k ↔ DerivationSubmoduleDiagonalCondition e.H ⊤ k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k ∧ ∃ G₁, MatrixLiftCondition e a φ x G₁ ∧ CommuteIsHomogeneousCondition φ G₁ G k :=
  ⟨fun ⟨φ₀, l, u, v, G₁, w, z⟩ => ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩, fun ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩ => ⟨φ₀, l, u, v, G₁, w, z⟩⟩
theorem famLoc (h : MatrixLiftCondition_3 a φ G x k) (τ : A →+* B) {ψ : B →+* B} (t : ψ.comp τ = τ.comp φ) :
    MatrixLiftCondition_3 a ψ (G.map τ) (τ.comp x) (k.map τ) := let ⟨φ₀, l, u⟩ := h; ⟨φ₀, l, famInProof_15 u τ t⟩
theorem natDegreeBound (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : e.v.ν u.1 ≤ e.v.ν v.1) : v ∣ u :=
  have z : v.1 ≠ 0 := fun t => z (Subtype.ext t)
  ⟨⟨u.1 / v.1, (e.valuationLePow_2 _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem idealBound_8 (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : u ∈ maximalIdeal _) : ∃ k, Ideal.span {u} ^ k ≤ Ideal.span {v} := by
  obtain ⟨k, t⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos fun t => z (Subtype.ext t)) ((valuationBound e u).1 h)
  exact ⟨k, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]; exact natDegreeBound e z (by simpa using t.le)⟩
theorem maximalIdealMembership_2 (e : Loc p) : (p : e.w.V) ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 e.w.lt
theorem qDvdA {x x' : a.R →+* e.w.V} (m : distLeAdd (maximalIdeal _) x x') :
    ∃ ϖ ∈ maximalIdeal e.w.V, (p : e.w.V) ∈ Ideal.span {ϖ} ∧ distLeAdd (Ideal.span {ϖ}) x x' := by
  classical
  obtain ⟨f, h, -⟩ := a.etaleLam
  have t : ((f.comp MvPolynomial.C).comp (Int.castRingHom (ZMod p))).FiniteType := (RingHom.FiniteType.comp
    (.of_finitePresentation ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 h).2.finitePresentation)
    (RingHom.finiteType_algebraMap.2 inferInstance)).comp (.of_surjective _ (ZMod.ringHom_surjective _))
  rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at t
  obtain ⟨s, hs⟩ := t.1
  choose u hu using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : a.R)})
  let T : Finset e.w.V := insert (p : e.w.V) (s.image fun r => x' (u r) - x (u r))
  obtain ⟨ϖ, w⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (T : Set e.w.V)) ⟨T, rfl⟩
  have w : ∀ v ∈ T, v ∈ Ideal.span {ϖ} := fun v h => w.le (Ideal.subset_span h)
  have finrankEqSubmodule := w p (Finset.mem_insert_self _ _)
  refine ⟨ϖ, (Ideal.span_le (s := T)).2 (fun v h => ?_) (‹_ = Submodule.span _ {ϖ}›.ge (Submodule.mem_span_singleton_self _)), finrankEqSubmodule, fun r => ?_⟩
  · obtain rfl | h := Finset.mem_insert.1 h
    · exact maximalIdealMembership_2 _
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h; exact m _
  let q : ∀ x : a.R →+* e.w.V, a.R ⧸ Ideal.span {(p : a.R)} →+* e.w.V ⧸ Ideal.span {ϖ} := fun x =>
    Ideal.quotientMap _ x (idealLeComap x (map_natCast x p ▸ finrankEqSubmodule))
  have : (q x').toIntAlgHom = (q x).toIntAlgHom := AlgHom.ext_of_adjoin_eq_top hs fun r h => by
    rw [← hu r]; exact Ideal.Quotient.eq.2 (w _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ r))
namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e)
include κ
theorem submoduleSubgroup : 3 < p := κ.k.hp.2
theorem pderivEqTotalDegree (P : IsRegularIsAdicCompleteCondition p A) : RangeIsAlgClosedCondition p (Ideal.span {(p : A)}) p := submoduleInProof_18.factorialMemIdeal mvPolynomialIsHomogeneous κ.submoduleSubgroup P
theorem valuationLtOne (P : IsRegularIsAdicCompleteCondition p A) : TwoFamGenSymData e.H e.μ A := κ.k.valuationLtOne A _ P.2 (Ideal.mem_span_singleton_self _)
theorem pW : IsRegularIsAdicCompleteCondition p e.W := (κ.elimBound.2 p e.toLoc).2.1
theorem liftInProof : Lift p e.toRingHomSubtype := (κ.elimBound.2 p e.toLoc).2.2.2.1
theorem maximalIdealEqIdeal : maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, t⟩ := (κ.elimBound.2 p e.toLoc).1.2; t.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem aevalIdentity_5 : (maximalIdeal e.w.V).comap e.ι = Ideal.span {(p : e.W)} :=
  ((κ.maximalIdealEqIdeal ▸ maximalIdeal.isMaximal e.W).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
    (idealLeComap _ (map_natCast e.ι p ▸ maximalIdealMembership_2 _))).symm
theorem dotProductInProof {g : FlipCondition e.s.N e.K} (h : g ∈ ChevalleyGroups.G e.H ⊤ ⊤) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', u, v⟩ := κ.rel _ ⊤ e.W.subtype (fun _ => trivial) g h
  rw [inv_eq_right_inv v]; exact ⟨v, mul_eq_one_comm.1 v, u⟩
theorem subalgebraEqTop {g : FlipCondition e.s.N e.K} (h : g ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring) :
    g⁻¹ ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring ∧ ∃ k : FlipCondition e.s.N e.W, k.map e.W.subtype = g ∧ DerivationSubmoduleDiagonalCondition e.H ⊤ k := by
  obtain ⟨s, t, g', u, v⟩ := κ.rel _ _ e.W.subtype (fun w => w.2) g h
  have t' := (κ.rel _ _ e.W.subtype (fun w => w.2) g' u).2.1
  have i : Function.Injective fun M : FlipCondition e.s.N e.W => M.map e.W.subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨inv_eq_right_inv v ▸ u, of fun i j => ⟨_, t i j⟩, rfl, ⟨.of_mul_eq_one (of fun i j => ⟨_, t' i j⟩) (i
    (Matrix.map_mul.trans (v.trans (Matrix.map_one _ rfl rfl).symm))), fun z => i ?_⟩, fun _ _ _ => trivial⟩
  simp only [Matrix.map_mul, ← algebraMapIdentity_2, ← ringHomMapMulVecEq]
  exact s.2 _
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : RangeIsAlgClosedCondition p I π) (m : distLeAdd (Ideal.span {π}) x x')
include P m
theorem existsValuationBoundX : ∃ Y, SubringSubtypeCondition_2 a I x x' Y :=
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha; (κ.k.ty _ _ _ (submoduleInProof_18.phiReplace e ha l) A I π x x' P m).1.exists.imp fun _ => submoduleNilCons
theorem yIdentity_12 (h : SubringSubtypeCondition_2 a I x x' Y) (h' : SubringSubtypeCondition_2 a I x x' Y') : Y = Y' :=
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha; (κ.k.ty _ _ _ (submoduleInProof_18.phiReplace e ha l) A I π x x' P m).1.unique (h _) (h' _)
theorem subalgebraIdeal (h : SubringSubtypeCondition_2 a I x x' Y) : DerivationSubmoduleDiagonalCondition e.H ⊤ Y ∧ ChevalleyGroups.ForAllDataStdCondition (Ideal.span {π}) Y 1 :=
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha; ((κ.k.ty _ _ _ (submoduleInProof_18.phiReplace e ha l) A I π x x' P m).2 Y (h _)).imp_right (·.1)
theorem xInProof_5 (h : SubringSubtypeCondition_2 a I x x' Y) (m' : distLeAdd (Ideal.span {π}) x' x'') (h' : SubringSubtypeCondition_2 a I x' x'' Y') : SubringSubtypeCondition_2 a I x x'' (Y' * Y) :=
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha; submoduleNilCons (((κ.k.ty _ _ _ (submoduleInProof_18.phiReplace e ha l) A I π x x' P m).2 Y (h _)).2.2.2 _ _ m' (h' _))
theorem normLePadicAlgCl (h : SubringSubtypeCondition_2 a I x x' Y) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha
  obtain rfl := κ.k.normLePadicAlgCl (submoduleInProof_18.phiReplace e ha l) P m (h _) f
  exact ⟨rfl, κ.yIdentity_12 ha P m h (submoduleNilCons (κ.k.ackMembership (submoduleInProof_18.phiReplace e ha l) P x))⟩
theorem coeffEqSupport {c} (h : ∀ i, a.d i c = 0) : x c = x' c := by
  obtain ⟨φ, l⟩ := submoduleInProof_18.existsMatrixLift e ha
  have o := submoduleInProof_18.phiReplace e ha l
  obtain ⟨Y, t⟩ := κ.existsValuationBoundX ha P m
  obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin e.s.N)
  · rw [(κ.normLePadicAlgCl ha P m t fun i => z.elim i).1]
  have := κ.k.nat _ _ _ o A _ _ _ ⊤ (.id _) (scalar _ c) o (fun i => by
    have : (scalar (Fin e.s.N) c).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c, h]
    exact (congrArg (· + _) this).trans ((zero_add _).trans (scalar_commute c (fun _ => .all _ _) _).eq)) I π x x' Y Y P m (t φ) (t φ)
  rw [scalar_apply, diagonal_map (map_zero _), diagonal_map (map_zero _), ← scalar_apply, ← scalar_apply,
    ← (scalar_commute _ (fun _ => .all _ _) _).eq, (κ.subalgebraIdeal ha P m t).1.1.1.mul_left_inj] at this
  simpa using congrFun₂ this i i
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem contDiffAtEqFderiv_2 (h : SubringSubtypeCondition_2 a I x x' Y) (h' : SubringSubtypeCondition_2 b I (x.comp η) (x'.comp η) Y') : Y' * g.1.map x = g.1.map x' * Y :=
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha; let ⟨_, l'⟩ := submoduleInProof_18.existsMatrixLift e hb
  κ.k.nat _ _ _ (submoduleInProof_18.phiReplace e ha l) A _ _ _ ⊤ η g.1 (submoduleInProof_18.phiReplace e hb l') (prodIdentityMatrix o _ _) I π x x' Y Y' P m (h _) (h' _)
theorem idealComapMulAssoc (h : SubringSubtypeCondition_2 a I x x' Y) : SubringSubtypeCondition_2 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x) := by
  obtain ⟨Y', t⟩ := κ.existsValuationBoundX hb P (idealComap m η)
  rwa [← κ.contDiffAtEqFderiv_2 ha P m hb o h t, mul_assoc, mulEqOne_23, mul_one]
omit m in
theorem generalTypeAdjoin_2 {y} (m : distLeAdd (Ideal.span {π}) (x.comp η) y) : ∃ x', distLeAdd (Ideal.span {π}) x x' ∧ x'.comp η = y :=
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e ha; let ⟨_, l'⟩ := submoduleInProof_18.existsMatrixLift e hb
  κ.k.generalTypeAdjoin_2 (submoduleInProof_18.phiReplace e ha l) P (submoduleInProof_18.phiReplace e hb l') (isUnitOneSmul o) (matrixIffOver o) (prodIdentityMatrix o _ _) x y m
end
section
variable (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ)
include P l
theorem existsSubmodulePhiReplace (x : a.R →+* A) : ∃ G, MatrixLiftCondition e a φ x G :=
  let ⟨φ₀, u⟩ := submoduleInProof_18.existsMatrixLift e ha; (κ.fb _ _ _ (submoduleInProof_18.phiReplace e ha u) A φ x P l).1.exists.imp fun _ h => ⟨φ₀, u, h⟩
theorem submodulePhiReplace (h : MatrixLiftCondition e a φ x G) {φ₀} (u : matrixInProof_3.Lift a φ₀) : repEqZero p e.H (e.subMemSubmodule a φ₀) φ x G :=
  let ⟨_, v, w⟩ := h; submoduleInProof_18.phiReplacePad e κ.k ha v u P l w
theorem submoduleInProof_116 (h : MatrixLiftCondition e a φ x G) : submoduleInProof_38 p e.H e.μ ⊤ G := let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (submoduleInProof_18.phiReplace e ha v) A φ x P l).2 G w).1
theorem submodulePhiReplace_2 (h : MatrixLiftCondition e a φ x G) (h' : MatrixLiftCondition e a φ x' G') (t : SubringSubtypeCondition_2 a (Ideal.span {(p : A)}) x x' Y) : CommuteIsHomogeneousCondition φ G G' Y :=
  let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (submoduleInProof_18.phiReplace e ha v) A φ x P l).2 G w).2.2 x' G' Y (κ.submodulePhiReplace ha P l h' v) (t _)
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : DenEqvCondition D D d α) (o : Over a b η g α)
include hb c h o
theorem matrixNat (u : MatrixLiftCondition e a φ x G) (v : MatrixLiftCondition e b φ (x.comp η) G') : CommuteIsHomogeneousCondition φ G G' (g.1.map x) := by
  obtain ⟨ψ, v, Y', t', rfl⟩ := v
  obtain ⟨ψ', w, s, z⟩ := e.matrixInProof_50.nat L L' a ha b hb η g α d c h o ψ v
  obtain ⟨Y, t, rfl⟩ := κ.submodulePhiReplace ha P l u w
  have := κ.contDiffAtEqFderiv_2 ha (κ.pderivEqTotalDegree P) t.1 hb o (submoduleNilCons t) (by
    have := submoduleNilCons t'; rwa [show (x.comp η).comp (e.subMemSubmodule b ψ).φ = (x.comp ψ').comp η from congrArg x.comp s.symm] at this)
  have z := congrArg (·.map x) z
  simp only [Matrix.map_mul] at z
  exact (mul_assoc _ _ _).trans ((congrArg (Y' * ·) z).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) this).trans (mul_assoc _ _ _))))
theorem mulIff_13 : MatrixLiftCondition_3 a φ G x (k * g.1.map x) ↔ MatrixLiftCondition_3 b φ G (x.comp η) k := by
  have u := aevalIdentity_7 (isUnitOneSmul o) x
  have f := kerRange (matrixIffOver o) x
  have i := mul_nonsing_inv_cancel_right _ k (analyticAtGtDet u)
  simp only [topIff]
  refine ⟨fun ⟨r, s, G₁, t, z⟩ => ⟨i ▸ addMemIsUnitNonsingInvIff r (isAlgebraicValuation u), aIdentityAddMem f (analyticAtGtDet u).isRegular s, ?_⟩, fun ⟨r, s, G₁, t, z⟩ => ⟨addMemIsUnitNonsingInvIff r u, mulEqSubmodule s f, ?_⟩⟩
  · exact (κ.existsSubmodulePhiReplace hb P l _).imp fun _ v => ⟨v, i ▸ coeffMemW (continuousAtGtOfReal (κ.matrixNat ha P l hb c h o t v) (analyticAtGtDet u)) z⟩
  · exact (κ.existsSubmodulePhiReplace ha P l _).imp fun _ v => ⟨v, coeffMemW (κ.matrixNat ha P l hb c h o v t) z⟩
theorem mulIffMulAssoc (u : MatrixLiftCondition_3 a φ G x k) : MatrixLiftCondition_3 b φ G (x.comp η) (k * g⁻¹.1.map x) :=
  (κ.mulIff_13 ha P l hb c h o).1 (by rwa [mul_assoc, mulEqOne_18, mul_one])
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem arithmeticEqMvPolynomial : IsUnit (Matrix.of fun i j => a.d i (η (b.t j))).det := by
  obtain ⟨φ, l⟩ := submoduleInProof_18.existsMatrixLift e ha
  obtain ⟨φ', l'⟩ := submoduleInProof_18.existsMatrixLift e hb
  have P : IsRegularIsAdicCompleteCondition p a.R := ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩
  have m := Ideal.mem_span_singleton_self (p : a.R)
  have : ∀ j : Fin e.s.m, ∃ v : Fin e.s.m → a.R, ∀ i, (p : a.R) ∣ (1 : FlipCondition e.s.m a.R) j i - ∑ r, v r * a.d r (η (b.t i)) := fun j => by
    obtain ⟨y, ⟨u, v⟩, -⟩ := (submoduleInProof_18.phiReplace e hb l').etaleLam _ _ a.tendstoGtCompletion m η (fun i => η (b.t i) + p * (1 : FlipCondition e.s.m a.R) j i) fun i =>
      (congrArg (· ∈ Ideal.span {(p : a.R)}) (add_sub_cancel_left (η (b.t i)) _)).mpr (Ideal.mul_mem_right _ _ m)
    obtain ⟨x, s, rfl⟩ := κ.generalTypeAdjoin_2 ha (x := .id _) (κ.pderivEqTotalDegree P) hb o u
    choose w hw using fun i => Ideal.mem_span_singleton.1 (s (a.t i))
    refine ⟨w, fun i => ?_⟩
    obtain ⟨z, t⟩ := submoduleInProof_18.arrGt (submoduleInProof_18.phiReplace e ha l) m s (Ideal.span_singleton_pow _ 2).le (fun i => ⟨_, hw i⟩) (η (b.t i))
    refine ⟨z, a.aevalMemSubmodule_2.left ?_⟩
    have v : x (η (b.t i)) = _ := v i
    have hw : ∀ i, x ((e.subMemSubmodule a φ).t i) - RingHom.id _ ((e.subMemSubmodule a φ).t i) = _ := hw
    simp only [hw, v] at t
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_two, ← t, RingHom.id_apply, add_sub_add_left_eq_sub]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  choose v hvImpl using this
  refine isUnitIdentity ((Ideal.span_singleton_le_iff_mem _).2 (FrobeniusMatrices.arithmeticEqMvPolynomial P)) ?_
  rw [RingHom.map_det]
  refine isUnit_det_of_left_inverse (B := (Ideal.Quotient.mk _).mapMatrix (of v)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : a.R)})).mapMatrix]
  exact Matrix.ext fun i j => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hvImpl i j))).symm
theorem zModIdentity_9 {x x' : a.R →+* e.w.V} (m : distLeAdd (maximalIdeal _) x x') (h : x.comp η = x'.comp η) : x = x' := by
  obtain ⟨φ, l⟩ := submoduleInProof_18.existsMatrixLift e ha
  obtain ⟨ϖ, w, finrankEqSubmodule, m⟩ := qDvdA m
  have P := (κ.elimBound.2 p e.toLoc).2.2.1
  let δ : Fin e.s.m → e.w.V := fun i => x' (a.t i) - x (a.t i)
  obtain ⟨π, s⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range δ)) (Submodule.fg_span (Set.finite_range δ))
  have d : ∀ i, π ∣ δ i := fun i => Ideal.mem_span_singleton.1 (s.le (Ideal.subset_span ⟨i, rfl⟩))
  have le : ∀ J : Ideal e.w.V, (∀ i, δ i ∈ J) → π ∈ J := fun J t =>
    Ideal.span_le.2 (Set.range_subset_iff.2 t) (s.ge (Submodule.mem_span_singleton_self _))
  obtain rfl | z := eq_or_ne π 0
  · obtain ⟨k, t⟩ := idealBound_8 e.toLoc P.1.ne_zero w
    exact ((submoduleInProof_18.phiReplace e ha l).etaleLam _ _ (submoduleInProof_18.isAdicCompleteInProof_2 P.2 ((Ideal.span_singleton_le_iff_mem _).2 finrankEqSubmodule) t) finrankEqSubmodule x _ fun i => m _).unique
      ⟨subSelfZeroMem, fun i => (sub_eq_zero.1 (zero_dvd_iff.1 (d i))).symm⟩ ⟨m, fun _ => rfl⟩
  obtain ⟨k, t⟩ := idealBound_8 e.toLoc (pow_ne_zero 2 z) w
  have u := (κ.arithmeticEqMvPolynomial ha hb o).map x
  rw [RingHom.map_det] at u
  obtain ⟨c, t⟩ := Ideal.mem_span_singleton.1 (le (Ideal.span {π ^ 2}) fun i => by
    rw [← vecMul_one δ, ← mul_nonsing_inv _ u, ← vecMul_vecMul]
    show ∑ j : Fin e.s.m, _ * _ ∈ _
    refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    have := submoduleInProof_18.arrGt (submoduleInProof_18.phiReplace e ha l) finrankEqSubmodule m t d (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun h _).symm, sub_add_cancel_left, dvd_neg] at this
    exact this.trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
  exact ((Ideal.span_singleton_le_iff_mem _).2 w (le _ fun i => m _) (.of_mul_eq_one c
    (mul_left_cancel₀ z (by rw [mul_one, ← mul_assoc, ← pow_two, ← t])))).elim
theorem existsBasis {x : a.R →+* e.w.V} {x₀} (h : x.comp η = e.ι.comp x₀) : ∃ x₁, x = e.ι.comp x₁ := by
  let q := Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.aevalIdentity_5.ge
  let ε := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' κ.aevalIdentity_5.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.elimBound.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((valuationBound _ _).2 t)).symm⟩⟩
  let z := ε.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (z (a.t i))
  obtain ⟨y, ⟨u, -⟩, -⟩ := EqLiftRingHomFactorPowTheory.valuationEqMinpoly p _ _ a.t ⟨a.aevalMemSubmodule_2, a.tendstoGtCompletion⟩ a.etaleLam _ _ κ.pW.2 (Ideal.mem_span_singleton_self _) z τ hτ
  have m : distLeAdd (maximalIdeal _) x (e.ι.comp y) := fun f =>
    Ideal.Quotient.eq.1 ((congrArg ε (DFunLike.congr_fun u f)).trans (ε.apply_symm_apply _))
  obtain ⟨x₁, s, t⟩ := κ.generalTypeAdjoin_2 ha (x := y) (κ.pderivEqTotalDegree κ.pW) hb o (y := x₀) fun f => κ.aevalIdentity_5.le (by
    have := negSubNegMem (idealComap m η) f
    rw [h] at this; exact Ideal.mem_comap.2 (map_sub e.ι _ _ ▸ this))
  exact ⟨x₁, κ.zModIdentity_9 ha hb o (matrixInProof_85 m (ringHomMapDetGt s _ κ.aevalIdentity_5.ge)) (by rw [h, ← t]; rfl)⟩
end submoduleSubmonoidEnd
theorem monoInProof_6 (k : subringInProof_10 submoduleSubmonoidEnd) : CoprimeMatrixCondition_2 := k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.mulIff_13 ha P l hb c h o, fun _ _ _ _ P m => κ.idealComapMulAssoc ha P m hb o⟩

end PureShimura.PadicFrobenius.X
