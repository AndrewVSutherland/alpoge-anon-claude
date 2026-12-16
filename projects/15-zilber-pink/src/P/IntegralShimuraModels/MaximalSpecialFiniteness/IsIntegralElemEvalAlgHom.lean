import P.IntegralShimuraModels.IntegralExpansions.CastGtMulMemCondition
import P.IntegralShimuraModels.IntegralExpansions.SubringPadicAlgCl

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius MvPowerSeries IsLocalRing
open scoped Classical
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {y : T.X} {p : ℕ} {I : toLexInProof m} {τ : matrixInProof_7 T} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
  {φ : κ →+* κ} {Φ : valuationSubringArithmeticAction T} {t t' : m.A V ⊤ →+* matrixInProof_9 T (matrixInProof_58 V)}

variable (m) in
def padicIntDistinct (w : matrixSubmodule V) : m.A V ⊤ := ⟨_, m.supportedMembership (c := w.1) w.2⟩
theorem mulMemLinearMap {Ω : Type} [CommRing Ω] [Algebra (matrixInProof_58 V) Ω] (β : m.A V ⊤ →+* Ω) (h : ∀ w, β (padicIntDistinct m w) = algebraMap _ Ω (residue _ w)) (c : Ω) :
    c ∈ Algebra.adjoin (matrixInProof_58 V) (.range fun i => β (onePointSubfield m V i)) ↔ ∃ a, β a = c := by
  refine ⟨fun q => Algebra.adjoin_le (S := ⟨β.range.toSubsemiring, fun r => (residue_surjective r).elim fun w e =>
    ⟨_, (h w).trans (congrArg _ e)⟩⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) q, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨b, q, e⟩ := m.powBoundInProof_5 (S := ((Algebra.adjoin (matrixInProof_58 V) (.range fun i => β (onePointSubfield m V i))).toSubring.comap β).map (m.A V ⊤).subtype)
    (fun c o => ⟨padicIntDistinct m ⟨c, o⟩, show β _ ∈ Algebra.adjoin _ _ from (h _).symm ▸ Subalgebra.algebraMap_mem _ _, rfl⟩)
    (fun i => ⟨onePointSubfield m V i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ q
variable (τ r φ Φ t t') in
structure DsImpl : Prop where
  co : ∀ a μ, coeff μ (t a) = polynomialIdentity V (coeff μ (τ a.1)) ∧ coeff μ (t' a) = polynomialIdentity V (coeff μ (τ (Φ a.1)))
  rationalPointAlgebraicNumbersMem : ∀ a : m.A V ⊤, τ a.1 ∈ subringMvPowerSeries_9 V _ ∧ τ (Φ a.1) ∈ subringMvPowerSeries_9 V _
  ker : ∀ a, r a = 0 ↔ t a = 0
  rel : ∀ a b c d, φ (r a) * r b = φ (r c) * r d ↔ t' a * t b = t' c * t d
  int : ∀ a, IsIntegral (m.A V ⊤) (Φ.symm a.1) → (φ.comp r).IsIntegralElem (r a)
theorem valuationBound_5 (ijImpl : ValuationSubringAevalCondition) (existsSubalgebraIsAlgebraic : RationalPointAlgebraicNumbers) (G : TwoFamGenSymData m V p) (R : mvPowerSeries r) (c : OverValuationCondition m V y I τ) (q : m.RationalPointInProof AlgebraicNumbersImpl y) (k : SubringMapsCondition Φ r r φ τ) :
    ∃ t t', DsImpl τ r φ Φ t t' := by
  have i := (ijImpl T m V p G y).2 I τ c
  let o := ((τ : T.R →+* matrixInProof_9 T ℂ).comp (m.A V ⊤).subtype).codRestrict (subringMvPowerSeries_9 V _) fun a => rationalPointAlgebraicNumbersMem existsSubalgebraIsAlgebraic G c q (i a).1
  let ψ : T.R →+* matrixInProof_9 T ℂ := (τ : T.R →+* matrixInProof_9 T ℂ).comp (Φ : T.R →+* T.R)
  let o' := (ψ.comp (m.A V ⊤).subtype).codRestrict (subringMvPowerSeries_9 V _) fun a => rationalPointAlgebraicNumbersMem existsSubalgebraIsAlgebraic G c q (k a).1
  have z : ∀ a, r a = 0 ↔ submoduleInProof_2 (o a) = 0 := fun a => (R.1 a).trans ((i a).2.symm.trans (submoduleEqZero_3 (o a)).symm)
  have j := IsFractionRing.injective (matrixInProof_9 T (matrixInProof_58 V)) (FractionRing (matrixInProof_9 T (matrixInProof_58 V)))
  generalize algebraMap (matrixInProof_9 T (matrixInProof_58 V)) (FractionRing (matrixInProof_9 T (matrixInProof_58 V))) = ι at j
  obtain ⟨θ, e⟩ := supIdentity r R.2 (ι.comp (submoduleInProof_2.comp o)) fun a => (z a).trans (map_eq_zero_iff ι j).symm
  have e' : ∀ a, θ (φ (r a)) = ι.comp (submoduleInProof_2.comp o') a := fun a => (mvPolynomialEqEval R (φ (r a))).elim fun b ⟨d, n, u⟩ =>
    mul_right_cancel₀ ((map_ne_zero θ).2 n) (by
      have := (submoduleEqZero_3 (o' a * o d - o b)).2 (show subringInProof_5 V (τ (Φ a.1) * τ d.1 - τ b.1) by
        simpa only [map_sub, map_mul] using (k a).2 b d u)
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [← map_mul, u, e, e]
      exact (congrArg ι this.symm).trans (map_mul ι _ _))
  refine ⟨submoduleInProof_2.comp o, submoduleInProof_2.comp o', fun a μ => ⟨coeffEqPolynomialIdentity _ μ, coeffEqPolynomialIdentity _ μ⟩, fun a => ⟨(o a).2, (o' a).2⟩, z, fun a b c d => by
    rw [← θ.injective.eq_iff, ← j.eq_iff, map_mul, map_mul, map_mul, map_mul, e, e, e', e']; rfl,
    fun a ⟨P, u, v⟩ => ⟨P, u, θ.injective ?_⟩⟩
  rw [Polynomial.hom_eval₂, e, show θ.comp (φ.comp r) = (ι.comp submoduleInProof_2).comp o' from RingHom.ext e', map_zero]
  refine (Polynomial.hom_eval₂ P o' (ι.comp submoduleInProof_2) (o a)).symm.trans ((congrArg _ (Subtype.ext ((Polynomial.hom_eval₂ P o' (subringMvPowerSeries_9 V _).subtype
    (o a)).trans ?_))).trans (map_zero _))
  have := (Polynomial.hom_eval₂ P _ ψ _).symm.trans ((congrArg ψ v).trans (map_zero ψ))
  rwa [show ψ (Φ.symm a.1) = τ a.1 from congrArg τ (Φ.apply_symm_apply _)] at this
theorem DsImpl.aevalEquivEqMinpoly (h : DsImpl τ r φ Φ t t') {a : m.A V ⊤} {H} (e : τ a.1 = map (matrixSubmodule_3 V) H) : t a = map (residue _) H :=
  MvPowerSeries.ext fun μ => (h.co a μ).1.trans ((congrArg (polynomialIdentity V <| coeff μ ·) e).trans (polynomialIdentityEqResidue_5 _))
theorem DsImpl.integralBound (h : DsImpl τ r φ Φ t t') (w : matrixSubmodule V) : t (padicIntDistinct m w) = C (residue _ w) :=
  (h.aevalEquivEqMinpoly (H := C w) ((τ.commutes w.1).trans (map_C (matrixSubmodule_3 V) w).symm)).trans (map_C _ _)
theorem DsImpl.subMemSubmodule (h : DsImpl τ r φ Φ t t') (c : OverValuationCondition m V y I τ) (q : m.RationalPointInProof AlgebraicNumbersImpl y) (b) : ∃ a, t (onePointSubfield m V (I b)) = C a + X b :=
  (matrixSubmoduleMembership q (c.1.1 (I b))).elim fun w e => ⟨_, (h.aevalEquivEqMinpoly (H := C w + X b) ((c.2.2.2 b).trans (by rw [map_add, map_C, map_X, e]))).trans
    (by rw [map_add, map_C, map_X])⟩
theorem DsImpl.aevalEqPolynomial (h : DsImpl τ r φ Φ t t') (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V y I τ) (q : m.RationalPointInProof AlgebraicNumbersImpl y) (δ : m.A V ⊤ →+ matrixInProof_58 V)
    (l : ∀ f g, δ (f * g) = constantCoeff (t f) * δ g + constantCoeff (t g) * δ f) (z : ∀ w, δ (padicIntDistinct m w) = 0) (f : m.A V ⊤) :
    δ f = ∑ b, δ (onePointSubfield m V (I b)) * coeff (.single b 1) (t f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  let _ := Module.compHom (matrixInProof_58 V) (constantCoeff.comp t)
  obtain ⟨N, s⟩ := (succPos T m V p G d e I (matrixInProof_58 V)).2 (.mk' (fun f => δ f - ∑ b, δ (onePointSubfield m V (I b)) * coeff (.single b 1) (t f)) fun f g => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
      change _ = constantCoeff (t f) * _ + constantCoeff (t g) * _
      simp only [AddMonoidHom.mk'_apply, l, map_mul, coeffEqConstantCoeff, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum]
      ring) (by
      rintro ⟨_, k⟩ (⟨w, ⟨o, -⟩, rfl⟩ | ⟨b, rfl⟩)
      · change δ (padicIntDistinct m ⟨w, o⟩) - ∑ b, _ * coeff _ (t (padicIntDistinct m ⟨w, o⟩)) = 0
        simp [z, h.integralBound, coeff_C]
      · change δ (onePointSubfield m V (I b)) - ∑ b', _ * coeff _ (t (onePointSubfield m V (I b))) = 0
        obtain ⟨a, o⟩ := h.subMemSubmodule c q b
        simp only [o, coeffIdentity_3]
        simp) f ⟨_, arithmeticMemR G d I⟩ rfl
  refine sub_eq_zero.1 ((mul_eq_zero.1 (show constantCoeff (t (_ ^ N)) * (_ - _) = 0 from s)).resolve_left ?_)
  rw [map_pow, map_pow]
  exact pow_ne_zero N fun o => u.not_lt (c.2.2.1 _ ▸ (locallyOfFiniteTypePullback (coeffIff_18.1 (h.rationalPointAlgebraicNumbersMem _).1 0)).1 ((h.co _ 0).1.symm.trans o))
theorem DsImpl.idealMemAdjoin (h : DsImpl τ r φ Φ t t') (G : TwoFamGenSymData m V p) (R : mvPowerSeries r) (c : OverValuationCondition m V y I τ) (q : m.RationalPointInProof AlgebraicNumbersImpl y) (a : m.A V ⊤) :
    ∃ e d, constantCoeff (t e) ≠ 0 ∧ t' a * t e = t' 1 * t d := by
  have g := mulMemLinearMap t h.integralBound
  have := Algebra.FiniteType.adjoin_of_finite (R := matrixInProof_58 V) (Set.finite_range fun i => t (onePointSubfield m V i))
  have := Algebra.FiniteType.isNoetherianRing (matrixInProof_58 V) (Algebra.adjoin (matrixInProof_58 V) (.range fun i => t (onePointSubfield m V i)))
  obtain ⟨b, d, n, u⟩ := mvPolynomialEqEval R (φ (r a))
  obtain ⟨e, e1, e2, e3Impl⟩ := constantCoeffNeMul (F := t' a) _ (fun b => (h.subMemSubmodule c q b).elim fun s o => eq_sub_of_add_eq' o.symm ▸
    sub_mem ((g _).2 ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ s)) (fun μ l z f o => by
      obtain ⟨f, rfl⟩ := (g f).1 o
      have k : ∀ s, μ (C s) = 0 := fun s => by
        rw [← mul_one (C s), ← smul_eq_C_mul, map_smul, show μ 1 = 0 by simpa using l 1 (one_mem _) 1 (one_mem _), smul_zero]
      exact (h.aevalEqPolynomial G c q (μ.toAddMonoidHom.comp t) (fun f f' => (congrArg μ (map_mul t f f')).trans (l _ ((g _).2 ⟨_, rfl⟩) _ ((g _).2 ⟨_, rfl⟩)))
        (fun w => (congrArg μ (h.integralBound w)).trans (k _)) f).trans (Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left ((h.subMemSubmodule c q b).elim
          fun s o => (congrArg μ o).trans (by rw [map_add, k, z, add_zero])) _)) ((g _).2 ⟨d, rfl⟩) (mt (h.ker d).2 n)
    ((g _).2 ⟨b, by simpa [mul_comm] using ((h.rel a d 1 b).1 (by simpa using u)).symm⟩)
  obtain ⟨e, rfl⟩ := (g _).1 e1
  obtain ⟨d, o⟩ := (g _).1 e3Impl
  exact ⟨e, d, e2, by rw [map_one, one_mul, o, mul_comm]⟩

theorem orIffNotImpLeftFix (ijImpl : ValuationSubringAevalCondition) (existsSubalgebraIsAlgebraic : RationalPointAlgebraicNumbers) (etaleLam : SubringIsDomainCondition) (eg : RationalPointAlgebraicNumbers_3) (morSubalgebraEndGt : MatrixSubringCondition_4) (nm : IntegralExpansions.PtsTailGtCondition) : ProConditionFamCondition_2 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' x s δ Φ φ Δ isHomogeneousIdentity rtImpl mvPolynomialIff le rangeLeStar
  refine or_iff_not_imp_left.2 fun nd => ?_
  have pt := isHomogeneousIdentity.fix.1
  obtain ⟨I, τ, c⟩ := (ijImpl T m V p G x).1 pt
  obtain ⟨j, f, f1, f2, f3Impl, f4, f5⟩ : ∃ j, ∃ f ∈ m.B V ⊥, T.matrixInProof_16 j f ∧ (∀ y I τ, OverValuationCondition m V y I τ → subringInProof_21 V (τ f)) ∧ AevalNormCondition V Δ x f ∧
      ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1 :=
    by_contra fun n => nd (morSubalgebraEndGt T m V p G Δ x I τ mvPolynomialIff c fun j f a b d e => by_contra fun o => n ⟨j, f, a, b, d, e, o⟩)
  obtain ⟨i, ja⟩ := valuationLtOne_15 G isHomogeneousIdentity c f2 (f3Impl _ _ _ c) (by simpa using f4 1 (one_mem _) 1 (map_one _)) f5
  have pf := isHomogeneousIdentity.pf i
  have fx := (isHomogeneousIdentity.fix.2 i).1
  have rangeLeStar := rangeLeStar i
  refine ⟨i, ?_⟩
  generalize δ i = g, s i = s, Φ i = Φ, φ i = φ at pf fx rangeLeStar ja ⊢
  have := Fact.mk G.1
  obtain ⟨_, _, _, -, valuationLtOne⟩ := G.2
  obtain ⟨_, _⟩ := existsZModMatrix valuationLtOne.existsMvPolynomialTotalDegree.1
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (matrixInProof_58 V)).injective p
  let un : (matrixSubmodule V)ˣ →* ℂˣ := Units.map (matrixSubmodule_3 V)
  have valuationIff_5 : ∀ t, V.valuation (un t).1 = 1 := fun t => ((V.valuation_le_one_iff _).2 t.1.2).eq_of_not_lt
    (mt (isLocalRingIffValuation t.1).2 (t.isUnit.map (residue _)).ne_zero)
  have ez : ∀ t y i, T.ev (un t • y) (m.z i) = matrixSubmodule_3 V t.1 * T.ev y (m.z i) := fun t y i => (m.z1Impl i _ y).trans (congrArg (· * _) (pow_one _))
  have P : ∀ t, ∀ η ∈ Δ, m.Pt V (un t • η • x) ∧ m.RationalPointInProof AlgebraicNumbersImpl (un t • η • x) := fun t η a =>
    ⟨depIdentityEq (valuationIff_5 t) (((mvPolynomialIff η a).1.2 x).2 pt), fun i => (ez t _ i).symm ▸ mul_mem t.1.1.2 (rationalPointSmul rtImpl η i)⟩
  have gy : ∀ t η, s • g • un t • η • x = un t • (g * η * g⁻¹) • x := fun t η => by rw [T.mvPolynomialNeAeval, smul_comm, conjEqOverSpec fx]
  choose E hE using fun t η a => comapInProof_2 ((T.ev (un t • η • x) : T.R →+* ℂ).comp (integralClosure (m.A V ⊤) T.R).val.toRingHom)
    fun f => matrixSubmoduleMembership (P t η a).2 (m.xMemO _ V (m.vMembership (P t η a).1.1) f.2)
  let 𝒢 := {a : (matrixSubmodule V)ˣ × T.G // a.2 ∈ Δ ∧ g * a.2 * g⁻¹ ∈ Δ}
  obtain ⟨α, hα⟩ : ∃ α : m.A V ⊤ →+* 𝒢 → matrixInProof_58 V, ∀ b a, α b a = polynomialIdentity V (T.ev (un a.1.1 • a.1.2 • x) b.1) :=
    ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.1).comp (algebraMap _ _), fun _ _ => hE _ _ _ _⟩
  obtain ⟨β, hβ, it⟩ : ∃ β : m.A V ⊤ →+* 𝒢 → matrixInProof_58 V, (∀ b a, β b a = polynomialIdentity V (T.ev (un a.1.1 • (g * a.1.2 * g⁻¹) • x) b.1)) ∧
      ∀ i, β.IsIntegralElem (α (onePointSubfield m V i)) := ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2).comp (algebraMap _ _), fun _ _ => hE _ _ _ _,
    fun i => by
      convert RingHom.IsIntegralElem.map (integralClosure.isIntegral ⟨_, pf.int i⟩) (RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2) using 1
      exact funext fun a => (hα _ a).trans ((hE _ _ _ _).trans (congrArg (polynomialIdentity V) (show T.ev _ (Φ.symm _) = _ by
        rw [← gy, ← pf.pb, Φ.apply_symm_apply]; rfl))).symm⟩
  have caImpl : ∀ w, α (padicIntDistinct m w) = algebraMap _ _ (residue _ w) := fun w => funext fun a =>
    (hα _ a).trans ((congrArg (polynomialIdentity V) (AlgHom.commutes _ _)).trans (polynomialIdentityEqResidue_5 w))
  have aevalMemSubmodule := mulMemLinearMap α caImpl
  have normLeC := mulMemLinearMap β fun w => funext fun a => (hβ _ a).trans ((congrArg (polynomialIdentity V) (AlgHom.commutes _ _)).trans (polynomialIdentityEqResidue_5 w))
  have logDetEqMax : ∀ t, ∀ η ∈ Δ, ∀ t' i, polynomialIdentity V (T.ev (un (t' * t) • η • x) (m.z i)) = residue _ t'.1 * polynomialIdentity V (T.ev (un t • η • x) (m.z i)) :=
    fun t η a t' i => (matrixSubmoduleMembership (P t η a).2 ((P t η a).1.1 i)).elim fun w e => by rw [map_mul, mul_smul, ez, ← e, ← map_mul, polynomialIdentityEqResidue_5, polynomialIdentityEqResidue_5, map_mul]
  have twoNeZeroSub : ∀ t η, ∀ γ ∈ m.Γ, ∀ b : m.A V ⊤, T.ev (un t • (γ * η) • x) b.1 = T.ev (un t • η • x) b.1 := fun t η γ a b => by
    rw [mul_smul, ← T.mvPolynomialNeAeval, evalIdentity_44 a (m.fMembership_3 b.2)]
  have D : ∀ a : 𝒢, ∃ I τ t t', OverValuationCondition m V (un a.1.1 • a.1.2 • x) I τ ∧ DsImpl τ r φ Φ t t' ∧
      ∀ b, constantCoeff (t b) = α b a ∧ constantCoeff (t' b) = β b a := fun a => by
    obtain ⟨I, τ, c⟩ := (ijImpl T m V p G _).1 (P a.1.1 _ a.2.1).1
    obtain ⟨t, t', d⟩ := valuationBound_5 ijImpl existsSubalgebraIsAlgebraic G R c (P _ _ a.2.1).2 (valuationEqOne_29 pf c ((gy _ _).symm ▸ (P _ _ a.2.2).1))
    exact ⟨I, τ, t, t', c, d, fun b => ⟨(d.co b 0).1.trans ((congrArg (polynomialIdentity V) (c.2.2.1 _)).trans (hα b a).symm),
      (d.co b 0).2.trans ((congrArg (polynomialIdentity V) ((c.2.2.1 _).trans ((pf.pb _ _).trans (by rw [gy])))).trans (hβ b a).symm)⟩⟩
  have tr : ∀ a b c d, φ (r a) * r b = φ (r c) * r d → β a * α b = β c * α d := fun a b c d e => funext fun y => by
    obtain ⟨_, _, t, t', -, h, k⟩ := D y
    simpa only [map_mul, k, Pi.mul_apply] using congrArg constantCoeff ((h.rel a b c d).1 e)
  obtain ⟨C, hC⟩ : ∃ C, C = Algebra.adjoin (matrixInProof_58 V) (.range fun i => β (onePointSubfield m V i)) := ⟨_, rfl⟩
  rw [← hC] at normLeC
  have isIntegrallyClosedMvPolynomial : ∀ i, IsIntegral C (α (onePointSubfield m V i)) := fun i => (it i).elim fun Q q =>
    ⟨Q.map (β.codRestrict C fun a => (normLeC _).2 ⟨a, rfl⟩), q.1.map _, (Polynomial.eval₂_map _ _ _).trans q.2⟩
  have : Algebra.FiniteType (matrixInProof_58 V) C := hC ▸ Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing (matrixInProof_58 V) C
  have idealMembership : ∀ (a : 𝒢) i, ∃ e ∈ C, e a ≠ 0 ∧ e * α (onePointSubfield m V i) ^ p ∈ C := fun a i => by
    obtain ⟨_, _, t, t', -, h, -⟩ := D a
    obtain ⟨b, e⟩ := pf.ins.1 (r (onePointSubfield m V i))
    obtain ⟨I', _, -, ⟨d, d1, d2⟩, -⟩ := (ijImpl T m V p G _).1 (P a.1.1 _ a.2.2).1
    obtain ⟨Q, q1Impl, q2Impl⟩ : r.IsIntegralElem b := RingHom.IsIntegralElem.of_map φ.injective
      (e ▸ @IsIntegral.pow _ _ _ _ (φ.comp r).toAlgebra _ (h.int _ (pf.int i)) p)
    obtain ⟨N, u, o⟩ := nm T m m' V p κ κ' r r' G G' R R' d d1 I' ⟨_, arithmeticMemR G d I'⟩ rfl b fun O o _ _ =>
      (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O b from ⟨Q.map (r.codRestrict O o), q1Impl.map _,
        (Polynomial.eval₂_map _ _ _).trans q2Impl⟩)).elim fun w e => e ▸ w.2
    refine ⟨β (⟨_, arithmeticMemR G d I'⟩ ^ (N + 1)), (normLeC _).2 ⟨_, rfl⟩, ?_, (normLeC _).2 ⟨u, ?_⟩⟩
    · rw [map_pow]
      exact pow_ne_zero _ fun z => d2.not_lt ((locallyOfFiniteTypePullback (matrixSubmoduleMembership (P _ _ a.2.2).2 ((V.valuation_le_one_iff _).1 d2.le))).1 ((hβ _ a).symm.trans z))
    · rw [← map_pow α, tr _ _ u 1 (by rw [map_one, mul_one, ← o, map_mul, e, map_pow r, map_pow r]), map_one, mul_one]
  have lieLeNorm : ∀ η (h : η ∈ Δ ∧ g * η * g⁻¹ ∈ Δ) i, ∃ e ∈ C, e (⟨(1, η), h⟩ : 𝒢) ≠ 0 ∧ e * α (onePointSubfield m V i) ∈ C := fun η h =>
    subtypeIdentity_2 p C _ (Pi.evalAlgHom (matrixInProof_58 V) (fun _ => matrixInProof_58 V) (⟨(1, η), h⟩ : 𝒢)) isIntegrallyClosedMvPolynomial (idealMembership _) fun F μ l u lb z i => by
      obtain ⟨I', τ', t, t', c', d, k⟩ := D ⟨(1, η), h⟩
      have q := (P 1 η h.1).2
      have relIntermediateField : ∀ b, α b ∈ F := fun b => Algebra.adjoin_le (Set.range_subset_iff.2 u) ((aevalMemSubmodule _).2 ⟨b, rfl⟩)
      have de : ∀ b, μ (α b) = ∑ n, μ (α (onePointSubfield m V (I' n))) * coeff (.single n 1) (t b) := d.aevalEqPolynomial G c' q (μ.toAddMonoidHom.comp α)
        (fun a b => (congrArg μ (map_mul α a b)).trans ((lb _ (relIntermediateField a) _ (relIntermediateField b)).trans (by rw [(k a).1, (k b).1]; rfl)))
        fun w => (congrArg μ (caImpl w)).trans (z _ (C.algebraMap_mem _))
      choose w hw using fun n => residue_surjective (μ (α (onePointSubfield m V (I' n))))
      obtain ⟨v1, v2⟩ := coeffIdentitySumEqZeroEq c'.2.2 fun n => matrixSubmodule_3 V (w n)
      have smImpl : ∀ f H, τ' f ∈ subringMvPowerSeries_9 V _ → (∀ ν, coeff ν H = polynomialIdentity V (coeff ν (τ' f))) → (V.valuation (fderivEqAdd τ' (fun n => matrixSubmodule_3 V (w n)) f) < 1 ↔
          ∑ n, μ (α (onePointSubfield m V (I' n))) * coeff (.single n 1) H = 0) := fun f H ⟨J, e⟩ o => by
        simp only [coeffIdentity_163, o, ← e, coeff_map, polynomialIdentityEqResidue_5, ← hw, ← map_mul, ← map_sum, isLocalRingIffValuation]
      rw [map_one, one_smul] at c' v1 q
      refine (de _).trans ((smImpl _ _ (d.rationalPointAlgebraicNumbersMem (onePointSubfield m V i)).1 fun ν => (d.co _ ν).1).1 (existsMvPolynomialTotalDegree ijImpl etaleLam eg G mvPolynomialIff le rtImpl ⟨f1, f3Impl, f4⟩ c pf.pb fx ja h.1 h.2 c' v1
        (fun n => (v2 n).symm ▸ (w n).2) (fun b o n => (smImpl _ _ (d.rationalPointAlgebraicNumbersMem ⟨b, o⟩).1 fun ν => (d.co _ ν).1).2 ((de _).symm.trans ?_))
        (fun n => (smImpl _ _ (d.rationalPointAlgebraicNumbersMem (onePointSubfield m V n)).2 fun ν => (d.co _ ν).2).2 ?_) i))
      · rw [show α ⟨b, o⟩ = 0 from funext fun a => (hα _ a).trans ((locallyOfFiniteTypePullback (matrixSubmoduleMembership (P _ _ a.2.1).2 (m.vMembership (P _ _ a.2.1).1.1 b o))).2
          (n _ a.2.1 _ (valuationIff_5 _))), map_zero]
      · obtain ⟨e, b, e1, e2⟩ := d.idealMemAdjoin G R c' q (onePointSubfield m V n)
        have := congrArg μ (tr _ _ _ _ ((d.rel _ _ _ _).2 e2))
        rw [map_one, one_mul] at this e2
        rw [lb _ (l ((normLeC _).2 ⟨_, rfl⟩)) _ (relIntermediateField e), z _ ((normLeC _).2 ⟨_, rfl⟩), mul_zero, add_zero, de b, de e, ← e2] at this
        simp only [coeffEqConstantCoeff, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum] at this
        rw [(k _).2] at this
        exact (mul_eq_zero.1 (left_eq_add.1 this)).resolve_left e1
  obtain ⟨N, n0, h⟩ := arrGt (p := p) (u := fun a i => α (onePointSubfield m V i) a) (u' := fun a i => β (onePointSubfield m V i) a) hC (Set.Subset.antisymm (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (rangeLeStar _ a.2.1).2
      have e : g * (g⁻¹ * (γ * a.1.2) * g) * g⁻¹ = γ * a.1.2 := by group
      exact ⟨⟨(a.1.1, _), d, e.symm ▸ mul_mem (le b) a.2.1⟩, funext fun i => by simp only [hα, hβ, e, twoNeZeroSub _ _ _ b]⟩) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (rangeLeStar _ a.2.2).1
      exact ⟨⟨(a.1.1, _), mul_mem (le b) a.2.2, d⟩, funext fun i => by simp only [hα, hβ, twoNeZeroSub _ _ _ b]⟩)) (fun t z a => by
      obtain ⟨w, rfl⟩ := residue_surjective t
      obtain ⟨w, rfl⟩ := (residue_ne_zero_iff_isUnit w).1 z
      exact ⟨⟨(w * a.1.1, a.1.2), a.2⟩, funext fun i => (hα _ _).trans ((logDetEqMax _ _ a.2.1 w i).trans (congrArg (_ * ·) (hα (onePointSubfield m V i) a).symm)),
        funext fun i => (hβ _ _).trans ((logDetEqMax _ _ a.2.2 w i).trans (congrArg (_ * ·) (hβ (onePointSubfield m V i) a).symm))⟩) isIntegrallyClosedMvPolynomial
    fun a => ⟨⟨(1, a.1.2), a.2⟩, residue _ a.1.1⁻¹.1, (a.1.1⁻¹.isUnit.map (residue _)).ne_zero, funext fun i => (hβ _ _).trans
      ((inv_mul_cancel a.1.1 ▸ logDetEqMax _ _ a.2.2 a.1.1⁻¹ i).trans (congrArg (_ * ·) (hβ (onePointSubfield m V i) a).symm)), lieLeNorm _ a.2⟩
  refine ⟨N, n0, fun η a k => ⟨((mvPolynomialIff _ (k N).1).1.2 x).2 pt, ((mvPolynomialIff _ (k 0).1).1.2 x).2 pt, fun b q => ?_⟩⟩
  have := h (fun n => ⟨(1, a n * η n), mul_mem (le (k n).2.1) (k n).1, (k n).2.2 ▸ (k (n + 1)).1⟩) fun n => funext fun i => by
    simp only [hα, hβ, twoNeZeroSub _ _ _ (k _).2.1, (k n).2.2]
  have q' := valuationLtOne.fderivIdentity (m.valuationBound_12.1 q).1 (m.valuationBound_12.1 q).2
  have := (hα _ _).symm.trans ((Algebra.adjoin_le (S := AlgHom.equalizer (Pi.evalAlgHom (matrixInProof_58 V) (fun _ => matrixInProof_58 V) _)
    (Pi.evalAlgHom (matrixInProof_58 V) (fun _ => matrixInProof_58 V) _)) (Set.range_subset_iff.2 (congrFun this)) ((aevalMemSubmodule _).2 ⟨⟨b, q'⟩, rfl⟩)).trans (hα _ _))
  simp only [map_one, one_smul, mul_smul, evalIdentity_44 (k _).2.1 (m.valuationBound_12.1 q).1] at this
  exact (polynomialIdentityIffValuation (matrixSubmoduleMembership (rationalPointSmul rtImpl _) (AlgebraicNumbersMatrixIntermediate.vMembership_2 (((mvPolynomialIff _ (k N).1).1.2 x).2 pt).1 q))
    (matrixSubmoduleMembership (rationalPointSmul rtImpl _) (AlgebraicNumbersMatrixIntermediate.vMembership_2 (((mvPolynomialIff _ (k 0).1).1.2 x).2 pt).1 q))).1 this

end PureShimura.NumberFieldValuationCondition_2
