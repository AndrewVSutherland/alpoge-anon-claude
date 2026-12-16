import P.IntegralShimuraModels.HeckeFrobenius.GMemH
import P.IntegralShimuraModels.HeckeFrobenius.StrictMonoHom

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.P
open MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.distLeAdd.T
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}

theorem matrixMemSubgroup (inj : ValuationSubringAevalCondition) : SubmoduleValuationCondition := by
  intro T m V p G x I τ c
  haveI := NoZeroDivisors.to_isDomain (matrixInProof_9 T (IsLocalRing.ResidueField V))
  let r := (polynomialIdentity V _).comp (τ.toRingHom.restrict ((subringMvPowerSeries_8 V _).comap τ.toRingHom) (subringMvPowerSeries_8 V _) fun _ h => h)
  haveI := RingHom.ker_isPrime r
  obtain ⟨w, h⟩ := surjectiveIffValuation (f := T.ι.comp (Subring.subtype _)) (injectiveInProof_4.comp Subtype.val_injective) (RingHom.ker r)
  have k : ∀ f, subringInProof_21 V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ subringInProof_5 V (τ f)) := fun f a =>
    (h ⟨f, subringIff_11.2 a⟩).imp_right fun e => e.trans (locallyOfFiniteTypePullback _)
  exact ⟨w, fun a => have := (inj T m V p G x).2 I τ c a; (k _ this.1).imp_right fun e => e.trans this.2, k⟩
section
variable {R B L : Type} [CommRing R] [CommRing B] [CommRing L] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
include h
theorem supportedMembership_2 (W : Subring L) (φ : B →+* L) (k : ∀ b, φ b ∈ W) (δ : B →+ L) (l : ∀ x y, δ (x * y) - (φ x * δ y + φ y * δ x) ∈ W)
    (z : ∀ x, δ (f x) ∈ W) (b : B) : ∃ N : ℕ, φ (f s ^ N) * δ b ∈ W := by
  let := Module.compHom (L ⧸ (1 : Submodule W L)) (φ.codRestrict W k)
  have e : ∀ y : L, y ∈ (1 : Submodule W L) ↔ y ∈ W := fun y => Submodule.mem_one.trans ⟨fun ⟨t, q⟩ => q ▸ t.2, fun q => ⟨⟨y, q⟩, rfl⟩⟩
  exact (existsMvPolynomialTotalDegree f _ (algebraMapLocalization_2 h).formallyUnramified ((1 : Submodule W L).mkQ.toAddMonoidHom.comp δ)
    (fun x y => (Submodule.Quotient.eq _).2 ((e _).2 (l x y))) (fun x => (Submodule.Quotient.mk_eq_zero _).2 ((e _).2 (z x))) b).imp
    fun N q => (e _).1 ((Submodule.Quotient.mk_eq_zero _).1 q)
theorem aEqB_122 [IsDomain L] {𝔪 : Ideal L} (n : 𝔪 ≠ ⊤) {a b : B →+* L} (e : ∀ y, a (f y) = b (f y)) (u1 : IsUnit (a (f s)))
    (d : ∀ y, a y - b y ∈ 𝔪) : a = b := by
  have primrecGtUnpair : IsUnit (b (f s)) := e s ▸ u1
  have := letIToAlgebraEq (algebraMapLocalization_2 h) _ n (IsLocalization.Away.lift (f s) u1) (IsLocalization.Away.lift (f s) primrecGtUnpair) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext e) fun y => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers (f s)) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun y => Ideal.Quotient.eq.2 (d y))) y)
  rw [← IsLocalization.Away.lift_comp (S := Localization.Away (f s)) (f s) u1, this, IsLocalization.Away.lift_comp]
end
theorem coeffMemV_4 {R B σ : Type} [CommRing R] [CommRing B] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
    (τ : B →+* MvPowerSeries σ ℂ) (k : ∀ b, constantCoeff (τ b) ∈ V) (u : V.valuation (constantCoeff (τ (f s))) = 1)
    (z : ∀ a, subringInProof_21 V (τ (f a))) (b : B) (μ : σ →₀ ℕ) : coeff μ (τ b) ∈ V := by
  induction μ using WellFoundedLT.induction generalizing b with
  | ind μ ih =>
    obtain rfl | valueNeZero_2 := eq_or_ne μ 0
    · exact k b
    obtain ⟨N, q⟩ := supportedMembership_2 h V.toSubring (constantCoeff.comp τ) k (.mk' (fun f => coeff μ (τ f)) fun f g => by rw [map_add, map_add])
      (fun f g => by
        have := coeffMemW V.toSubring.toAddSubgroup (τ f) (τ g) valueNeZero_2 fun a s b t => V.toSubring.mul_mem (ih a s f) (ih b t g)
        rwa [← map_mul, sub_sub] at this) (fun a => z a μ) b
    rw [map_pow] at q
    replace q : constantCoeff (τ (f s)) ^ N * coeff μ (τ b) ∈ V := q
    rwa [← V.valuation_le_one_iff, map_mul, map_pow, u, one_pow, one_mul, V.valuation_le_one_iff] at q
theorem subringIdentity_4 {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : (Subring.inclusion l a).1 = a.1 := rfl
theorem subringInProof_446 (inj : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) (e : m.Et V A) (c : OverValuationCondition m V x I τ) {f : T.R} (r : f ∈ m.B V A) : subringInProof_21 V (τ f) := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.1.2
  obtain ⟨θ, q⟩ : ∃ θ : m.B V A →+* matrixInProof_9 T ℂ, ∀ b, θ b = τ b.1 := ⟨τ.toRingHom.comp (m.B V A).subtype, fun _ => rfl⟩
  have := coeffMemV_4 (e d k ⟨_, m.aevalMemDegree V d⟩ rfl).1 θ (fun b => by rw [q, c.2.2.1]; exact vMembership_2 c.1.1 b.2)
    (by rw [q, c.2.2.1, subringIdentity_4]; exact u) (fun a => by rw [q, subringIdentity_4]; exact ((inj T m V p G x).2 I τ c a).1) ⟨f, r⟩
  rwa [q] at this
theorem injSubringIdentity (inj : ValuationSubringAevalCondition) : SubringIsDomainCondition := by
  refine fun T m V p G A _ _ e => ⟨fun x I τ c f r => subringInProof_446 inj G e c r, ?_⟩
  rintro L _ _ 𝔪 a b n h ⟨c, k, u⟩ d
  obtain ⟨l, e⟩ := e
  exact aEqB_122 (e c k ⟨_, m.aevalMemDegree V c⟩ rfl).1 n (fun y => h _ (by rw [subringIdentity_4]; exact y.2)) (u _ (subringIdentity_4 l _)) d
def inrGtEqMatrix (A : Subgroup T.G) : Subring (T.G → T.R) where
  carrier := {φ | ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (a b : ι → T.R), (∀ i, a i ∈ T.aevalEqU A ∧ b i ∈ T.aevalEqU A ∧ T.matrixInProof_16 (d i) (a i)) ∧
    ∀ γ, ∑ i, a i * T.ρ γ (b i) = φ γ}
  mul_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι × ι', inferInstance, fun i => d i.1 + d' i.2,
    fun i => a i.1 * a' i.2, fun i => b i.1 * b' i.2, fun i => ⟨(subgroupRingAut A).mul_mem (h _).1 (h' _).1, (subgroupRingAut A).mul_mem (h _).2.1 (h' _).2.1,
      totalDegreeLeC (h _).2.2 (h' _).2.2⟩, fun γ => by
      rw [Pi.mul_apply, ← e, ← e', Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp only [map_mul, mul_mul_mul_comm]⟩
  one_mem' := ⟨Unit, inferInstance, 0, 1, 1, fun _ => ⟨(subgroupRingAut A).one_mem, (subgroupRingAut A).one_mem, fun _ _ => by simp⟩, by simp⟩
  add_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι ⊕ ι', inferInstance, Sum.elim d d', Sum.elim a a',
    Sum.elim b b', Sum.forall.2 ⟨h, h'⟩, fun γ => by simp [e, e']⟩
  zero_mem' := ⟨Empty, inferInstance, 0, 0, 0, (·.elim), by simp⟩
  neg_mem' := fun ⟨ι, _, d, a, b, h, e⟩ => ⟨ι, inferInstance, d, a, -b, fun i => ⟨(h i).1, (subgroupRingAut A).neg_mem (h i).2.1, (h i).2.2⟩,
    fun γ => by simp [← e]⟩
theorem finiteDimensionalLeToSubfield : SubgroupSubringCondition := by
  intro T m A l c k
  replace l := mvPolynomialInProof_3 l
  have c1 : ∀ a ∈ T.aevalEqU A, (fun _ => a) ∈ inrGtEqMatrix A := fun a h => ⟨Fin ((T.gam a).natDegree + 1), inferInstance, (·.1), ((T.gam a).coeff ·.1),
    1, fun i => ⟨gamMembership_2 h _, (subgroupRingAut A).one_mem, matrixGam _ _⟩, fun γ => by
      simp only [Pi.one_apply, map_one, mul_one]; rw [Fin.sum_univ_eq_sum_range, ← fEqRange]⟩
  have c2 : ∀ b ∈ T.aevalEqU A, (T.ρ · b) ∈ inrGtEqMatrix A := fun b h =>
    ⟨Unit, inferInstance, 0, 1, fun _ => b, fun _ => ⟨(subgroupRingAut A).one_mem, h, fun _ _ => by simp⟩, by simp⟩
  have key : ∀ g : m.Γ, ∃ t ∈ inrGtEqMatrix A, ∃ N : ℕ, t 1 = m.optionEquivLeftEqZero c ^ N ∧ (g.1 ∉ A → t g = 0) := fun g => by
    by_cases n : g.1 ∈ A
    · exact ⟨1, one_mem _, 0, by simp, fun h => absurd n h⟩
    let J : Ideal (m.B ⊤ A) := ⟨⟨⟨{b | ∃ t ∈ inrGtEqMatrix A, t 1 = b.1 ∧ t g = 0}, fun ⟨t, a, b, c⟩ ⟨t', a', b', c'⟩ =>
      ⟨t + t', add_mem a a', by simp [b, b'], by simp [c, c']⟩⟩, 0, zero_mem _, rfl, rfl⟩, fun y _ ⟨t, a, b, c⟩ =>
      ⟨_, mul_mem (c1 _ (m.valuationBound_12.1 y.2).1) a, by simp [b], by simp [c]⟩⟩
    obtain ⟨N, t, a, b, d⟩ : ⟨_, m.topBound l.le (m.aevalMemDegree ⊤ c)⟩ ∈ J.radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun {q} ⟨i, _⟩ => ?_
      obtain ⟨w, u⟩ := valuationMembership_4 q
      obtain ⟨Q, _, j⟩ := valuationLtOne_4 T.ι w fun f => m.xMemO T.ι w (fun a b => (u ⟨a, m.topBound l.le b⟩).1) (m.isIntegralInProof_2 f)
      refine (u _).2.1 ((j _).1 (l.vEqAlgebraicIndependent g.2 n k Q fun b r => (j _).2 ((u ((⟨_, l.adjoinLeSubmodule ⊤ g.2 (fMemTop_3 r)⟩ : m.B ⊤ A) - ⟨b, fMemTop_3 r⟩)).2.2 (i
        ⟨_, sub_mem (c1 _ (m.valuationBound_12.1 (l.adjoinLeSubmodule ⊤ g.2 (fMemTop_3 r))).1) (c2 b r), by simp, by simp⟩))))
    exact ⟨t, a, N, b, fun _ => d⟩
  choose t t0 N t1 t2 using key
  haveI := m.haveISubgroupOf l.op
  haveI := Fintype.ofFinite (m.SubringAlgebraMapCondition A)
  have inv : ∀ s ∈ inrGtEqMatrix A, ∀ γ, ∀ a ∈ A, s (γ * a) = s γ := fun s ⟨_, _, _, _, _, h, e⟩ γ a r => by
    rw [← e, ← e]; exact Finset.sum_congr rfl fun i _ => by rw [mulIdentity_26, (h i).2.1 a r]
  obtain ⟨ι, _, d, a, b, h, e⟩ := prod_mem (t := Finset.univ) fun (q : m.SubringAlgebraMapCondition A) _ => t0 q.out
  let E := (Fintype.equivFin ι).symm
  refine ⟨∑ q : m.SubringAlgebraMapCondition A, N q.out, _, d ∘ E, a ∘ E, b ∘ E, fun i => h _, fun γ r => (E.sum_comp fun i => a i * T.ρ γ (b i)).trans ?_⟩
  rw [e, Finset.prod_apply]
  split_ifs with s
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun q _ => by rw [← t1, ← inv _ (t0 _) 1 γ s, one_mul]
  · obtain ⟨y, q⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
    refine Finset.prod_eq_zero (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : m.SubringAlgebraMapCondition A)) ?_
    rw [q, ← inv _ (t0 _) γ y.1.1 y.2]
    exact t2 _ fun z => s ((A.mul_mem_cancel_right y.2).1 z)

end PureShimura.HeckeFrobenius.P
