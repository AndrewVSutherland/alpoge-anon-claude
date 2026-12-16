import P.IntegralShimuraModels.IntegralExpansions.ComapSubmodule
import P.IntegralShimuraModels.HeckeFrobenius.NMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate
open PureShimura.distLeAdd.T
variable {T : subgroupInProof} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ} {x x' : T.X}

theorem fMemTop_3 (a : f ∈ T.aevalEqU A) : f ∈ m.B ⊤ A := m.valuationBound_12.2 ⟨a, m.isIntegralInProof_2 f⟩
theorem Pt.smul (h : m.Pt V x) (a : g ∈ m.Γ) : m.Pt V (g • x) := by
  have : ∀ f ∈ T.aevalEqU m.Γ, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.algebraicNumbersIdentity g f x, k g a]
  simpa only [Pt, this _ (m.fMembership_2 _), this _ (m.fMembership_3 (m.aevalMemDegree V (K := ⊤) _))] using h
theorem vMembership_2 (h : ∀ i, T.ev x (m.z i) ∈ V) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.xMemO (T.ev x : T.R →+* ℂ) V (m.vMembership h) (m.valuationBound_12.1 a).2
theorem aevalIdentityEqMvPolynomial (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.aevalIdentity_2 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨y, -, e⟩ := valuationLtOne_4 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun b => m.vMembership h _ b.2
  exact (e a).1 ((show m.aevalIdentity_2 V ⊤ ≤ y from Ideal.span_le.2 fun b ⟨c, l, q⟩ =>
    (e b).2 ((congrArg _ ((congrArg (T.ev x) q).trans ((T.ev x).commutes c))).trans_lt l)) k)
theorem isAlgebraicInProof_3 (h : m.RationalPointInProof AlgebraicNumbersImpl x) (f : T.R) : IsAlgebraic ℚ (T.ev x f) :=
  ((m.isIntegralInProof_2 f).map_of_comp_eq (T := AlgebraicNumbersImpl) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbersImpl fun a => m.powBoundInProof_5
    (S := AlgebraicNumbersImpl.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => show T.ev x _ ∈ AlgebraicNumbersImpl by rw [AlgHom.commutes]; exact c.2) h a.2)
    (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ
theorem subringInProof.vEqAlgebraicIndependent (l : m.subringInProof A) (a : g ∈ m.Γ) (n : g ∉ A) {c : m.κ →₀ ℕ} (k : c ∈ m.χ) (Q : Ideal T.R) [i : Q.IsPrime]
    (e : ∀ b ∈ T.aevalEqU A, T.ρ g b - b ∈ Q) : m.optionEquivLeftEqZero c ∈ Q := by
  have := m.idealMembership l.op ((fun b => T.ρ g b - b) '' T.aevalEqU A) (Set.image_subset_iff.2 fun b r => (subgroupRingAut A).sub_mem
    (m.valuationBound_12.1 (l.adjoinLeSubmodule ⊤ a (fMemTop_3 r))).1 r) (subgroupRingAut A).one_mem (fun x q => absurd (A.inv_mem_iff.1 (m.valuationBoundTransEq l.op l.le (inv_mem a)
      fun b r => (smulInvSmulMulIdentityEq g x b).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (q _ ⟨b, r, rfl⟩))))) n) k
  rw [mul_one] at this
  exact i.radical_le_iff.2 (Ideal.span_le.2 (Set.image_subset_iff.2 e)) this
@[reducible] def vanishingIdealIff (V : ValuationSubring ℂ) (le : A ≤ m.Γ) : Algebra (m.A V ⊤) (m.B V A) := (Subring.inclusion (m.topBound le)).toAlgebra
theorem subringIdentity_4 {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : Subring.inclusion l a = ⟨a.1, l a.2⟩ := rfl
theorem algebraMapEqHahnSeries_4 (le : A ≤ m.Γ) (a : m.A V ⊤) : letI := vanishingIdealIff V le; algebraMap (m.A V ⊤) (m.B V A) a = ⟨a.1, m.topBound le a.2⟩ := subringIdentity_4 _ a
theorem letIInProof_26 (le : A ≤ m.Γ) {q : Ideal (m.B V A)} {a : m.A V ⊤} : letI := vanishingIdealIff V le
    a ∈ q.under (m.A V ⊤) ↔ ⟨a.1, m.topBound le a.2⟩ ∈ q := Ideal.mem_comap
theorem subringInProof.overSpec (l : m.subringInProof A) (i : ∀ f ∈ T.aevalEqU m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) : letI := vanishingIdealIff V l.le
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (_ : Algebra.IsInvariant (m.A V ⊤) (m.B V A) G)
      (_ : SMulCommClass G (m.A V ⊤) (m.B V A)) (_ : FaithfulSMul (m.A V ⊤) (m.B V A)) (q : m.Γ →* G), Function.Surjective q ∧
      (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧ ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.adjoinLeSubmodule V g.2 b.2⟩ := by
  letI := vanishingIdealIff V l.le
  obtain ⟨G, _, _, _, q, injectiveIdentity, k, cd, smImpl⟩ := l.valuationIdentity_6 V
  refine ⟨G, inferInstance, inferInstance, inferInstance, ⟨fun b k => ⟨⟨_, i _ (fun g a => congrArg Subtype.val ((smImpl ⟨g, a⟩ b).symm.trans (k _))) (m.valuationBound_12.1 b.2).2⟩, rfl⟩⟩,
    ⟨injectiveIdentity.forall.2 fun g a b => ?_⟩, (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _), q, injectiveIdentity, k, cd, smImpl⟩
  have e : q g • algebraMap (m.A V ⊤) (m.B V A) a = algebraMap (m.A V ⊤) (m.B V A) a := by
    rw [algebraMapEqHahnSeries_4]; exact (smImpl g _).trans (Subtype.ext (m.fMembership_3 a.2 g g.2))
  rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul', e]
theorem subringInProof.localizationAwayMap (l : m.subringInProof A) (i : ∀ f ∈ T.aevalEqU m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) (a : m.A V ⊤)
    (k : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.adjoinLeSubmodule V r b.2⟩ - b ∈ q) → ⟨_, m.topBound l.le a.2⟩ ∈ q) :
    (Localization.awayMap (Subring.inclusion (m.topBound l.le)) a).Etale ∧ (Localization.awayMap (Subring.inclusion (m.topBound l.le)) a).Finite := by
  letI := vanishingIdealIff V l.le
  obtain ⟨G, _, _, _, _, _, _, q, injectiveIdentity, o, -, smImpl⟩ := l.overSpec i
  exact localizationAwayMap_3 (G := G) a (injectiveIdentity.forall.2 fun g n r j e => k g g.2 (mt (o g).2 n) r j fun b => smImpl g b ▸ e b)
theorem valuationMembership_4 (q : Ideal (m.B V A)) [q.IsPrime] : ∃ w : ValuationSubring T.Ω, ∀ b : m.B V A, T.ι b.1 ∈ w ∧
    (w.valuation (T.ι b.1) < 1 ↔ b ∈ q) := surjectiveIffValuation (f := T.ι.comp (m.B V A).subtype) (injectiveInProof_4.comp Subtype.val_injective) q
theorem subringInProof.valuationMembership (l : m.subringInProof A) : m.Et ⊤ A := ⟨m.topBound l.le, fun c k a e => l.localizationAwayMap (fun _ r _ => m.lieEqTop r) a fun g r n q _ i => by
  obtain ⟨w, u⟩ := valuationMembership_4 q
  obtain ⟨Q, _, j⟩ := valuationLtOne_4 T.ι w fun f => m.xMemO T.ι w (fun a b => (u ⟨a, m.topBound l.le b⟩).1) (m.isIntegralInProof_2 f)
  exact (u _).2.1 ((j _).1 (e ▸ l.vEqAlgebraicIndependent r n k Q fun b t => (j _).2 ((u _).2.2 (i ⟨b, fMemTop_3 t⟩))))⟩

namespace ValuationCondition
variable (h : m.ValuationCondition V K π s p) (hp : p.Prime)
include h
theorem topMemAevalIdentity : (p : m.A V ⊤) ∈ m.aevalIdentity_2 V ⊤ := aMemAevalIdentity (c := p) (by simpa using h.existsMvPolynomialTotalDegree.1) _ (by simp)
theorem valuationLtOne_178 (c : AlgebraicNumbersImpl) (r) (q : Ideal (m.A V ⊤)) (n : q ≠ ⊤) (a : ⟨algebraMap AlgebraicNumbersImpl T.R c, m.supportedMembership r⟩ ∈ q) : V.valuation (c : ℂ) < 1 :=
  by_contra fun z => n (q.eq_top_of_isUnit_mem a (.of_mul_eq_one ⟨_, m.supportedMembership (c := c⁻¹) (by simpa using inv_mem' V z)⟩
    (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ fun e => z (by simp [e]), map_one]; rfl)))))
theorem existsExpSym_6 (l : m.subringInProof A) (c : m.expSym V m.Γ x x') : ∃ g ∈ m.Γ, m.expSym V A (g • x) x' := by
  let e (x : T.X) (a : m.Pt V x) := (IsLocalRing.residue V).comp (((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V
    fun b => vMembership_2 a.1 b.2)
  have k : ∀ a b : V, IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)
  obtain ⟨g, a, r⟩ := l.conj V (.id _) (e x c.1) (e x' c.2.1) (by rintro _ rfl; simp) fun b r =>
    ⟨b, rfl, ((k _ _).2 (c.2.2 b.1 (m.valuationBound_12.2 ⟨r, (m.valuationBound_12.1 b.2).2⟩))).symm⟩
  exact ⟨_, inv_mem a, c.1.smul (inv_mem a), c.2.1, fun b t => smulInvSmulMulIdentityEq g x b ▸ (k _ _).1 (r ⟨b, t⟩).symm⟩
include hp
theorem powMembership_10 (a : f ∈ T.aevalEqU A) : ∃ n : ℕ, (p : T.R) ^ n * f ∈ m.B V A :=
  (h.den hp f).imp fun _ i => m.valuationBound_12.2 ⟨(subgroupRingAut A).mul_mem (pow_mem (natCast_mem _ p) _) a, i⟩
theorem submoduleLeW (q : Ideal (m.A V ⊤)) [i : q.IsPrime] (a : (p : m.A V ⊤) ∈ q) : m.aevalIdentity_2 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, e⟩ => by
  have p0 : (p : AlgebraicNumbersImpl) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n, r⟩ := valuationBound_14 hp V h.existsMvPolynomialTotalDegree.1 (isAlgebraic_nat p) (mem_algebraicClosure_iff.1 c.2) (Nat.cast_ne_zero.2 hp.ne_zero) l
  refine i.mem_of_pow_mem n (q.mem_of_dvd ⟨⟨_, m.supportedMembership (c := c ^ n / p) ((V.valuation_le_one_iff _).1 (by
    simpa using div_le_one_of_le₀ r.le zero_le))⟩, Subtype.ext ?_⟩ a)
  rw [Subring.coe_pow, e, ← map_pow, ← congrArg (algebraMap AlgebraicNumbersImpl T.R) (mul_div_cancel₀ (c ^ n) p0), map_mul, map_natCast]; rfl
theorem vEqAlgebraicIndependent (o : A ∈ T.Op) (le : A ≤ m.Γ) (e : m.Et V A) (a : g ∈ m.Γ) (c : m.expSym V A (g • x) x) : g ∈ A := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.2.1.2
  have z : ∀ f ∈ m.A V ⊤, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.algebraicNumbersIdentity g f x, m.fMembership_3 k g a]
  let φ (x : T.X) (a : m.Pt V x) := ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V fun b => vMembership_2 a.1 b.2
  let t := Subring.inclusion l ⟨_, m.aevalMemDegree V d⟩
  have u1 : IsUnit (φ x c.2.1 t) := (V.valuation_eq_one_iff _).2 u
  have primrecGtUnpair : IsUnit (φ _ c.1 t) := (V.valuation_eq_one_iff _).2 ((congrArg _ (z _ (m.aevalMemDegree V d))).trans u)
  have := letIToAlgebraEq (algebraMapLocalization_2 (e d k ⟨_, m.aevalMemDegree V d⟩ rfl).1) _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    (IsLocalization.Away.lift t primrecGtUnpair) (IsLocalization.Away.lift t u1) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Subtype.ext (z (Subring.inclusion l b).1 (by rw [subringIdentity_4]; exact b.2))) fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers t) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (c.2.2 b.1 b.2)))) b)
  refine m.valuationBoundTransEq (x := x) o le a fun f r => ?_
  obtain ⟨n, q⟩ := h.powMembership_10 hp r
  have := RingHom.congr_fun this (algebraMap (m.B V A) _ ⟨_, q⟩)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  replace this : T.ev (g • x) (p ^ n * f) = T.ev x (p ^ n * f) := congrArg Subtype.val this
  simpa [hp.ne_zero] using this
theorem letIHaveI_3 (l : m.subringInProof A) (u : ∀ g ∈ m.Γ, ∀ w, m.valuationInProof V w → (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A) :
    m.Et V A := by
  letI := vanishingIdealIff V l.le
  haveI := h.adjoinMembership_2
  obtain ⟨G, _, _, _, _, _, _, κ, injectiveIdentity, oneMemPow, -, smImpl⟩ := l.overSpec fun _ => h.fderivIdentity
  haveI := Algebra.IsInvariant.isIntegral (m.A V ⊤) (m.B V A) G
  have u' : ∀ (g : m.Γ) (r : Ideal (m.B V A)), r.IsPrime → r.under (m.A V ⊤) = m.aevalIdentity_2 V ⊤ →
      (∀ b, κ g • b - b ∈ r) → g.1 ∈ A := fun g r _ e i => by
    obtain ⟨w, k⟩ := valuationMembership_4 r
    exact u g g.2 w (fun a => ⟨(k ⟨_, m.topBound l.le a.2⟩).1, (k ⟨_, m.topBound l.le a.2⟩).2.trans (by rw [← e, letIInProof_26])⟩) fun b t =>
      (k _).2.2 (smImpl g _ ▸ i ⟨b, t⟩ :)
  choose t t1 t2 using fun g : G => show ∃ t ∉ m.aevalIdentity_2 V ⊤, g ≠ 1 →
      t ∈ (Ideal.span (Set.range fun b : m.B V A => g • b - b)).under (m.A V ⊤) by
    by_contra! k
    obtain ⟨g, rfl⟩ := injectiveIdentity g
    obtain ⟨r, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (m.aevalIdentity_2 V ⊤) _ fun t z => by_contra fun n => (k t n).2 z
    exact (k 1 ((Ideal.ne_top_iff_one _).1 h.adjoinMembership_2.ne_top)).1 ((oneMemPow g).2
      (u' g r b c fun b => a (Ideal.subset_span ⟨b, rfl⟩)))
  have t3Impl : ∏ g, t g ∉ m.aevalIdentity_2 V ⊤ := fun z => let ⟨g, _, z⟩ := h.adjoinMembership_2.prod_mem_iff.1 z; t1 g z
  refine ⟨m.topBound l.le, fun c k a e => l.localizationAwayMap (fun _ => h.fderivIdentity) a fun g r n q hq i => by_contra fun z => ?_⟩
  have g0Impl : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.adjoinLeSubmodule V r b.2⟩ - b ∈ q) →
      (p : m.A V ⊤) ∈ q.under _ ∨ a ∈ q.under _ := fun g r n q _ i => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, v⟩ := valuationMembership_4 q
    have p1 : w.valuation (T.ι p) = 1 := (valuationIffCoeff w (v p).1).2 (mt (v p).2.1 (by simpa [Ideal.mem_comap] using z))
    obtain ⟨Q, j, o⟩ := valuationLtOne_4 T.ι w fun f => by
      obtain ⟨N, d⟩ := h.den hp f
      have := (w.valuation_le_one_iff _).2 (m.xMemO T.ι w (fun a b => (v ⟨a, m.topBound l.le b⟩).1) d)
      rwa [map_mul, map_mul, map_pow, map_pow, p1, one_pow, one_mul, w.valuation_le_one_iff] at this
    refine (letIInProof_26 l.le).2 <| (v ⟨_, m.topBound l.le a.2⟩).2.1 ((o _).1 (e.symm.subst (motive := (· ∈ Q)) (l.vEqAlgebraicIndependent r n k Q fun b t => ?_)))
    obtain ⟨N, d⟩ := h.powMembership_10 hp t
    refine (j.mem_or_mem ?_).resolve_left fun z : (p : T.R) ^ N ∈ Q => ((o _).1 (j.mem_of_pow_mem N z)).ne p1
    simpa [mul_sub] using (o _).2 ((v _).2.2 (i ⟨_, d⟩))
  have sq := h.submoduleLeW hp (q.under (m.A V ⊤)) ((g0Impl g r n q hq i).resolve_right (mt (letIInProof_26 l.le).1 z))
  obtain ⟨N, b, evalIdentity⟩ := h.gen.2 c k
  let J (I : Fin (T.n + 1) → m.κ) : m.A V ⊤ := ⟨_, mul_mem (m.lamMembership V (I 0)) (m.topBound_5 (h.gen.1 I))⟩
  obtain ⟨I, hI⟩ : ∃ I, algebraMap _ (m.B V A) (J I) ∉ q := by
    by_contra! w
    refine z ((letIInProof_26 l.le).1 ((Ideal.IsPrime.under (m.A V ⊤) q).mem_of_pow_mem (r := a) N ?_))
    rw [show a ^ N = ∑ I, ⟨_, m.topBound_5 (b I).2⟩ * J I from Subtype.ext (by simp [J, e, evalIdentity])]
    exact sum_mem fun I _ => Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (w I))
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := subMemR (B := m.B V A) (Subring.inclusion (m.addBound_15 V)) (fun b => ⟨_, m.lamMembership V (I b)⟩) (a * J I) p (∏ g, t g)
    (m.aevalIdentity_2 V ⊤) q (h.etaleLam ⊤ le_top c k I _ _ _ (congrArg (· * _) e) fun _ => rfl)
    (l.localizationAwayMap (fun _ => h.fderivIdentity) _ fun g r n q hq i => (letIInProof_26 l.le).1 <| (g0Impl g r n q hq i).elim (Ideal.mul_mem_right _ _)
      fun z => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ z)).1
    (l.localizationAwayMap (fun _ => h.fderivIdentity) _ fun g r n q _ i => (letIInProof_26 l.le).1 <| (q.under (m.A V ⊤)).mul_mem_right _ (Ideal.prod_mem _ (Finset.mem_univ _)
      (Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun b => by rw [smImpl]; exact i b)) (t2 (κ ⟨g, r⟩) (mt (oneMemPow _).1 n))))).1
    (Nat.cast_ne_zero.2 hp.ne_zero) (fun z => t3Impl (z ▸ zero_mem _)) (fun w => (hq.mem_or_mem ((map_mul _ _ _).subst (motive := (· ∈ q)) w)).elim z hI)
    (fun n j b ⟨d, w⟩ => by
      have p0 : (p : T.R) ^ n * ((p ^ n : AlgebraicNumbersImpl)⁻¹ • b.1) = b.1 := by
        rw [← map_natCast (algebraMap AlgebraicNumbersImpl T.R), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ (by simp [hp.ne_zero])]
      refine ⟨⟨_, m.valuationBound_12.2 ⟨(subgroupRingAut A).smul_mem (m.valuationBound_12.1 b.2).1 _, h.normedFieldEqNorm fun v o => ?_⟩⟩, Subtype.ext (by simpa using p0.symm)⟩
      have : (∏ g, t g).1 ^ j * ((p ^ n : AlgebraicNumbersImpl)⁻¹ • b.1) = d.1 := mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) (by
        rw [algebraMapEqHahnSeries_4, map_natCast] at w; rw [mul_left_comm, p0]; exact congrArg Subtype.val w)
      have := (v.valuation_le_one_iff _).2 (this ▸ o.int (m.valuationBound_12.1 d.2).2)
      rwa [map_mul, map_mul, map_pow, map_pow, o.mvPolynomialIdentity t3Impl, one_pow, one_mul, v.valuation_le_one_iff] at this)
    (Ideal.span_mono fun b ⟨d, v, w⟩ => ⟨⟨b.1, d, ⟨(V.valuation_le_one_iff _).1 v.le, trivial⟩, w.symm⟩, Ideal.mem_comap.1 (sq (aMemAevalIdentity v b w)), rfl⟩) (by
      rintro ⟨_, d, v, rfl⟩ w
      exact aMemAevalIdentity (h.valuationLtOne_178 d v.1 (q.under _) (Ideal.comap_ne_top _ hq.ne_top) (Ideal.mem_comap.2 w)) _ rfl)
  exact n (u' ⟨g, r⟩ y y1Impl y2 (hRLeY (MulSemiringAction.toAlgEquiv _ _ (κ ⟨g, r⟩)) fun b => by
    rw [MulSemiringAction.toAlgEquiv_apply, smImpl]; exact i b))
theorem gMemA (l : m.subringInProof A) (a : g ∈ m.Γ) (e : ∀ b ∈ m.B V A, T.ρ g b = b) : g ∈ A := by_contra fun n => by
  obtain ⟨x, -, c, k, u⟩ := h.aevalIdentity_3
  have := l.vEqAlgebraicIndependent a n k ⊥ fun b t => by
    obtain ⟨N, d⟩ := h.powMembership_10 hp t
    simpa [hp.ne_zero, sub_eq_zero] using e _ d
  simp [show m.optionEquivLeftEqZero c = 0 from this] at u
theorem split (le : A ≤ m.Γ) (u : m.valuationInProof V w) (b : f ∈ m.B V A) (n : f ≠ 0) : ∃ c : AlgebraicNumbersImpl, (c : ℂ) ∈ V ∧ ∃ s ∈ m.B V A, ∃ r ∈ m.B V A,
    w.valuation (T.ι s) = 1 ∧ w.valuation (T.ι r) = 1 ∧ s * f = algebraMap AlgebraicNumbersImpl T.R c * r := by
  obtain ⟨c, e⟩ := h.val u (T.ι f)
  have c0 := e ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ injectiveInProof_4).2 n)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.detLog le u (m.valuationBound_12.1 b).1 ((subgroupRingAut A).algebraMap_mem c) (fun z => c0 (by simp [z]))
    ((w.valuation_le_one_iff _).1 (by rw [map_div₀, e, div_self c0]))
  refine ⟨c, (u.coeffEqSupport c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 (u.int (m.valuationBound_12.1 b).2))), s, s1, r, r1, v,
    mul_right_cancel₀ c0 ?_, q.trans (mul_comm _ _)⟩
  rw [← map_mul, ← map_mul, ← q, map_mul, map_mul, v, e]
theorem powDvdIdeal (l : m.subringInProof A) (n : ¬ p ∣ A.relIndex m.Γ) : m.Et V A := h.letIHaveI_3 hp l fun g a w u i => h.gMemA hp l a fun b t => by
  letI := vanishingIdealIff V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, -, -, cd, smImpl⟩ := l.overSpec fun _ => h.fderivIdentity
  obtain ⟨q, _, e⟩ := u.cenImpl A
  refine congrArg Subtype.val ((smImpl ⟨g, a⟩ ⟨b, t⟩).symm.trans <| distLeAdd.T.powDvdIdeal (G := q.inertia G) q (fun g b => g.2 b) (fun z => ((e _).1 z).ne
    ((congrArg _ (map_natCast (T.ι.comp (m.B V A).subtype) _)).trans (valuationEqOne_31 w hp (by simpa using (u p).2.2 h.topMemAevalIdentity)
      fun d => n (cd ▸ d.trans (Subgroup.card_subgroup_dvd_card _))))) (fun b z => ?_)
    ⟨κ ⟨g, a⟩, fun b => by rw [smImpl]; exact (e _).2 (i b.1 b.2)⟩ ⟨b, t⟩)
  obtain ⟨c, v, s, s1, r, r1, s2, r2, k⟩ := h.split hp l.le u b.2 fun q => z (Subtype.ext q)
  exact ⟨algebraMap (m.A V ⊤) _ ⟨_, m.supportedMembership v⟩, ⟨s, s1⟩, ⟨r, r1⟩, fun g => smul_algebraMap g.1 _, fun z => ((e _).1 z).ne s2,
    fun z => ((e _).1 z).ne r2, Subtype.ext k⟩
theorem star (l : m.subringInProof A) (etaleLam : m.Et V A) {σ : ℂ ≃+* ℂ} {Φ : T.R ≃+* T.R} (starIdentity_2 : T.AlgebraicNumbersAlgebraMapCondition σ Φ) (valuationLtOne_6 : SiegelModularVarieties.GaloisOrbitLemmas.IsAlgebraicValuationCondition V σ)
    (z : ∀ i, Φ (m.z i) = m.z i) (co : ∀ f ∈ T.aevalEqU A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) (c : m.Pt V x) (r : m.RationalPointInProof AlgebraicNumbersImpl x)
    (mv : T.SubgroupEquivSubmoduleCondition σ Φ A x x) (b : f ∈ m.B V A) : Φ f ∈ m.B V A ∧ (∀ w, m.valuationInProof V w → w.valuation (T.ι (Φ f - f)) < 1) ∧
      ∀ x, m.Pt V x → V.valuation (T.ev x (Φ f - f)) < 1 := by
  letI := vanishingIdealIff V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, injectiveIdentity, o, -, smImpl⟩ := l.overSpec fun _ => h.fderivIdentity
  have k : ∀ a : AlgebraicNumbersImpl, (a : ℂ) ∈ V → ∃ d : AlgebraicNumbersImpl, V.valuation (d : ℂ) < 1 ∧ Φ (algebraMap AlgebraicNumbersImpl T.R a) = algebraMap AlgebraicNumbersImpl T.R (a + d) := fun a v =>
    ⟨⟨σ a, mem_algebraicClosure_iff.2 (SiegelModularVarieties.hPowIdentity_8.isAlgebraicAdjoin_6 σ.toRingHom (mem_algebraicClosure_iff.1 a.2))⟩ - a,
      valuationLtOne_6 _ (mem_algebraicClosure_iff.1 a.2) v, fIdentity_2 fun x => by rw [starIdentity_2.1, add_sub_cancel, AlgHom.commutes]; rfl⟩
  have powEqMul : ∀ a ∈ m.A V ⊤, Φ a ∈ m.A V ⊤ := m.powBoundInProof_5 (S := (m.A V ⊤).comap Φ.toRingHom) (fun a v => show Φ _ ∈ m.A V ⊤ by
    obtain ⟨d, l, e⟩ := k a v
    rw [e]; exact m.supportedMembership (add_mem v ((V.valuation_le_one_iff _).1 l.le))) fun i => show Φ _ ∈ m.A V ⊤ by rw [z]; exact m.lamMembership V i
  have powEqMul_2 : ∀ f ∈ m.B V A, Φ f ∈ m.B V A := fun f b => m.valuationBound_12.2 ⟨fun g a => by
    rw [← co f (m.valuationBound_12.1 b).1 g (l.le a), (m.valuationBound_12.1 b).1 g a], m.isIntegralElemInProof Φ.toRingHom (fun a t =>
      isIntegral_algebraMap (x := (⟨_, powEqMul a t⟩ : m.A V ⊤))) (m.valuationBound_12.1 b).2⟩
  obtain ⟨Ψ, hMeanEqIdentity⟩ : ∃ Ψ : m.B V A →+* m.B V A, ∀ b, (Ψ b).1 = Φ b := ⟨Φ.toRingHom.restrict _ _ powEqMul_2, fun _ => rfl⟩
  obtain ⟨w, u⟩ := h.algebraicIndependentIdentity
  obtain ⟨q, _, e⟩ := u.cenImpl A
  obtain ⟨d, _, e'⟩ := isPrimeIffValuation (A := A) c.1
  have k1Impl : ∀ (g : G) b, Ψ (g • b) = g • Ψ b := injectiveIdentity.forall.2 fun g b => Subtype.ext (by
    simp only [smImpl, hMeanEqIdentity]; exact co _ (m.valuationBound_12.1 b.2).1 g g.2)
  have k2Impl : ∀ a : m.A V ⊤, Ψ (algebraMap _ _ a) - algebraMap _ _ a ∈ q := fun a => by
    obtain ⟨a', t, v⟩ := m.powBoundInProof_5 (S := (((Ideal.Quotient.mk q).comp Ψ).eqLocus (Ideal.Quotient.mk q)).map (m.B V A).subtype)
      (fun a v => ⟨⟨_, m.topBound l.le (m.supportedMembership v)⟩, Ideal.Quotient.eq.2 ((e _).2 (by
        obtain ⟨d, l, e⟩ := k a v
        simpa [hMeanEqIdentity, e] using (u.valuationIff_11 d).2 l)), rfl⟩)
      (fun i => ⟨⟨_, m.topBound l.le (m.lamMembership V i)⟩, congrArg (Ideal.Quotient.mk q) (Subtype.ext ((hMeanEqIdentity _).trans (z i))), rfl⟩) a.2
    rw [← (Subtype.ext v : a' = algebraMap _ _ a)]
    exact Ideal.Quotient.eq.1 t
  have k3 : ∀ g : G, (∀ b, g • b - b ∈ d) → g = 1 := injectiveIdentity.forall.2 fun g i => (o g).2 (A.inv_mem_iff.1 (h.vEqAlgebraicIndependent hp l.op l.le etaleLam
    (inv_mem g.2) ⟨c.smul (inv_mem g.2), c, fun b t => by simpa [smImpl, smulInvSmulMulIdentityEq] using (e' _).1 (i ⟨b, t⟩)⟩))
  have k4 : ∀ b, Ψ b - b ∈ d := fun b => (e' _).2 (by
    simpa [hMeanEqIdentity, mv _ (m.valuationBound_12.1 b.2).1] using valuationLtOne_6 _ (isAlgebraicInProof_3 r _) (vMembership_2 c.1 b.2))
  have key : ∀ y : Ideal (m.B V A), y.IsPrime → m.aevalIdentity_2 V ⊤ ≤ y.under _ → ⟨_, sub_mem (powEqMul_2 f b) b⟩ ∈ y := fun y _ t => by
    rw [show (⟨_, sub_mem (powEqMul_2 f b) b⟩ : m.B V A) = Ψ ⟨f, b⟩ - ⟨f, b⟩ from Subtype.ext (by simp [hMeanEqIdentity])]
    exact distLeAdd.T.star (A := m.A V ⊤) q d y (fun a t => (letIInProof_26 l.le).2 ((e' _).2 (aevalIdentityEqMvPolynomial c.1 ((u a).2.1 ((e _).1 ((letIInProof_26 l.le).1 t))))))
      (fun a v => t ((u a).2.1 ((e _).1 ((letIInProof_26 l.le).1 v)))) Ψ k1Impl k2Impl k3 k4 ⟨f, b⟩
  refine ⟨powEqMul_2 f b, fun w u => ?_, fun x c => ?_⟩
  · obtain ⟨y, i, e⟩ := u.cenImpl A
    exact (e _).1 (key y i fun a t => (letIInProof_26 l.le).2 ((e _).2 ((u a).2.2 t)))
  · obtain ⟨y, i, e⟩ := isPrimeIffValuation (A := A) c.1
    exact (e _).1 (key y i fun a t => (letIInProof_26 l.le).2 ((e _).2 (aevalIdentityEqMvPolynomial c.1 t)))
end ValuationCondition

end PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate
