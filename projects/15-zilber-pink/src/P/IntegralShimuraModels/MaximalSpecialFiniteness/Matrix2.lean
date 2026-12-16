import P.PureShimuraBounds.CongruenceSpans.MulPosThreePos
import P.IntegralShimuraModels.IntegralExpansions.IsAlgebraic

set_option autoImplicit false
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T PureShimura.IntegralExpansions MvPowerSeries
variable {σ : Type} {V : ValuationSubring ℂ} {p : ℕ}

local instance {k : Type} [Field k] : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
abbrev matrixInProof_121 (σ : Type) := Algebra.adjoin ℤ (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ ℂ))
theorem injectiveTensorProduct {O k : Type} [CommRing O] [CommRing k] {j : O →+* k} (i : Function.Injective j) : Function.Injective (map (σ := σ) j) :=
  fun _ _ q => MvPowerSeries.ext fun m => i (congrArg (coeff m) q)
theorem coeffIdentity_312 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) {φ : MvPowerSeries σ ℂ} (h : IsAlgebraic (matrixInProof_121 σ) φ) : (∀ a, IsAlgebraic ℚ (coeff a φ)) ∧
    ∃ s : Finset ℂ, ∀ g : ℂ ≃+* ℂ, (∀ a ∈ s, IsAlgebraic ℚ a → g a = a) → ∀ a, g (coeff a φ) = coeff a φ := by
  classical
  obtain ⟨P, p0, e⟩ := h
  have rtImpl : ∀ g : ℂ ≃+* ℂ, map g.toRingHom φ ∈ P.rootSet (MvPowerSeries σ ℂ) := fun g => by
    have c : ∀ a ∈ matrixInProof_121 σ, map g.toRingHom a = a := fun a q => by
      induction q using Algebra.adjoin_induction with
      | mem a q => obtain ⟨i, rfl⟩ := q; exact map_X _ i
      | algebraMap n => simp
      | add a b _ _ i j => rw [map_add, i, j]
      | mul a b _ _ i j => rw [map_mul, i, j]
    refine Polynomial.mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0, ?_⟩
    have := congrArg (map g.toRingHom) e
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, show (map g.toRingHom).comp (algebraMap (matrixInProof_121 σ) _) = algebraMap (matrixInProof_121 σ) _ from
      RingHom.ext fun a => c a a.2] at this
  have singleMembership := P.rootSet_finite (MvPowerSeries σ ℂ)
  have al : ∀ a, IsAlgebraic ℚ (coeff a φ) := fun a => isAlgebraicAdjoin_2 auImpl (singleMembership.image (coeff a)).countable fun g _ => ⟨_, rtImpl g, coeff_map _ a φ⟩
  choose d hd using fun ψ : MvPowerSeries σ ℂ => show ∃ d, coeff d ψ = coeff d φ → ψ = φ by
    by_contra! c; exact (c 0).2 (MvPowerSeries.ext fun d => (c d).1)
  exact ⟨al, singleMembership.toFinset.image fun ψ => coeff (d ψ) φ, fun g f a => (coeff_map g.toRingHom a φ).symm.trans (congrArg (coeff a)
    (hd _ ((coeff_map _ _ φ).trans (f _ (Finset.mem_image_of_mem (fun ψ => coeff (d ψ) φ) (singleMembership.mem_toFinset.2 (rtImpl g))) (al _)))))⟩
theorem valuationBound_5 (hp : p.Prime) (h : V.valuation p < 1) (k : IntermediateField ℚ ℂ) [NumberField k] : ∃ π ∈ k, π ≠ 0 ∧ V.valuation π < 1 ∧
    ∀ a, IsAlgebraic ℚ a → (∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a) → V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  obtain ⟨π, mulIdentity_5, p0, p1, hπ⟩ := valuationIdentity_2 hp V h k
  refine ⟨π, mulIdentity_5, p0, p1, fun a al f lt => not_lt.1 fun c => ?_⟩
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  obtain ⟨g, i, -, ne⟩ := SiegelModularVarieties.hPowIdentity_8.existsMvPolynomialTotalDegree k (SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff SiegelModularVarieties.F.cardinalInProof) V hp.ne_zero h al fun b m e => by
    obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
    rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
    rw [← e, e', ← not_le] at c
    exact c (by simpa using zpow_le_zpow_right_of_le_one₀ z p1.le (show 1 ≤ t from lt))
  exact ne (f g i)
theorem bijectiveKer (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (hp : p.Prime) (h : V.valuation p < 1) {R : Type} [CommRing R] [Algebra AlgebraicNumbersImpl R]
    (τ τ' : R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ ℂ) (y : ∀ i, ∃ y, τ y = .X i ∧ τ' y = .X i)
    (al : ∀ b, IsAlgebraic (matrixInProof_121 σ) (τ b) ∧ IsAlgebraic (matrixInProof_121 σ) (τ' b)) (valuationLtOne_6 : ∀ b, subringInProof_21 V (τ b) → subringInProof_21 V (τ' b) → subringInProof_5 V (τ' b - τ b))
    (b : R) (i : subringInProof_21 V (τ b)) (i' : subringInProof_21 V (τ' b)) : τ' b = τ b := by
  classical
  obtain ⟨a1, s, f⟩ := coeffIdentity_312 auImpl (al b).1
  obtain ⟨a2, s', f'⟩ := coeffIdentity_312 auImpl (al b).2
  obtain ⟨k, _, hk⟩ := detIdentity_2 (s ∪ s')
  obtain ⟨π, mulIdentity_5, p0, p1, hπ⟩ := valuationBound_5 hp h k
  have pa := SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k mulIdentity_5
  obtain ⟨Λ, mem⟩ : ∃ Λ : Subfield ℂ, ∀ a, a ∈ Λ ↔ IsAlgebraic ℚ a ∧ ∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a :=
    ⟨AlgebraicNumbersImpl.toSubfield ⊓ ⨅ g : {g : ℂ ≃+* ℂ // ∀ b ∈ k, g b = b}, g.1.toRingHom.eqLocusField (.id ℂ), fun a =>
      and_congr mem_algebraicClosure_iff (Subfield.mem_iInf.trans Subtype.forall)⟩
  let O := V.toSubring ⊓ Λ.toSubring
  let ρ := (IsLocalRing.residue V).comp (O.subtype.codRestrict V fun a => a.2.1)
  have tendstoGtAtTop : ∀ a, ρ a = 0 ↔ V.valuation a.1 < 1 := fun a => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have pl := (mem π).2 ⟨pa, fun g q => q π mulIdentity_5⟩
  haveI := Fact.mk hp
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast ρ p).symm.trans ((tendstoGtAtTop _).2 h))
  have ijImpl := injectiveTensorProduct (σ := σ) O.subtype_injective
  have key := fun N => rangeMembership_2 (p := p) ρ (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩) (fun z => p0 (congrArg Subtype.val z))
    (fun a => (tendstoGtAtTop a).trans ⟨fun l => ⟨⟨a / π, (V.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (hπ a ((mem _).1 a.2.2).1 ((mem _).1 a.2.2).2 l) zero_le), Λ.div_mem a.2.2 pl⟩,
      Subtype.ext (mul_div_cancel₀ _ p0).symm⟩, by
        rintro ⟨c, rfl⟩
        exact (map_mul V.valuation π c).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le p1 ((V.valuation_le_one_iff _).2 c.2.1))⟩)
    ((τ.toRingHom.prod τ'.toRingHom).range.comap ((map O.subtype).prodMap (map O.subtype)))
    (fun i => (y i).imp fun _ e => Prod.ext (e.1.trans (map_X O.subtype i).symm) (e.2.trans (map_X O.subtype i).symm)) (fun a b ⟨c, e⟩ => by
      have k : ∀ (t : R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ ℂ) a, t c = map O.subtype (C ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩ * a) →
          t ((⟨π, mem_algebraicClosure_iff.2 pa⟩ : AlgebraicNumbersImpl)⁻¹ • c) = map O.subtype a := fun t a e => by
        rw [map_smul, inv_smul_eq_iff₀ fun z => p0 (congrArg Subtype.val z), e, map_mul, map_C, Algebra.smul_def]; rfl
      exact ⟨_, Prod.ext (k τ a (congrArg Prod.fst e)) (k τ' b (congrArg Prod.snd e))⟩) (fun t ⟨c, e⟩ => by
      have e1 : τ c = map O.subtype t.1 := congrArg Prod.fst e
      have e2 : τ' c = map O.subtype t.2 := congrArg Prod.snd e
      have := valuationLtOne_6 c (fun a => e1 ▸ (coeff a t.1).2.1) fun a => e2 ▸ (coeff a t.2).2.1
      rw [e1, e2, ← map_sub] at this
      rw [← sub_eq_zero, ← map_sub]
      exact MvPowerSeries.ext fun a => (tendstoGtAtTop _).2 (this a)) (fun t ⟨c, e⟩ => by
      by_contra! q
      exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun f z => by_contra fun n => q f n (ijImpl (by
        rw [mvPowerSeriesEqAeval_2, map_zero, ← show τ c = map O.subtype t.1 from congrArg Prod.fst e]; exact z)))).2 (al c).1) N
    (fun a => ⟨_, i a, (mem _).2 ⟨a1 a, fun g q => f g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩,
      fun a => ⟨_, i' a, (mem _).2 ⟨a2 a, fun g q => f' g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩) ⟨b, rfl⟩
  refine MvPowerSeries.ext fun a => by_contra fun n => ?_
  obtain ⟨N, l⟩ := valuationBound_14 hp V h ((a2 a).sub (a1 a)) pa (sub_ne_zero.2 n) p1
  obtain ⟨η, e⟩ := key N
  rw [← map_pow] at e
  rw [show coeff a (τ' b) - coeff a (τ b) = π ^ N * (coeff a η).1 from congrArg Subtype.val ((congrArg (coeff a) e).trans
    (coeff_C_mul a η _)), map_mul, map_pow] at l
  exact l.not_ge (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (coeff a η).2.1))

variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {K : IntermediateField ℚ ℂ} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {A : Subgroup T.G} {x : T.X}
  {I : Fin (T.n + 1) → m.κ} {τ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries (Fin T.n) ℂ}
theorem sMODIffPow (φ : MvPowerSeries σ V) : map (IsLocalRing.residue V) φ = 0 ↔ subringInProof_5 V (map V.subtype φ) :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun _ => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _))
theorem subringMemValuation (V : ValuationSubring ℂ) (τ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries σ ℂ) : ∃ w : ValuationSubring T.Ω, ∀ f, subringInProof_21 V (τ f) →
    T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ subringInProof_5 V (τ f)) := by
  obtain ⟨t, e⟩ := existsRingEquivOfBijective_2 (injectiveTensorProduct V.subtype_injective) (τ.toRingHom.comp ((map V.subtype).range.comap τ.toRingHom).subtype) fun a => a.2
  haveI := RingHom.ker_isPrime ((map (IsLocalRing.residue V)).comp t)
  obtain ⟨w, u⟩ := surjectiveIffValuation (f := T.ι.comp ((map V.subtype).range.comap τ.toRingHom).subtype) (injectiveInProof_4.comp Subtype.val_injective)
    (RingHom.ker ((map (IsLocalRing.residue V)).comp t))
  exact ⟨w, fun f i => (u ⟨f, fun a => ⟨_, i a⟩, rfl⟩).imp_right (·.trans ((sMODIffPow _).trans (by rw [e]; rfl)))⟩
theorem fEqRange_4 (f : T.R) : f = ∑ j ∈ Finset.range ((T.gam f).natDegree + 1), (T.gam f).coeff j := by
  simpa [Polynomial.eval_eq_sum_range] using (gamEqF f).symm
variable (h : m.ValuationCondition V K π s p) (c : m.Pt V x) (u : V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1)
  (ty : T.SubringDerivationMvPowerSeriesData x (m.z (I 0)) (fun b => m.z (I b.succ)) τ)
include h c u
theorem valuationEqAlgebraMap_6 : ∃ a : m.A V ⊤, V.valuation (T.ev x a.1) = 1 ∧ ((algebraMap (m.A V ⊤) (Localization.Away a)).comp
    (MvPolynomial.eval₂Hom (Subring.inclusion (m.addBound_15 V)) fun b => ⟨_, m.lamMembership V (I b)⟩)).Etale :=
  let ⟨d, k, v⟩ := c.2
  ⟨⟨_, mul_mem (m.aevalMemDegree V d) (mul_mem (m.lamMembership V _) (m.topBound_5 (h.gen.1 I)))⟩, by rw [map_mul, map_mul V.valuation, v, u, one_mul],
    h.etaleLam ⊤ le_top d k I _ _ _ rfl fun _ => rfl⟩
theorem valuationEqOne_133 : V.valuation (T.ev x (m.z (I 0))) = 1 := (SiegelModularVarieties.hPowIdentity_8.powEqOne_3 _ ((V.valuation_le_one_iff _).2 (c.1 _))
  ((V.valuation_le_one_iff _).2 (m.vMembership c.1 _ (h.gen.1 I))) (map_mul (T.ev x) _ _ ▸ u)).1
include ty
theorem isAlgebraicMatrix_2 (r : m.RationalPointInProof AlgebraicNumbersImpl x) (f : T.R) : IsAlgebraic (matrixInProof_121 (Fin T.n)) (τ f) := by
  obtain ⟨a, v, e⟩ := valuationEqAlgebraMap_6 h c u
  let U := Subalgebra.algebraicClosure (matrixInProof_121 (Fin T.n)) (MvPowerSeries (Fin T.n) ℂ)
  haveI := charZero_of_injective_ringHom (C_injective (σ := Fin T.n) (R := ℂ))
  have k : ∀ a ∈ AlgebraicNumbersImpl, C a ∈ U := fun a q => show IsAlgebraic (matrixInProof_121 (Fin T.n)) (algebraMap ℂ (MvPowerSeries (Fin T.n) ℂ) a) from
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 q)).algebraMap.extendScalars (RingHom.injective_int _)
  have k' : ∀ a : AlgebraicNumbersImpl, τ (algebraMap AlgebraicNumbersImpl T.R a) ∈ U := fun a => by rw [AlgHom.commutes]; exact k a a.2
  have := isAlgebraicInProof_11 (S₀ := matrixInProof_121 (Fin T.n)) e (τ.toRingHom.comp (m.A V ⊤).subtype) (fun z => by
    rw [← ty.1, show τ a.1 = 0 from z] at v; simp at v) fun P => show _ ∈ U by
      induction P using MvPolynomial.induction_on with
      | C a => obtain ⟨_, a, q, rfl⟩ := a; rw [MvPolynomial.eval₂Hom_C]; exact k' a
      | add a b i j => simpa only [map_add] using add_mem i j
      | mul_X a i j =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        refine mul_mem j (show τ (m.z (I i)) ∈ U from i.cases (ty.2.1 ▸ k _ (r _)) fun b => ?_)
        rw [ty.2.2 b]
        exact add_mem (k _ (r _)) (U.algebraMap_mem ⟨_, Algebra.subset_adjoin ⟨b, rfl⟩⟩)
  haveI ia := (Subalgebra.isAlgebraic_iff U).1 fun _ => id
  exact ((m.isIntegralInProof_2 f).map_of_comp_eq (T := U) ((τ.toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict U fun a => m.powBoundInProof_5
    (S := U.toSubring.comap τ.toRingHom) (fun a _ => k' a) (fun i => this ⟨_, m.lamMembership V i⟩) a.2) τ.toRingHom rfl).trans_isAlgebraic _
theorem valuationIffSubring_2 (hp : p.Prime) (le : A ≤ m.Γ) (integrableGt : ∀ f ∈ m.B V A, subringInProof_21 V (τ f)) : ∃ w, m.valuationInProof V w ∧ ∀ b ∈ m.B V A,
    w.valuation (T.ι b) < 1 ↔ ∀ j, subringInProof_5 V (τ ((T.gam b).coeff j)) := by
  obtain ⟨a, v, e⟩ := valuationEqAlgebraMap_6 h c u
  obtain ⟨t, etaleLam⟩ := existsRingEquivOfBijective_2 (injectiveTensorProduct V.subtype_injective) (τ.toRingHom.comp (m.B V A).subtype) fun b => ⟨fun a => ⟨_, integrableGt _ b.2 a⟩, rfl⟩
  obtain ⟨γ, eg⟩ := existsRingEquivOfBijective_2 (j := Polynomial.mapRingHom (m.B V A).subtype) (Polynomial.map_injective _ Subtype.val_injective)
    ((T.gam : T.R →+* _).comp (m.B V A).subtype) fun b => (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, gamMembership b.2 j⟩, rfl⟩
  obtain ⟨χ, polynomialEqMvPolynomial⟩ : ∃ χ : m.B V A →+* Polynomial (MvPowerSeries (Fin T.n) (IsLocalRing.ResidueField V)), ∀ b j β,
      map V.subtype β = τ ((T.gam b.1).coeff j) → (χ b).coeff j = map (IsLocalRing.residue V) β :=
    ⟨(Polynomial.mapRingHom ((map (IsLocalRing.residue V)).comp t)).comp γ, fun b j β q => (Polynomial.coeff_map _ j).trans (congrArg
      (map (IsLocalRing.residue V)) (injectiveTensorProduct V.subtype_injective ((etaleLam _).trans ((congrArg τ ((Polynomial.coeff_map _ j).symm.trans
        (congrArg (·.coeff j) (eg b)))).trans q.symm))))⟩
  have mvPolynomialInProof : ∀ b, χ b = 0 ↔ ∀ j, subringInProof_5 V (τ ((T.gam b.1).coeff j)) := fun b => Polynomial.ext_iff.trans (forall_congr' fun j => by
    rw [polynomialEqMvPolynomial b j _ (etaleLam ⟨_, gamMembership b.2 j⟩), Polynomial.coeff_zero, sMODIffPow, etaleLam]; rfl)
  have k1Impl : ∀ b q j β, T.matrixInProof_16 j b → map V.subtype β = τ b → χ ⟨b, q⟩ = .monomial j (map (IsLocalRing.residue V) β) := fun b q j β d e =>
    Polynomial.ext fun i => by
      rw [Polynomial.coeff_monomial, polynomialEqMvPolynomial _ i (if j = i then β else 0) (by rw [gamEqMonomial d, Polynomial.coeff_monomial]; split_ifs <;> simp [e])]
      split_ifs <;> simp
  let ψ := χ.comp (Subring.inclusion (m.topBound le))
  have k2Impl : ∀ a, ψ a = χ ⟨a.1, m.topBound le a.2⟩ := fun a => congrArg χ (subringIdentity_4 _ a)
  haveI := RingHom.ker_isPrime χ
  haveI := RingHom.ker_isPrime ψ
  haveI := h.adjoinMembership_2
  let φ := ((T.ev x : T.R →+* ℂ).comp (T.coeffEqSupport V ⊤).subtype).codRestrict V fun a => m.vMembership c.1 _ (m.addBound_15 V a.2)
  have tendstoGtAtTop : ∀ a : V, IsLocalRing.residue V a = 0 ↔ V.valuation a.1 < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have q := matrixInProof_17 e (m.aevalIdentity_2 V ⊤) (RingHom.ker ψ) (h.submoduleLeW hp _ (by
      rw [RingHom.mem_ker, map_natCast, ← map_natCast ((Polynomial.C.comp C).comp (IsLocalRing.residue V)), RingHom.comp_apply,
        (tendstoGtAtTop p).2 h.existsMvPolynomialTotalDegree.1, map_zero])) (fun z => by
      rw [fEqRange_4 a.1, map_sum] at v
      exact (Valuation.map_sum_lt _ one_ne_zero fun j _ => ty.1 _ ▸ (mvPolynomialInProof _).1 ((k2Impl a).symm.trans z) j 0).ne v) fun P z => by
    rw [P.as_sum, map_sum]
    refine sum_mem fun d _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    have := (tendstoGtAtTop _).1 (injectiveEval_2 ((IsLocalRing.residue V).comp φ) (fun b => IsLocalRing.residue V ⟨_, c.1 (I b)⟩)
      (mt (tendstoGtAtTop _).1 (valuationEqOne_133 h c u).not_lt) (ψ.comp _) (by
        rintro ⟨_, a, q, rfl⟩
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, subringIdentity_4, k2Impl, k1Impl _ _ 0 (C (φ ⟨_, a, q, rfl⟩)) (matrixAlgebraMap a) (by
          rw [map_C, AlgHom.commutes]; exact congrArg C ((T.ev x).commutes a)), map_C]; rfl)
      (by rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', k2Impl, k1Impl _ _ 1 (C ⟨_, c.1 (I 0)⟩) (m.z1Impl _) (by rw [map_C, ty.2.1]; rfl), map_C])
      (fun b => by
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', k2Impl, k1Impl _ _ 1 (C ⟨_, c.1 (I b.succ)⟩ + .X b) (m.z1Impl _) (by
          rw [map_add, map_C, map_X, ty.2.2 b]; rfl), map_add, map_C, map_X]) z d)
    generalize P.coeff d = y at this
    obtain ⟨_, a, q, rfl⟩ := y
    exact Ideal.mul_mem_right _ _ (aMemAevalIdentity ((congrArg V.valuation ((T.ev x).commutes a)).symm.trans_lt this) _ rfl)
  obtain ⟨w, o⟩ := valuationMembership_4 (RingHom.ker χ)
  exact ⟨w, fun a => (o ⟨_, m.topBound le a.2⟩).imp_right (·.trans (by rw [← q, RingHom.mem_ker, RingHom.mem_ker, k2Impl])),
    fun b t => (o ⟨b, t⟩).2.trans (mvPolynomialInProof _)⟩
theorem integrableGtPowBound (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (hp : p.Prime) (l : m.subringInProof A) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (integrableGt : ∀ f ∈ m.B V A, subringInProof_21 V (τ f)) : m.Et V A := by
  obtain ⟨w, g1, g2⟩ := valuationIffSubring_2 h c u ty hp l.le integrableGt
  obtain ⟨v, hvImpl⟩ := subringMemValuation V τ
  have powBoundInProof_77 := fun b (t : b ∈ m.B V A) j => hvImpl _ (integrableGt _ (gamMembership t j))
  replace g2 : ∀ b ∈ m.B V A, w.valuation (T.ι b) < 1 ↔ ∀ j, v.valuation (T.ι ((T.gam b).coeff j)) < 1 := fun b t =>
    (g2 b t).trans (forall_congr' fun j => (powBoundInProof_77 b t j).2.symm)
  have matrixIdentity_5 : ∀ {a b}, v.valuation a < 1 → b ∈ v → v.valuation (a * b) < 1 := fun i j => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left zero_le i ((v.valuation_le_one_iff _).2 j))
  suffices key : ∀ g ∈ m.Γ, (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A by
    refine h.letIHaveI_3 hp l fun g a w' u' i => ?_
    letI := vanishingIdealIff V l.le
    obtain ⟨G, _, _, _, _, _, _, κ, injectiveIdentity, -, -, smImpl⟩ := l.overSpec fun _ => h.fderivIdentity
    obtain ⟨q, _, e⟩ := g1.cenImpl A
    obtain ⟨q', _, e'⟩ := u'.cenImpl A
    obtain ⟨t, k⟩ := transitionMapImpl (G := G) (A := m.A V ⊤) q' q fun a z =>
      (letIInProof_26 l.le).2 ((e _).2 ((g1 a).2.2 ((u' a).2.1 ((e' _).1 ((letIInProof_26 l.le).1 z)))))
    obtain ⟨t, rfl⟩ := injectiveIdentity t
    have := key (t * g * t.1⁻¹) (mul_mem (mul_mem t.2 a) (inv_mem t.2)) fun b o => by
      have o' := l.adjoinLeSubmodule V (inv_mem t.2) o
      have := (e _).1 (k ⟨_, sub_mem (l.adjoinLeSubmodule V a o') o'⟩ ((e' _).2 (i _ o')))
      rw [smImpl] at this
      replace this : w.valuation (T.ι (T.ρ t (T.ρ g (T.ρ t.1⁻¹ b) - T.ρ t.1⁻¹ b))) < 1 := this
      rwa [map_sub (T.ρ t), fIdentity_3, ← mulIdentity_26, ← mulIdentity_26] at this
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using l.idealEqLog.conj_mem' ⟨_, l.le this⟩ this t
  intro g a i
  replace i : ∀ b ∈ m.B V A, v.valuation (T.ι (T.ρ g b - b)) < 1 := fun b t => by
    rw [fEqRange_4 (T.ρ g b - b), map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => (g2 _ (sub_mem (l.adjoinLeSubmodule V a t) t)).1 (i b t) j
  have hom : ∀ j, ∀ b ∈ T.aevalEqU A, T.matrixInProof_16 j b → T.ι b ∈ v → T.ι (T.ρ g b) ∈ v → v.valuation (T.ι (T.ρ g b - b)) < 1 := fun j b t d o o' => by
    have logMax_2 : T.ι b / T.ι 1 ∈ w := by
      rw [map_one, div_one]
      by_contra n
      obtain ⟨s, s1, y, y1Impl, e, q⟩ := h.detLog l.le g1 (subgroupRingAut A).one_mem t (fun z => n (by simp [z])) (by
        simpa using (w.mem_or_inv_mem _).resolve_left n)
      obtain rfl : s = y * b := (mul_one s).symm.trans q
      have y2 := (g2 y y1Impl).1 (not_not.1 fun z => n (by
        rw [map_mul, map_mul, (valuationIffCoeff w (g1.int (m.valuationBound_12.1 y1Impl).2)).2 z, one_mul] at e
        exact (w.valuation_le_one_iff _).1 e.le))
      refine ((g2 _ s1).2 fun n => ?_).ne e
      rw [map_mul, gamEqMonomial d, Polynomial.coeff_mul, map_sum]
      refine Valuation.map_sum_lt _ one_ne_zero fun z _ => ?_
      rw [map_mul, Polynomial.coeff_monomial]
      exact matrixIdentity_5 (y2 _) (by split_ifs; exacts [o, by simp])
    obtain ⟨s, s1, y, y1Impl, e, q⟩ := h.detLog l.le g1 t (subgroupRingAut A).one_mem one_ne_zero logMax_2
    obtain ⟨n, z⟩ := not_forall.1 (mt (g2 s s1).2 e.not_lt)
    have q' := congrArg (fun y => (T.gam y).coeff (n + j)) q
    simp only [mul_one, map_mul, gamEqMonomial d, Polynomial.coeff_mul_monomial] at q'
    have := Valuation.map_sub_lt _ (i _ (gamMembership y1Impl (n + j))) (matrixIdentity_5 (i _ (gamMembership s1 n)) o')
    rwa [← q', ← map_mul, ← map_sub, map_mul (T.ρ g), show ∀ a a' b b' : T.R, a' * b' - a * b - (a' - a) * b' = a * (b' - b) from
      fun _ _ _ _ => by ring, map_mul, map_mul, (valuationIffCoeff v (powBoundInProof_77 s s1 n).1).2 z, one_mul] at this
  have z0 : (⟨_, r (I 0)⟩ : AlgebraicNumbersImpl) ≠ 0 := fun z => by simpa [show T.ev x _ = 0 from congrArg Subtype.val z] using valuationEqOne_133 h c u
  have valuationSubringValuation := fun i t (k : t ∈ A) => m.fMembership_2 i t (l.le k)
  have eq := bijectiveKer auImpl hp h.existsMvPolynomialTotalDegree.1 (τ.comp (subgroupRingAut A).val) ((τ.comp (T.ρ g).toAlgHom).comp (subgroupRingAut A).val) (fun b =>
    ⟨⟨_, valuationSubringValuation (I b.succ)⟩ - algebraMap AlgebraicNumbersImpl _ ⟨_, r (I b.succ)⟩, by
      simp only [map_sub, AlgHom.commutes]
      exact ⟨sub_eq_of_eq_add' (ty.2.2 b), sub_eq_of_eq_add' ((congrArg τ (m.fMembership_2 _ g a)).trans (ty.2.2 b))⟩⟩)
    (fun b => ⟨isAlgebraicMatrix_2 h c u ty r _, isAlgebraicMatrix_2 h c u ty r _⟩) fun ⟨b, t⟩ o o' => by
      replace o : subringInProof_21 V (τ b) := o
      replace o' : subringInProof_21 V (τ (T.ρ g b)) := o'
      let z := (⟨_, r (I 0)⟩ : AlgebraicNumbersImpl)⁻¹ • m.z (I 0)
      let b' := ∑ j ∈ Finset.range ((T.gam b).natDegree + 1), (T.gam b).coeff j * z ^ ((T.gam b).natDegree - j)
      have e : ∀ t ∈ m.Γ, τ (T.ρ t b') = τ (T.ρ t b) := fun t k => by
        have : τ (T.ρ t z) = 1 := by
          rw [map_smul, map_smul, m.fMembership_2 _ t k, inv_smul_eq_iff₀ z0, ty.2.1, Algebra.smul_def, mul_one]; rfl
        conv_rhs => rw [fEqRange_4 b]
        simp only [b', map_sum, map_mul, map_pow, this, one_pow, mul_one]
      have e1 : τ b' = τ b := by simpa using e 1 (one_mem _)
      rw [← e1] at o
      rw [← e g a] at o'
      change subringInProof_5 V (τ (T.ρ g b) - τ b)
      rw [← e1, ← e g a, ← map_sub]
      refine (hvImpl _ fun d => by rw [map_sub, map_sub]; exact sub_mem (o' d) (o d)).2.1 (hom (T.gam b).natDegree b' ((subgroupRingAut A).sum_mem fun j _ =>
        mul_mem (gamMembership_2 t j) (pow_mem ((subgroupRingAut A).smul_mem (valuationSubringValuation _) _) _)) (fun s y => ?_) (hvImpl _ o).1 (hvImpl _ o').1)
      simp only [b', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j q => ?_
      have := totalDegreeLeC (matrixGam b j) (diagonalIdentity (f := z) (j := 1) (fun s y => by simp [z, renameEqAeval]) ((T.gam b).natDegree - j)) s y
      rwa [one_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 q))] at this
  refine A.inv_mem_iff.1 (m.valuationBoundTransEq (x := x) l.op l.le (inv_mem a) fun f t => ?_)
  obtain ⟨n, q⟩ := h.powMembership_10 hp t
  have : τ (T.ρ g (p ^ n * f)) = τ (p ^ n * f) := eq ⟨_, (m.valuationBound_12.1 q).1⟩ (integrableGt _ q) (integrableGt _ (l.adjoinLeSubmodule V a q))
  have := (ty.1 _).symm.trans ((congrArg constantCoeff this).trans (ty.1 _))
  rw [smulInvSmulMulIdentityEq] at this
  simpa [hp.ne_zero] using this
omit h c u ty
theorem appIdentity_4 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) : SubgroupPrimeCondition := fun _ _ _ _ _ _ _ hp _ h _ o le n k => k.elim (h.powDvdIdeal hp ⟨o, le, n⟩)
  fun ⟨_, _, _, c, r, u, ty, integrableGt⟩ => integrableGtPowBound h c u ty auImpl hp ⟨o, le, n⟩ r integrableGt

end PureShimura.MBImpl
