import Mathlib
import P.EllipticTranscendence.PeriodLattices.Hyp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z.CoeCoeRingHomEqOnOfDerivEqTheory

open Filter Polynomial Set Topology

noncomputable section

theorem dualNumberEqG {β : Type} (g : DualNumberInProof β) : ∃ f : ℕ → β, (f : DualNumberInProof β) = g :=
  Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩

theorem dualNumberIff_2 {β : Type} [Zero β] (f : ℕ → β) :
    (f : DualNumberInProof β) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := by
  show (f : DualNumberInProof β) = ((0 : ℕ → β) : DualNumberInProof β) ↔ _
  exact Filter.Germ.coe_eq

theorem dualNumber_23 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    dualNumber_9 f (g : DualNumberInProof A) = ((fun m => f (g m) : ℕ → B) : DualNumberInProof B) := rfl

theorem ofFunInProof_8 : UnlikelyIntersections.Z.InjectiveDualNumberCondition := UnlikelyIntersections.Z.dualNumberInjective

theorem isAlgClosedOfExistsRoot_2 : UnlikelyIntersections.Z.IsAlgClosedDualNumberCondition := by
  intro C _ _
  refine IsAlgClosed.of_exists_root _ fun p hmonImpl hirr => ?_
  have hd0Impl : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  choose rep hrep using fun g : DualNumberInProof C => dualNumberEqG g
  let q : ℕ → C[X] := fun m =>
    X ^ p.natDegree + ∑ i : Fin p.natDegree, Polynomial.C (rep (p.coeff i) m) * X ^ (i : ℕ)
  have hPolynomialIntegral : ∀ m, (q m).degree ≠ 0 := by
    intro m
    have h1 : (q m).degree = (p.natDegree : WithBot ℕ) := by
      simp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _),
        Polynomial.degree_X_pow]
    rw [h1]
    exact_mod_cast hd0Impl.ne'
  choose r hr using fun m => IsAlgClosed.exists_root (q m) (hPolynomialIntegral m)
  have hfunImpl : (r ^ p.natDegree + ∑ i : Fin p.natDegree, rep (p.coeff i) * r ^ (i : ℕ) : ℕ → C) = 0 := by
    funext m
    have := hr m
    simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
    simpa [Finset.sum_apply] using this
  have hg := congrArg (Filter.Germ.coeRingHom hyp) hfunImpl
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, Filter.Germ.coe_coeRingHom] at hg
  simp only [hrep] at hg
  refine ⟨(r : DualNumberInProof C), ?_⟩
  conv_lhs => rw [hmonImpl.as_sum]
  rw [Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact hg

theorem dualNumberFilter_5 : UnlikelyIntersections.Z.DerivationAlgebraMapCondition := by
  intro C F _ _ _ D hD f hf
  obtain ⟨g, rfl⟩ := dualNumberEqG f
  classical
  have logHeightLeFinrank : ∀ᶠ m in hyp, D (g m) = 0 := by
    have : ((D ∘ g : ℕ → F) : DualNumberInProof F) = 0 := by rw [← Filter.Germ.map_coe]; exact hf
    exact (dualNumberIff_2 _).1 this
  refine ⟨((fun m => if h : D (g m) = 0 then Classical.choose (hD _ h) else 0 : ℕ → C) : DualNumberInProof C), ?_⟩
  rw [dualNumber_23]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [logHeightLeFinrank] with m hm
  simp only [dif_pos hm]
  exact Classical.choose_spec (hD _ hm)

theorem letIDualNumber_4 : UnlikelyIntersections.Z.DerivationLetICondition := by
  intro C F _ _ _ D
  letI : Algebra (DualNumberInProof C) (DualNumberInProof F) := (dualNumber_9 (algebraMap C F)).toAlgebra
  refine ⟨{ toFun := Filter.Germ.map D
            map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
              congrArg Filter.Germ.ofFun (funext fun m => D.map_add (u m) (v m))
            map_smul' := fun c u => Filter.Germ.inductionOn₂ c u fun c u =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (algebraMap C F (c m) * u m) = c m • D (u m)
                rw [Algebra.smul_def, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul])
            map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D.map_one_eq_zero)
            leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun a b =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (a m * b m) = a m * D (b m) + b m * D (a m)
                rw [D.leibniz, smul_eq_mul, smul_eq_mul]) }, fun f => rfl⟩

theorem mvPolynomialIff_28 {R σ : Type} [CommSemiring R] (S : Finset (σ →₀ ℕ))
    (a : (σ →₀ ℕ) → R) :
    (∑ s ∈ S, MvPolynomial.monomial s (a s)) = 0 ↔ ∀ s ∈ S, a s = 0 := by
  classical
  constructor
  · intro h s hs
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff s) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hs] using this
  · intro h
    exact Finset.sum_eq_zero fun s hs => by rw [h s hs, map_zero]

theorem mvPolynomialEqFilter_2 {C F σ : Type} [Field C] [Field F] [Algebra C F] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F) :
    MvPolynomial.eval₂ (dualNumber_9 (algebraMap C F)) (fun i => (Filter.Germ.ofFun (fun m => y m i) : DualNumberInProof F))
      (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : DualNumberInProof C)) =
    Filter.Germ.ofFun (fun m =>
      MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m))) := by
  have hfunImpl : (fun m => MvPolynomial.eval₂ (algebraMap C F) (y m)
      (∑ s ∈ S, MvPolynomial.monomial s (c s m))) =
      ∑ s ∈ S, (fun m => algebraMap C F (c s m)) * s.prod (fun n e => (fun m => y m n) ^ e) := by
    funext m
    simp [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.sum_apply, Finsupp.prod,
      Finset.prod_apply]
  rw [hfunImpl]
  show _ = Filter.Germ.coeRingHom hyp _
  simp only [map_sum, map_mul, map_finsuppProd, map_pow, Filter.Germ.coe_coeRingHom,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, dualNumber_23]

theorem filterEventuallyAllFinset : UnlikelyIntersections.Z.MvPolynomialMonomialCondition := by
  intro C F _ _ _ σ _ S c y
  constructor
  · rw [Ne, mvPolynomialIff_28]
    simp only [dualNumberIff_2]
    rw [← Filter.eventually_all_finset, ← (Filter.hyperfilter ℕ).eventually_not]
    simp only [Ne, mvPolynomialIff_28]
  · rw [mvPolynomialEqFilter_2, dualNumberIff_2]

theorem notExistsFilter : UnlikelyIntersections.Z.OfFunCondition_4 := by
  intro β _ f
  by_contra h
  have h1 := not_exists.1 h
  have h2 : ∀ b : β, ∀ᶠ m in hyp, f m ≠ b := fun b => (Filter.hyperfilter ℕ).eventually_not.2 (h1 b)
  have h3 : ∀ᶠ m in hyp, ∀ b : β, f m ≠ b := Filter.eventually_all.2 h2
  obtain ⟨m, hm⟩ := h3.exists
  exact hm (f m) rfl

theorem analyticOnNhdIdentity_5 {f : IooCarrier → ℂ} :
    f ∈ subringInProof_2 ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : IooCarrier, f t = F t := Iff.rfl

def mulMemOfReal : IooCarrier := ⟨1 / 2, by norm_num, by norm_num⟩

theorem valueNeZero_615 (f : subringInProof_2) : f ≠ 0 ↔ ∃ t : IooCarrier, (f : IooCarrier → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem valueNeZero_585 {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, hFtImpl⟩ := h
    exact hFtImpl (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem valueNeZero_519 {f : subringInProof_2} (hf : f ≠ 0) {F : ℝ → ℂ} (hFMemIntermediateField : ∀ t : IooCarrier, (f : IooCarrier → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (valueNeZero_615 f).1 hf
  exact ⟨t, t.2, by rwa [← hFMemIntermediateField]⟩

theorem letINontrivial : UnlikelyIntersections.Z.IsDomainSubringCondition_2 := by
  letI : Nontrivial subringInProof_2 := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : subringInProof_2 => (f : IooCarrier → ℂ) mulMemOfReal) h
      simp at this⟩⟩
  letI : NoZeroDivisors subringInProof_2 := ⟨fun {f g} hfg => by
      by_contra hNeInProof
      push Not at hNeInProof
      obtain ⟨F, hF, hFMemIntermediateField⟩ := analyticOnNhdIdentity_5.1 f.2
      obtain ⟨G, hG, hDerivativeIdentity_2⟩ := analyticOnNhdIdentity_5.1 g.2
      have e1 := valueNeZero_585 hF (valueNeZero_519 hNeInProof.1 hFMemIntermediateField) mulMemOfReal.2
      have e2 := valueNeZero_585 hG (valueNeZero_519 hNeInProof.2 hDerivativeIdentity_2) mulMemOfReal.2
      have e3Impl : ∀ᶠ z in 𝓝[≠] (mulMemOfReal : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds mulMemOfReal.2)
      obtain ⟨z, hz1Impl, hz2, hz3⟩ := (e1.and (e2.and e3Impl)).exists
      have := congrArg (fun h : subringInProof_2 => (h : IooCarrier → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, hFMemIntermediateField, hDerivativeIdentity_2, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [hz1Impl h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem hFIoo : UnlikelyIntersections.Z.SubringIooCarrierCondition := by
  intro f hf hNeInProof
  obtain ⟨F, hF, hFMemIntermediateField⟩ := analyticOnNhdIdentity_5.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext fun t => by rw [hFMemIntermediateField]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have hZImpl : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (valueNeZero_585 hF hF' hx.1).mono fun z hz hzZ => hz hzZ.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← hFMemIntermediateField]; exact ht⟩

theorem haveIIsDomain_2 : UnlikelyIntersections.Z.SubringIooCarrierCondition_2 := by
  haveI : IsDomain subringInProof_2 := letINontrivial
  rintro f ⟨s, t, hst⟩ ⟨p, hp0, hpf⟩
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots] at hpf
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, Polynomial.aeval_X] at hpf
  rcases mul_eq_zero.1 hpf with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 ((map_eq_zero_iff _ (algebraMap ℂ subringInProof_2).injective).1 h))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have hfaImpl : f = algebraMap ℂ subringInProof_2 a := sub_eq_zero.1 ha
    apply hst
    rw [hfaImpl]
    simp

section ArithmeticSubmoduleMatrixCondition

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def algebraMapInProof_66 (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem algebraMapNeZero_35 {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem algebraMapIdentity_307 (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    algebraMapInProof_66 K d a b = algebraMapInProof_66 K d a' b' := by
  have hB := algebraMapNeZero_35 (K := K) hb
  have hB' := algebraMapNeZero_35 (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold algebraMapInProof_66
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def algebraMapIsLocalization_2 (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  algebraMapInProof_66 K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem algebraMapIdentity_454 (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : algebraMapIsLocalization_2 K d u = algebraMapInProof_66 K d a b :=
  algebraMapIdentity_307 d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem algebraMapIdentity_423 (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = algebraMapInProof_66 K d a b := by
  refine ⟨{ toFun := algebraMapIsLocalization_2 K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => algebraMapIdentity_454 d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hvImpl⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebraMapNeZero_35 (K := K) hb
    have hB' := algebraMapNeZero_35 (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← hvImpl]; ring
    show algebraMapIsLocalization_2 K d (u + v) = algebraMapIsLocalization_2 K d u + algebraMapIsLocalization_2 K d v
    rw [algebraMapIdentity_454 d (mul_ne_zero hb hb') huv, algebraMapIdentity_454 d hb hu, algebraMapIdentity_454 d hb' hvImpl]
    unfold algebraMapInProof_66
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := algebraMapNeZero_35 (K := K) hb
    have hruImpl : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show algebraMapIsLocalization_2 K d (r • u) = (RingHom.id R r) • algebraMapIsLocalization_2 K d u
    rw [algebraMapIdentity_454 d hb hruImpl, algebraMapIdentity_454 d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold algebraMapInProof_66
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show algebraMapIsLocalization_2 K d 1 = 0
    rw [algebraMapIdentity_454 d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [algebraMapInProof_66]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hvImpl⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebraMapNeZero_35 (K := K) hb
    have hB' := algebraMapNeZero_35 (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← hvImpl]; ring
    show algebraMapIsLocalization_2 K d (u * v) = u • algebraMapIsLocalization_2 K d v + v • algebraMapIsLocalization_2 K d u
    rw [algebraMapIdentity_454 d (mul_ne_zero hb hb') huv, algebraMapIdentity_454 d hb hu, algebraMapIdentity_454 d hb' hvImpl,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' hvImpl]
    unfold algebraMapInProof_66
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show algebraMapIsLocalization_2 K d _ = _
    rw [algebraMapIdentity_454 d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [algebraMapInProof_66]

end ArithmeticSubmoduleMatrixCondition

theorem filterUpwardsIsOpenIooEq {f : IooCarrier → ℂ} {F : ℝ → ℂ} (hFMemIntermediateField : ∀ t : IooCarrier, f t = F t) (t : IooCarrier) :
    ioo f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [ioo, dif_pos hx]
  exact hFMemIntermediateField ⟨x, hx⟩

theorem derivIdentity_4 {f : IooCarrier → ℂ} {F : ℝ → ℂ} (hFMemIntermediateField : ∀ t : IooCarrier, f t = F t) (t : IooCarrier) :
    vandermondeGtDet f t = deriv F t := (filterUpwardsIsOpenIooEq hFMemIntermediateField t).deriv_eq

theorem derivDerivIdentityMem {f : IooCarrier → ℂ} (hf : f ∈ subringInProof_2) : vandermondeGtDet f ∈ subringInProof_2 := by
  obtain ⟨F, hF, hFMemIntermediateField⟩ := analyticOnNhdIdentity_5.1 hf
  exact analyticOnNhdIdentity_5.2 ⟨deriv F, hF.deriv, derivIdentity_4 hFMemIntermediateField⟩

def derivationInProof_11 : Derivation ℂ subringInProof_2 subringInProof_2 where
  toFun f := ⟨vandermondeGtDet f, derivDerivIdentityMem f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, hFMemIntermediateField⟩ := analyticOnNhdIdentity_5.1 f.2
    obtain ⟨G, hG, hDerivativeIdentity_2⟩ := analyticOnNhdIdentity_5.1 g.2
    have hfg : ∀ t : IooCarrier, ((f + g : subringInProof_2) : IooCarrier → ℂ) t = (F + G) t := fun t => by simp [hFMemIntermediateField, hDerivativeIdentity_2]
    apply Subtype.ext
    funext t
    show vandermondeGtDet ((f + g : subringInProof_2) : IooCarrier → ℂ) t = vandermondeGtDet f t + vandermondeGtDet g t
    rw [derivIdentity_4 hfg, derivIdentity_4 hFMemIntermediateField, derivIdentity_4 hDerivativeIdentity_2,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, hFMemIntermediateField⟩ := analyticOnNhdIdentity_5.1 f.2
    have hcf : ∀ t : IooCarrier, ((c • f : subringInProof_2) : IooCarrier → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [hFMemIntermediateField]
    apply Subtype.ext
    funext t
    show vandermondeGtDet ((c • f : subringInProof_2) : IooCarrier → ℂ) t = c * vandermondeGtDet f t
    rw [derivIdentity_4 (F := fun x => c * F x) hcf, derivIdentity_4 hFMemIntermediateField, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : IooCarrier, ((1 : subringInProof_2) : IooCarrier → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show vandermondeGtDet ((1 : subringInProof_2) : IooCarrier → ℂ) t = 0
    rw [derivIdentity_4 (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, hFMemIntermediateField⟩ := analyticOnNhdIdentity_5.1 f.2
    obtain ⟨G, hG, hDerivativeIdentity_2⟩ := analyticOnNhdIdentity_5.1 g.2
    have hfg : ∀ t : IooCarrier, ((f * g : subringInProof_2) : IooCarrier → ℂ) t = (F * G) t := fun t => by simp [hFMemIntermediateField, hDerivativeIdentity_2]
    apply Subtype.ext
    funext t
    show vandermondeGtDet ((f * g : subringInProof_2) : IooCarrier → ℂ) t = (f : IooCarrier → ℂ) t * vandermondeGtDet g t + (g : IooCarrier → ℂ) t * vandermondeGtDet f t
    rw [derivIdentity_4 hfg, derivIdentity_4 hFMemIntermediateField, derivIdentity_4 hDerivativeIdentity_2,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, hFMemIntermediateField, hDerivativeIdentity_2]
    ring

theorem derivationInProof_118 (f : subringInProof_2) : ((derivationInProof_11 f : subringInProof_2) : IooCarrier → ℂ) = vandermondeGtDet f := rfl

theorem iooEqMul {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (hG0Impl : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, ht0Impl, hSubgroupDistinct⟩ := hG0Impl
  have logHeightLeFinrank : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds ht0Impl).and ((hG t0 ht0Impl).continuousAt.eventually_ne hSubgroupDistinct)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 logHeightLeFinrank
  have heq : EqOn (F / G) (fun _ => F t0 / G t0) (Metric.ball t0 ε) := by
    apply IsOpen.eqOn_of_deriv_eq Metric.isOpen_ball (convex_ball t0 ε).isPreconnected
    · intro t ht
      exact ((hF t (hball t ht).1).differentiableAt.div (hG t (hball t ht).1).differentiableAt
        (hball t ht).2).differentiableWithinAt
    · exact differentiableOn_const _
    · intro t ht
      obtain ⟨h1, h2⟩ := hball t ht
      have hd := ((hF t h1).differentiableAt.hasDerivAt).div ((hG t h1).differentiableAt.hasDerivAt) h2
      rw [hd.deriv, deriv_const, hW t h1, sub_self, zero_div]
    · exact Metric.mem_ball_self hε
    · rfl
  have hH : AnalyticOnNhd ℝ (fun t => F t - F t0 / G t0 * G t) (Ioo 0 1) :=
    hF.sub (analyticOnNhd_const.mul hG)
  have hz : (fun t => F t - F t0 / G t0 * G t) =ᶠ[𝓝 t0] 0 := by
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have h1 := heq ht
    have h2 := (hball t ht).2
    simp only [Pi.div_apply] at h1
    rw [div_eq_iff h2] at h1
    simp [← h1]
  refine ⟨F t0 / G t0, fun t ht => ?_⟩
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo ht0Impl hz ht
  simpa [sub_eq_zero] using this

theorem fractionRingDerivation : UnlikelyIntersections.Z.IsDomainSubringCondition := by
  intro inst
  obtain ⟨D, hD1, hD2Impl⟩ := algebraMapIdentity_423 (R := ℂ) (A := subringInProof_2) (K := FractionRing subringInProof_2) derivationInProof_11
  refine ⟨D, fun f => ⟨derivationInProof_11 f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors subringInProof_2) u
  have hb : (b : subringInProof_2) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := algebraMapNeZero_35 (K := FractionRing subringInProof_2) hb
  rw [hD2Impl u a b hb hab] at hu
  have hw : derivationInProof_11 a * (b : subringInProof_2) = a * derivationInProof_11 b := by
    unfold algebraMapInProof_66 at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective subringInProof_2 (FractionRing subringInProof_2) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', haAImpl⟩ := analyticOnNhdIdentity_5.1 a.2
  obtain ⟨B', hB', hStepEqLeISup⟩ := analyticOnNhdIdentity_5.1 (b : subringInProof_2).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : subringInProof_2 => (g : IooCarrier → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, derivationInProof_118] at this
    rwa [derivIdentity_4 haAImpl, derivIdentity_4 hStepEqLeISup, haAImpl, hStepEqLeISup] at this
  obtain ⟨c, hc⟩ := iooEqMul hA' hB' (valueNeZero_519 hb hStepEqLeISup) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ subringInProof_2 c * (b : subringInProof_2) := by
    apply Subtype.ext
    funext t
    simp [haAImpl, hStepEqLeISup, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end UnlikelyIntersections.Z.CoeCoeRingHomEqOnOfDerivEqTheory
