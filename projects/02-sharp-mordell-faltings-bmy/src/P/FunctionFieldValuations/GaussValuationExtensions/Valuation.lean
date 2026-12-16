import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations.InvMulLeOneOfLeToSubringTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module

section General
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem isIntegralInProof_168 {B : Type} [CommRing B] [Algebra B L] {x : L} {p : L[X]} (m : p.Monic)
    (e : p.eval x = 0) (c : ∀ n, p.coeff n ∈ Set.range (algebraMap B L)) : IsIntegral B x := by
  have : Nontrivial B := (algebraMap B L).domain_nontrivial
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap B L) p).2 c) m
  exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem isIntegralInProof_98 {A B : Type} [CommRing A] [Algebra A L] [CommRing B] [Algebra B L]
    (h : ∀ a, algebraMap A L a ∈ Set.range (algebraMap B L)) {x : L} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, m, e⟩ := hx
  exact isIntegralInProof_168 (m.map (algebraMap A L)) (by rwa [eval_map]) fun n => by rw [coeff_map]; exact h _

theorem xMemU_4 {C : Subring L} {U : ValuationSubring L} (h : C ≤ U.toSubring) {x : L} (hx : IsIntegral C x) :
    x ∈ U := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegralInProof_98 (B := U) (fun a => ⟨⟨a.1, h a.2⟩, rfl⟩) hx)
  exact y.2

theorem aevalMemGen {R : Subring K} {p : K[X]} (c : ∀ n, p.coeff n ∈ R) : aeval f p ∈ gen R {f} := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (algebraMapMemGen (c i)) (Subring.pow_mem _ (genMembership (Set.mem_singleton f)) _)

theorem subringIffIsIntegral_2 [Algebra K[X] L] (e : ∀ q, algebraMap K[X] L q = aeval f q) {x : L} :
    x ∈ subringInProof_23 (⊤ : Subring K) f ↔ IsIntegral K[X] x := by
  have : gen (⊤ : Subring K) {f} ≤ (algebraMap K[X] L).range :=
    genBound.2 ⟨fun a _ => ⟨C a, by rw [e, aeval_C]⟩, fun a ha => ⟨X, by rw [e, aeval_X]; exact ha.symm⟩⟩
  exact ⟨isIntegralInProof_98 fun a => this a.2,
    isIntegralInProof_98 fun q => ⟨⟨_, aevalMemGen (p := q) fun _ => trivial⟩, (e q).symm⟩⟩

theorem xMemSubring_4 {x : L} (hx : x ∈ subringInProof_23 W.toSubring f) : x ∈ subringInProof_23 (⊤ : Subring K) f :=
  isIntegralInProof_98 (fun a => ⟨⟨a.1, genBound_2 le_top subset_rfl a.2⟩, rfl⟩) (subringIffIsIntegral.1 hx)

theorem xMembership_51 {x : L} (hx : x ∈ subringInProof_23 W.toSubring f) : ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V := fun V hV =>
  xMemU_4 (genBound.2 ⟨fun a ha => (V.above a).2 ha, Set.singleton_subset_iff.2 hV.1⟩) (subringIffIsIntegral.1 hx)

theorem coeffEqOne_20 (W : ValuationSubring K) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, (∀ i, (C c * p).coeff i ∈ W) ∧ ∃ i, (C c * p).coeff i = 1 := by
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => W.valuation (p.coeff i)) (by simpa using hp)
  have j0Impl : p.coeff j ≠ 0 := mem_support_iff.1 hj
  refine ⟨(p.coeff j)⁻¹, fun i => ?_, j, by simp [j0Impl]⟩
  by_cases hi : i ∈ p.support
  · rw [← W.valuation_le_one_iff, coeff_C_mul, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hm i hi) zero_le
  · rw [coeff_C_mul, notMem_support_iff.1 hi, mul_zero]; exact W.zero_mem

variable (W f) in
structure valuationInProof (R : ValuationSubring K⟮f⟯) : Prop where
  ex : ∃ V ∈ isReducedCompleteOrthogonal W f, HermiteCondition R V.V
  int : ∀ x, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) → IsIntegral R x

end General

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} {f : L}

theorem boundBound_2 (h : BasicContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (f : L) : isReducedCompleteOrthogonal W f⁻¹ = isReducedCompleteOrthogonal W f := by
  have : ∀ x : L, isReducedCompleteOrthogonal W x ⊆ isReducedCompleteOrthogonal W x⁻¹ := fun x V hV => by
    have b := ((h.basic K L W hW).2.2.1 V).2.2.1
    have t := (b x).1 hV
    have x0 : V.polynomialIdentity x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
    refine (b _).2 ?_
    rw [V.redIdentity_2 (V.polynomialIdentityIffValuation_2.1 x0)]
    exact fun c => t (IsAlgebraic.inv_iff.1 c)
  exact (by simpa using this f⁻¹ : isReducedCompleteOrthogonal W f⁻¹ ⊆ isReducedCompleteOrthogonal W f).antisymm (this f)

theorem normLeRep (f : L) : ∀ x, x ∈ subringInProof_23 (⊤ : Subring K) f ↔ ∀ Q : valuationSubringInProof K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 := fun x => by
  refine ⟨fun hx Q hQ => xMemU_4 (U := Q.1.valuationSubring)
    (genBound.2 ⟨fun a _ => ?_, Set.singleton_subset_iff.2 hQ⟩) (subringIffIsIntegral.1 hx), fun hx => ?_⟩
  · change Q.1 _ ≤ 1
    rcases eq_or_ne a 0 with rfl | a0
    · simp
    · exact (Q.2.2 a a0).le
  · have := iInf_valuationSubring_superset (s := algebraMap K L '' (⊤ : Subring K) ∪ {f})
    refine this.le (Subring.mem_iInf.2 fun O => ?_)
    rcases eq_or_ne O.1 ⊤ with e | e
    · rw [e]; trivial
    · obtain ⟨P, hP⟩ := coeffIdentity_11 (k := K) O.1 e fun a => O.2 (.inl ⟨a, trivial, rfl⟩)
      exact (hP x).2 (hx P ((hP f).1 (O.2 (.inr rfl))))

theorem valuationEqOne_188 (h : BasicContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {V : OrderEmbOfFinCondition L W} (hV : V ∈ isReducedCompleteOrthogonal W f) (p : K[X])
    (c : ∀ n, p.coeff n ∈ W) {i : ℕ} (hi : p.coeff i = 1) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨-, b, -, b'⟩ := (h.basic K L W hW).2.2.1 V
  obtain ⟨t, b'⟩ := b' f hV
  refine ((V.V.valuation_le_one_iff _).2 ((b' p).2 c)).antisymm ?_
  obtain ⟨a, ha⟩ := b (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => t ⟨p, fun z => by simp [z] at hi, e⟩
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := (V.V.valuation_le_one_iff _).2 ((V.above _).2 ((b' _).1 h1 i))
  rw [coeff_C_mul, hi, mul_one, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

variable {R : ValuationSubring K⟮f⟯}

theorem coeffMemW_4 (h : BasicContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : valuationInProof W f R) {p : K[X]} {a : K⟮f⟯}
    (ha : a ∈ R) (e : algebraMap K⟮f⟯ L a = aeval f p) : ∀ n, p.coeff n ∈ W := by
  obtain ⟨V, hV, hR⟩ := g.ex
  exact ((((h.basic K L W hW).2.2.1 V).2.2.2 f hV).2 p).1 (e ▸ (hR a).2 ha)

theorem subringIff_18 (h : BasicContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : valuationInProof W f R) :
    ∀ x, x ∈ subringInProof_23 W.toSubring f ↔ x ∈ subringInProof_23 (⊤ : Subring K) f ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V := fun x => by
  refine ⟨fun hx => ⟨xMemSubring_4 hx, xMembership_51 hx⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨_, _, _, _, e⟩ := algebraMapEqAeval_3 hf
  have i1Impl := (subringIffIsIntegral_2 e).1 h1
  have i2Impl := g.int x h2
  have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ i1Impl
  have e2 := minpoly.isIntegrallyClosed_eq_field_fractions' K⟮f⟯ i2Impl
  refine isIntegralInProof_168 ((minpoly.monic (i1Impl.tower_top (A := K⟮f⟯))).map (algebraMap K⟮f⟯ L))
    (by rw [eval_map_algebraMap, minpoly.aeval]) fun n => ?_
  have c1 : algebraMap K⟮f⟯ L ((minpoly K⟮f⟯ x).coeff n) = aeval f ((minpoly K[X] x).coeff n) := by
    rw [e1, coeff_map, ← IsScalarTower.algebraMap_apply, e]
  have c2 : (minpoly K⟮f⟯ x).coeff n ∈ R := by rw [e2, coeff_map]; exact ((minpoly R x).coeff n).2
  rw [coeff_map, c1]
  exact ⟨⟨_, aevalMemGen (R := W.toSubring) (coeffMemW_4 h hW g c2 c1)⟩, rfl⟩

theorem coeffMemW_2 (h : BasicContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : valuationInProof W f R) :
    ∀ x ∈ subringInProof_23 W.toSubring f, ∃ p, TraceAevalCondition f x p ∧ ∀ n, p.coeff n ∈ W := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := algebraMapEqAeval_3 hf
  have := finiteDimensionalInProof hf
  have i1Impl := Algebra.isIntegral_trace (L := K⟮f⟯) ((subringIffIsIntegral_2 e).1 (xMemSubring_4 hx))
  have i2Impl := Algebra.isIntegral_trace (L := K⟮f⟯) (g.int x (xMembership_51 hx))
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 i1Impl
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 i2Impl
  have c : algebraMap K⟮f⟯ L (Algebra.trace K⟮f⟯ L x) = aeval f p := by
    rw [← hp, ← IsScalarTower.algebraMap_apply, e]
  exact ⟨p, c, coeffMemW_4 h hW g (ha ▸ a.2) c⟩

theorem valuationMemSubring (h : BasicContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f) (g : valuationInProof W f R) :
    ∀ x, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation (aeval f p) = 1) ∧
      aeval f p * x ∈ subringInProof_23 W.toSubring f := fun x hx => by
  obtain ⟨_, _, _, _, e⟩ := algebraMapEqAeval_3 hf
  have := finiteDimensionalInProof hf
  obtain ⟨q, q0, hq⟩ := ((IsFractionRing.isAlgebraic_iff K[X] K⟮f⟯ L).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨c, hc, i, hi⟩ := coeffEqOne_20 W q0
  have v := fun V (hV : V ∈ isReducedCompleteOrthogonal W f) => valuationEqOne_188 h hW hV _ hc hi
  refine ⟨C c * q, v, (subringIff_18 h hW hf g _).2 ⟨(subringIffIsIntegral_2 e).2 ?_, fun V hV =>
    mul_mem ((V.V.valuation_le_one_iff _).1 (v V hV).le) (hx V hV)⟩⟩
  rw [← e, ← Algebra.smul_def, mul_smul]
  exact hq.smul _

end Arithmetic.FunctionFieldValuations.InvMulLeOneOfLeToSubringTheory
