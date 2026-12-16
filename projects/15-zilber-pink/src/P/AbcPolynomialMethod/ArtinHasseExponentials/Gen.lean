module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepExpand
public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepRestrictSupportEqSpan

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {A : Type} [CommRing A] [Algebra K A] {T : idealMvPowerSeries A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : idealMvPowerSeries K dep →ₐ[K] A := aeval fun β => ν β.1.1 (evalEqZero_8 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem genIdentity_19 (β : elimInr dep) : gen dep K ν (X β) = ν β.1.1 (evalEqZero_8 β).1.2 := by
  rw [gen, aeval_X]

omit [Fintype ι] in
theorem submoduleSubsetSpanMem_4 (h : DepConstantCoeffDepData p T) : (1 : A) ∈ submoduleInProof_113 p K T 0 := by
  rw [← h.zero]
  exact Submodule.subset_span ⟨0, depEqZero, rfl⟩

theorem powMembership_48 (h : DepConstantCoeffDepData p T) {x : A} {w : ι → ℕ} (hx : x ∈ submoduleInProof_113 p K T w) (s : ℕ) :
    x ^ s ∈ submoduleInProof_113 p K T (s • w) := by
  induction s with
  | zero => rw [pow_zero, zero_smul]; exact submoduleSubsetSpanMem_4 h
  | succ s ih => simpa only [pow_succ, succ_nsmul] using h.mulMemIteratedPreimage K ih hx

theorem genMembership_4 (h : DepConstantCoeffDepData p T) (hν : ∀ l i, ν l i ∈ submoduleInProof_113 p K T (Pi.single l (p ^ i)))
    (a : ProjectiveVarietiesCondition dep) : gen dep K ν (monomial a 1) ∈ submoduleInProof_113 p K T (mapDomainInProof p a) := by
  induction a using Finsupp.induction with
  | zero => simpa only [mapDomainEqZero, monomial_zero', map_one] using submoduleSubsetSpanMem_4 h
  | single_add v s a _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, genIdentity_19, mapDomainIdentity_3, mapDomainEqSingle, mul_comm _ s,
      ← smul_eq_mul s, Pi.single_smul]
    exact h.mulMemIteratedPreimage K (powMembership_48 h (hν _ _) s) ih

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A :=
  (restrictSupport K {a : ProjectiveVarietiesCondition dep | mapDomainInProof p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem genMemDep (a : ProjectiveVarietiesCondition dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (mapDomainInProof p a) :=
  Submodule.mem_map_of_mem ((monomial_mem_restrictSupport K).2 (Or.inl rfl))

omit [Fact p.Prime] [Fintype ι] in
theorem depMembership_30 : (1 : A) ∈ hom p dep K ν 0 := by
  simpa only [mapDomainEqZero, monomial_zero', map_one] using
    genMemDep (p := p) (K := K) (ν := ν) (0 : ProjectiveVarietiesCondition dep)

omit [Fact p.Prime] [Fintype ι] in
theorem mulMemDep_13 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w)
    (hy : y ∈ hom p dep K ν w') : x * y ∈ hom p dep K ν (w + w') := by
  rcases hx with ⟨Q, hQ, rfl⟩
  rcases hy with ⟨R, hR, rfl⟩
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := supportEqAdd ha
  exact (mapDomainIdentity_3 b b').trans (congrArg₂ (· + ·) (hQ hb) (hR hb'))

omit [Fact p.Prime] [Fintype ι] in
theorem powMemDep_8 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  rcases lt_or_ge i (dep l) with hi | hi
  · obtain ⟨v, hvImpl⟩ : ∃ v : elimInr dep, v.1 = (l, i) := ⟨⟨(l, i), hi⟩, rfl⟩
    have := genMemDep (p := p) (K := K) (ν := ν) (Finsupp.single (evalEqZero_8 v) s)
    rw [mapDomainEqSingle, vIdentity_10, ← X_pow_eq_monomial, map_pow, genIdentity_19, vIdentity_10] at this
    rwa [show (evalEqZero_8 v).1.1 = l from congrArg Prod.fst hvImpl,
      show v.1.2 = i from congrArg Prod.snd hvImpl] at this
  · cases s with
    | zero => simpa using depMembership_30
    | succ s => simp [hν l i hi]

variable (p K ν) in
def IsLocalRingIdealCondition (P : idealMvPowerSeries A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (mapDomainEqDegree p I)

omit [Fact p.Prime] [Fintype ι] in
theorem depInProof_34 : IsLocalRingIdealCondition p K ν (1 : idealMvPowerSeries A dep) := fun I => by
  rcases eq_or_ne I 0 with rfl | hI
  · simpa [depEqZero] using depMembership_30
  · simp [coeff_one, Ne.symm hI]

omit [Fact p.Prime] [Fintype ι] in
theorem IsLocalRingIdealCondition.mul {P R : idealMvPowerSeries A dep} (hP : IsLocalRingIdealCondition p K ν P) (hR : IsLocalRingIdealCondition p K ν R) :
    IsLocalRingIdealCondition p K ν (P * R) := fun I => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  have := mulMemDep_13 (hP q.1) (hR q.2)
  rwa [← addIdentity_15, Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at this

theorem depInProof_45 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    IsLocalRingIdealCondition p K ν (cardEqAlgebraMap p dep c l i (ν l i)) := fun I => by
  rcases eq_or_ne ((cardEqAlgebraMap p dep c l i (ν l i)).coeff I) 0 with hI | hI
  · simp only [hI, Submodule.zero_mem]
  obtain ⟨s, z, hs, hz⟩ := singleIdentity_34 c hp l i _ I hI
  simpa only [hs, hz, ← nsmul_eq_mul] using nsmul_mem (powMemDep_8 hν l i s) z

theorem prodMemRange (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    IsLocalRingIdealCondition p K ν (∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i)) := by
  refine Finset.prod_induction _ (IsLocalRingIdealCondition p K ν) (fun _ _ => IsLocalRingIdealCondition.mul) depInProof_34 fun l _ => ?_
  exact Finset.prod_induction _ _ (fun _ _ => IsLocalRingIdealCondition.mul) depInProof_34 fun i _ => depInProof_45 hp hν l i

theorem oneIdentity_81 (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) :
    rangeCoeff_3 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 (pow_pos hp n)) fun i _ hi => by rw [zero_pow hi, mul_zero]]
  simp [hc]

omit [Fact p.Prime] in
theorem prodCongrMemRangeEq {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S}
    (h : ∀ k < n, ξ.coeff k = η.coeff k) (x : S) : rangeCoeff_3 c n ξ x = rangeCoeff_3 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem wittVectorFrobenius_3 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S)
    (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i generalizing ξ with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, WittVector.coeff_frobenius_charP, ← pow_mul, pow_succ']

omit [Fintype ι] [DecidableEq ι] in
theorem depIdentity_59 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (wittVector_2 p A z) (cardEqAlgebraMap p dep c l i x) = rangeCoeff_3 c (dep l) (wittVector_2 p A z l) x := by
  have hfix (k : ℕ) : (wittVector_2 p A z l).coeff k ^ p ^ i = (wittVector_2 p A z l).coeff k := by
    rw [← wittVectorFrobenius_3, show (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (wittVector_2 p A z l)
      = wittVector_2 p A z l from Function.iterate_fixed (map_intCast _ _) i]
  have hC : (ev A dep (wittVector_2 p A z) : idealMvPowerSeries A dep →+* A) (C x) = x := (ev A dep (wittVector_2 p A z)).commutes x
  refine (rangeCoeffIdentity c _ (ev A dep (wittVector_2 p A z) : idealMvPowerSeries A dep →+* A) _ _).trans ?_
  rw [hC]
  refine prodCongrMemRangeEq (fun k hk => ?_) x
  have hX : (ev A dep (wittVector_2 p A z) : idealMvPowerSeries A dep →+* A) (X ⟨(l, k), hk⟩) = (wittVector_2 p A z l).coeff k :=
    depEqCoeff _ _
  rw [WittVector.map_coeff, Pt.valuationBound_3, wittVectorFrobenius_3, map_pow, aevalIdentity, WittVector.coeff_mk,
    dite_eq_left hk, hX, hfix]

omit [DecidableEq ι] in
theorem depEqRange {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1)
    {M : ℕ} (hM : ∀ l, dep l ≤ M) :
    ∏ β : elimInr dep, g β.1.1 (evalEqZero_8 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  calc ∏ β : elimInr dep, g β.1.1 (evalEqZero_8 β).1.2 = ∏ β : elimInr dep, g β.1.1 β.1.2 :=
        Fintype.prod_equiv (Function.Involutive.toPerm evalEqZero_8 vIdentity_10) _ _ fun _ => rfl
    _ = ∏ v ∈ (Finset.univ ×ˢ Finset.range M).filter (fun v : ι × ℕ => v.2 < dep v.1), g v.1 v.2 :=
        (Finset.prod_subtype (F := (inferInstance : Fintype (elimInr dep))) _
          (fun v => by simpa using fun h => h.trans_le (hM v.1)) fun v : ι × ℕ => g v.1 v.2).symm
    _ = ∏ l, ∏ i ∈ Finset.range M, g l i := by
        rw [Finset.prod_filter_of_ne (f := fun v : ι × ℕ => g v.1 v.2)
          fun v _ hvImpl => not_le.1 fun h => hvImpl (hg _ _ h), Finset.prod_product']

omit [DecidableEq ι] in
theorem genEqDep [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) (z : ι → ℤ) : gen dep K ν (depInProof_23 p dep c K z) =
      ev A dep (wittVector_2 p A z) (∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i)) := by
  nontriviality A
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, depIdentity_59]
  refine Eq.trans ?_ (depEqRange (fun l i => rangeCoeff_3 c (dep l) (wittVector_2 p A z l) (ν l i))
    (fun l i hi => by rw [hν l i hi, oneIdentity_81 hc]) hM)
  rw [depInProof_23, map_prod]
  refine Finset.prod_congr rfl fun β _ => (rangeCoeffIdentity c _ (gen dep K ν : idealMvPowerSeries K dep →+* A) _ _).trans ?_
  have hptImpl := congrFun (Pt.wittVectorIdentity_4 (p := p) (gen dep K ν : idealMvPowerSeries K dep →+* A) z) β.1.1
  rw [RingHom.coe_coe, genIdentity_19]
  exact congrArg (fun ξ => rangeCoeff_3 c (dep β.1.1) ξ (ν β.1.1 (evalEqZero_8 β).1.2)) hptImpl

omit [DecidableEq ι] in
theorem constantCoeffEqOne (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (depInProof_23 p dep c K z) = 1 := by
  simp only [depInProof_23, map_prod, rangeCoeffIdentity, constantCoeff_X, oneIdentity_81 hc, Finset.prod_const_one]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
