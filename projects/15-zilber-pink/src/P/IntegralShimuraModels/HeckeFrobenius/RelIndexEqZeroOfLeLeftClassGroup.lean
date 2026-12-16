import P.IntegralShimuraModels.HeckeFrobenius.NsmulAddMonoidHomRelIndex

set_option autoImplicit false
noncomputable section
namespace PureShimura.SubmoduleMatrixCondition_3
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {x y ζ : F} {l : ℕ}
theorem valuationEqOne_9 (h : v (x - 1) < 1) : v x = 1 := (v.map_eq_of_sub_lt (by rwa [map_one])).trans v.map_one
theorem valuationLtIsAlgebraic (h : v y ≤ 1) (l : ℕ) : v (∑ j ∈ Finset.range l, y ^ j - l) ≤ v (y - 1) := by
  rw [show ∑ j ∈ Finset.range l, y ^ j - l = ∑ j ∈ Finset.range l, (y ^ j - 1) by simp]
  refine v.map_sum_le fun j _ => ?_
  rw [← geom_sum_mul, map_mul]
  exact mul_le_of_le_one_left' (v.map_sum_le fun i _ => by rw [map_pow]; exact pow_le_one' h i)
theorem oneIdentity_26 (z : l ≠ 0) (h : v (y ^ l) = 1) : v y = 1 := (pow_eq_one_iff_of_nonneg zero_le' z).1 (by rwa [← map_pow])
theorem evalIff_4 (z : l ≠ 0) (h : ζ ^ l = 1) (n : ζ ≠ 1) : v l ≤ v (ζ - 1) := by
  have := valuationLtIsAlgebraic v (oneIdentity_26 v z (by rw [h, map_one])).le l
  rwa [(mul_eq_zero.1 ((geom_sum_mul ζ l).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 n), zero_sub, v.map_neg] at this
theorem submoduleLeOne_2 (l : ℕ) : v l ≤ 1 := by simpa using v.map_sum_le (s := Finset.range l) (f := fun _ => 1) fun _ _ => v.map_one.le
theorem rtImpl (h : IsPrimitiveRoot ζ l) (z : 0 < l) (a : v (x ^ l - 1) < v l ^ l) :
    ∃ i < l, v (x - ζ ^ i) < v l ∧ v l * v (x - ζ ^ i) = v (x ^ l - 1) := by
  have e := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod h z (one_pow l))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at e
  obtain ⟨i, m, b⟩ : ∃ i ∈ Finset.range l, v (x - ζ ^ i) < v l := by_contra fun n => a.not_ge (by
    rw [e, map_prod]
    exact ((Finset.prod_const _).trans (by rw [Finset.card_range])).ge.trans
      (Finset.prod_le_prod' fun i m => not_lt.1 fun b => n ⟨i, m, b⟩))
  have p : (ζ ^ i) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have u := oneIdentity_26 v z.ne' (by rw [p, map_one])
  have c : v (x / ζ ^ i - 1) = v (x - ζ ^ i) := by rw [div_sub_one (v.ne_zero_iff.1 (u.trans_ne one_ne_zero)), map_div₀, u, div_one]
  refine ⟨i, Finset.mem_range.1 m, b, ?_⟩
  rw [← c, ← v.map_eq_of_sub_lt ((valuationLtIsAlgebraic v (valuationEqOne_9 v (c.trans_lt (b.trans_le (submoduleLeOne_2 v l)))).le l).trans_lt (c.trans_lt b)), ← map_mul,
    geom_sum_mul, div_pow, p, div_one]
end

abbrev subalgebraInProof_8 (F : Type) [Field F] := Additive Fˣ
section
variable {F : Type} [Field F] (x y : subalgebraInProof_8 F)
def u : F := x.toMul.1
def mk (a : F) (h : a ≠ 0) : subalgebraInProof_8 F := .ofMul (Units.mk0 a h)
theorem valueNeZero_17 : u x ≠ 0 := x.toMul.ne_zero
theorem addEqMul_3 : u (x + y) = u x * u y := rfl
theorem subIdentity_70 : u (x - y) = u x / u y := Units.val_div_eq_div_val _ _
theorem powIdentity_52 (n : ℕ) : u (n • x) = u x ^ n := Units.val_pow_eq_pow_val _ _
theorem xEqY_21 {x y : subalgebraInProof_8 F} (h : u x = u y) : x = y := Units.ext h
end
variable (F : Type) [Field F] [NumberField F]
abbrev valuationSubringInProof := HeightOneSpectrum (𝓞 F)
abbrev Dv := valuationSubringInProof F →₀ ℤ
variable {F} {x y : subalgebraInProof_8 F} {v : valuationSubringInProof F} {R S : Set (valuationSubringInProof F)} {k l : ℕ}
abbrev polynomialMvPolynomial_3 (v : valuationSubringInProof F) := v.valuation F
abbrev j0Impl : 𝓞 F →+* F := algebraMap _ _
theorem valueNeZero_50 {a : F} (h : a ≠ 0) : polynomialMvPolynomial_3 v a ≠ 0 := (Valuation.ne_zero_iff _).2 h
def valuationIdentity (v : valuationSubringInProof F) : subalgebraInProof_8 F →+ ℤ := .mk' (fun x => -log (polynomialMvPolynomial_3 v (u x))) fun x y => by
  rw [addEqMul_3, map_mul, log_mul (valueNeZero_50 (valueNeZero_17 x)) (valueNeZero_50 (valueNeZero_17 y)), neg_add]
theorem aevalEqC : polynomialMvPolynomial_3 v (u x) = exp (-valuationIdentity v x) := ((congrArg exp (neg_neg _)).trans (exp_log (valueNeZero_50 (valueNeZero_17 x)))).symm
theorem valuationIdentityEqToFinset {n : ℤ} : valuationIdentity v x = n ↔ polynomialMvPolynomial_3 v (u x) = exp (-n) := by rw [aevalEqC, exp_inj, neg_inj]
theorem mvPolynomialDistinct_4 : valuationIdentity v x = 0 ↔ polynomialMvPolynomial_3 v (u x) = 1 := valuationIdentityEqToFinset
theorem expBound_6 (k : ℕ) : exp (-(k : ℤ)) ≤ 1 := exp_le_exp.2 (show -(k : ℤ) ≤ 0 by omega)
theorem idealInProof_6 (a : 𝓞 F) : polynomialMvPolynomial_3 v (j0Impl a) ≤ 1 := valuation_le_one v a
theorem zModMatrix {a : 𝓞 F} : polynomialMvPolynomial_3 v (j0Impl a) ≤ exp (-(k : ℤ)) ↔ a ∈ v.asIdeal ^ k :=
  (iff_of_eq (congrArg (· ≤ _) (valuation_of_algebraMap v a))).trans (intValuation_le_pow_iff_mem v a k)
theorem subIffIdeal {a b : 𝓞 F} : polynomialMvPolynomial_3 v (j0Impl a - j0Impl b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq, ← map_sub]; exact valuation_lt_one_iff_mem v _
def V (R : Set (valuationSubringInProof F)) (k : ℕ) : AddSubgroup (subalgebraInProof_8 F) where
  carrier := {x | ∀ v ∈ R, polynomialMvPolynomial_3 v (u x - 1) < exp (-(k : ℤ))}
  zero_mem' v _ := (congrArg (polynomialMvPolynomial_3 v) (sub_self 1)).trans_lt ((map_zero _).trans_lt exp_pos)
  add_mem' {x y} a b v h := by
    rw [addEqMul_3, show u x * u y - 1 = (u x - 1) * u y + (u y - 1) by ring]
    exact Valuation.map_add_lt _ (by rw [map_mul, valuationEqOne_9 _ ((b v h).trans_le (expBound_6 k)), mul_one]; exact a v h) (b v h)
  neg_mem' {x} a v h := by
    rw [← zero_sub, subIdentity_70, div_sub_one (valueNeZero_17 x), map_div₀, valuationEqOne_9 _ ((a v h).trans_le (expBound_6 k)), div_one, Valuation.map_sub_swap]
    exact a v h
def U (R : Set (valuationSubringInProof F)) : AddSubgroup (subalgebraInProof_8 F) where
  carrier := {x | ∀ v ∈ R, valuationIdentity v x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' a b v h := by rw [map_add, a v h, b v h, add_zero]
  neg_mem' a v h := by rw [map_neg, a v h, neg_zero]
theorem transLeExpBoundLe : V R k ≤ U R := fun _ a v h => mvPolynomialDistinct_4.2 (valuationEqOne_9 _ ((a v h).trans_le (expBound_6 k)))
theorem transLeExpLeExpLe (a : R ⊆ S) (b : k ≤ l) : V S l ≤ V R k := fun _ c v h => (c v (a h)).trans_le (exp_le_exp.2 (by omega))
theorem VsImpl : x - y ∈ V R k ↔ ∀ v ∈ R, polynomialMvPolynomial_3 v (u x - u y) < exp (-(k : ℤ)) * polynomialMvPolynomial_3 v (u y) := forall₂_congr fun v _ => by
  rw [subIdentity_70, div_sub_one (valueNeZero_17 y), map_div₀, div_lt_iff₀ (zero_lt_iff.2 (valueNeZero_50 (valueNeZero_17 y)))]
theorem mvPolynomialEqZero (f : R.Finite) {γ : valuationSubringInProof F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) : ∃ k : ℕ, ∀ v ∈ R, exp (-(k : ℤ)) ≤ γ v :=
  (((Filter.eventually_all_finite f).2 fun v _ => (exists_exp_neg_natCast_lt (z v)).elim fun n e =>
    (Filter.eventually_ge_atTop n).mono fun _ a => le_trans (exp_le_exp.2 (by omega)) e.le : ∀ᶠ k : ℕ in Filter.atTop, _)).exists

theorem eNNRealIdentity (f : R.Finite) {t : valuationSubringInProof F → F} (h : ∀ v ∈ R, polynomialMvPolynomial_3 v (t v) ≤ 1) {γ : valuationSubringInProof F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) :
    ∃ a, ∀ v ∈ R, polynomialMvPolynomial_3 v (j0Impl a - t v) < γ v := by
  have := f.to_subtype
  choose a ha using fun v : R => exists_valuation_sub_lt_of_integer v.1 (h v v.2) (Units.mk0 _ (z v))
  choose n hn using fun v => exists_exp_neg_natCast_lt (z v)
  obtain ⟨r, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun v : R => v.1.asIdeal ^ n v)
    (fun v w e => isCoprime_pow_of_ne _ _ (Subtype.coe_ne_coe.2 e) _ _) a
  refine ⟨r, fun v m => ?_⟩
  rw [← sub_add_sub_cancel _ (j0Impl (a ⟨v, m⟩)), ← map_sub]
  exact Valuation.map_add_lt _ ((zModMatrix.2 (e ⟨v, m⟩)).trans_lt (hn v)) (ha ⟨v, m⟩)
theorem subMembership_26 (f : R.Finite) (y : valuationSubringInProof F → subalgebraInProof_8 F) (k : ℕ) : ∃ x, ∀ v ∈ R, x - y v ∈ V {v} k := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) f.toFinset fun v => u (y v)
  have z : j0Impl d.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  obtain ⟨a, h⟩ := eNNRealIdentity f (t := fun v => j0Impl d.1 * u (y v)) (fun v m => (e v (f.mem_toFinset.2 m)).elim fun r q =>
    (congrArg (polynomialMvPolynomial_3 v) (q.trans (Algebra.smul_def _ _)).symm).trans_le (idealInProof_6 r)) (γ := fun v => exp (-(k : ℤ)) * polynomialMvPolynomial_3 v (j0Impl d.1 * u (y v)))
    fun v => mul_ne_zero exp_ne_zero (valueNeZero_50 (mul_ne_zero z (valueNeZero_17 _)))
  by_cases n : j0Impl a = 0
  · exact ⟨0, fun v m => absurd (h v m) (by rw [n, zero_sub, Valuation.map_neg]; exact (mul_le_of_le_one_left' (expBound_6 k)).not_gt)⟩
  refine ⟨mk _ n - mk _ z, fun v m => ?_⟩
  rw [sub_sub]
  exact VsImpl.2 fun _ q => q ▸ h v m
theorem xMembership_10 (f : R.Finite) (n : valuationSubringInProof F → ℤ) (k : ℕ) : ∃ x, ∀ v ∈ R, valuationIdentity v x = n v ∧ (n v = 0 → x ∈ V {v} k) := by
  choose π e using fun v : valuationSubringInProof F => valuation_exists_uniformizer F v
  have z := fun v => (Valuation.ne_zero_iff _).1 ((e v).trans_ne exp_ne_zero)
  refine (subMembership_26 f (fun v => n v • mk _ (z v)) k).imp fun x h v m => ⟨?_, fun q => by simpa only [q, zero_smul, sub_zero] using h v m⟩
  have := transLeExpBoundLe (h v m) v rfl
  rwa [map_sub, map_zsmul, (valuationIdentityEqToFinset (x := mk _ (z v)) (n := 1)).2 (e v), smul_eq_mul, mul_one, sub_eq_zero] at this

def morMatrixGt (a : 𝓞 F) (h : a ≠ 0) : subalgebraInProof_8 F := mk (j0Impl a) (RingOfIntegers.coe_ne_zero_iff.2 h)
theorem mvPolynomialEqEval (x : subalgebraInProof_8 F) : ∃ a p b q, x = morMatrixGt a p - morMatrixGt b q := by
  obtain ⟨a, b, q, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (u x)
  exact ⟨a, fun z => valueNeZero_17 x (by rw [← e, z, map_zero, zero_div]), b, nonZeroDivisors.ne_zero q, xEqY_21 ((subIdentity_70 _ _).trans e).symm⟩
def derivationAddSubmonoid (I : Ideal (𝓞 F)) : Dv F := .ofSupportFinite (fun v => FractionalIdeal.count F v I) (FractionalIdeal.finite_factors _)
theorem mulEqAdd_31 {I J : Ideal (𝓞 F)} (a : I ≠ 0) (b : J ≠ 0) : derivationAddSubmonoid (I * J) = derivationAddSubmonoid I + derivationAddSubmonoid J := Finsupp.ext fun v =>
  (congrArg _ (FractionalIdeal.coeIdeal_mul I J)).trans (FractionalIdeal.count_mul F v
    (FractionalIdeal.coeIdeal_ne_zero.2 a) (FractionalIdeal.coeIdeal_ne_zero.2 b))
theorem asIdealEqSingle (v : valuationSubringInProof F) (n : ℕ) : derivationAddSubmonoid (v.asIdeal ^ n) = .single v n := Finsupp.ext fun w => by
  change FractionalIdeal.count F w _ = _
  rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_maximal, Finsupp.single_apply, mul_boole]
theorem valuationIdentityEqSpan {a : 𝓞 F} (h : a ≠ 0) (v : valuationSubringInProof F) : valuationIdentity v (morMatrixGt a h) = derivationAddSubmonoid (.span {a}) v := valuationIdentityEqToFinset.2 ((valuation_of_algebraMap v a).trans
  ((intValuation_if_neg v h).trans (congrArg (exp <| -·) (FractionalIdeal.count_coe F v (by simpa using h)).symm)))
def natDegreeBound : subalgebraInProof_8 F →+ Dv F := .mk' (fun x => .ofSupportFinite (valuationIdentity · x) (by
  obtain ⟨a, p, b, q, rfl⟩ := mvPolynomialEqEval x
  simp only [map_sub, valuationIdentityEqSpan]
  exact (derivationAddSubmonoid (.span {a}) - derivationAddSubmonoid (.span {b})).hasFiniteSupport)) fun x y => Finsupp.ext fun v => map_add (valuationIdentity v) x y
theorem valuationIdentityIdentity_18 : natDegreeBound x v = valuationIdentity v x := rfl
theorem spanIdentity_95 {a : 𝓞 F} (h : a ≠ 0) : natDegreeBound (morMatrixGt a h) = derivationAddSubmonoid (.span {a}) := Finsupp.ext (valuationIdentityEqSpan h)
theorem gen {H : AddSubgroup (Dv F)} {d : Dv F} (h : ∀ v, d v ≠ 0 → .single v 1 ∈ H) : d ∈ H := by
  rw [← d.sum_single]
  exact sum_mem fun v m => by rw [← Finsupp.smul_single_one]; exact zsmul_mem (h v (Finsupp.mem_support_iff.1 m)) _
variable (F) in
theorem subMemSubmodule : ∃ h : ℕ, h ≠ 0 ∧ ∀ d : Dv F, ∃ x, natDegreeBound x = h • d := by
  obtain ⟨h, z, p⟩ : ∃ h : ℕ, h ≠ 0 ∧ ∀ c : ClassGroup (𝓞 F), c ^ h = 1 := ⟨_, Nat.card_pos.ne', fun _ => pow_card_eq_one'⟩
  refine ⟨h, z, fun d => gen (H := natDegreeBound.range.comap (nsmulAddMonoidHom h)) fun v _ => ?_⟩
  have m := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem m h)).1 (by
    rw [← p (ClassGroup.mk0 ⟨_, m⟩), ← map_pow]; exact congrArg _ (Subtype.ext rfl))
  refine ⟨morMatrixGt a fun z => pow_ne_zero h v.ne_bot (by rw [e, z]; exact Submodule.span_zero_singleton _), ?_⟩
  rw [spanIdentity_95, Ideal.span, ← e, asIdealEqSingle, nsmulAddMonoidHom_apply, Finsupp.smul_single, nsmul_one]
variable (F) in
theorem toAddSubgroupAddMonoidHom : ∃ S : Set (valuationSubringInProof F), S.Finite ∧ ∀ d : Dv F, ∃ x, ∀ v ∉ S, valuationIdentity v x = d v := by
  let c := fun v : valuationSubringInProof F => ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  refine ⟨_, Set.finite_range (Set.rangeSplitting c), fun d => gen (H :=
    { carrier := {d | ∃ x, ∀ v ∉ Set.range (Set.rangeSplitting c), valuationIdentity v x = d v}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, fun v m => by rw [map_add, a v m, b v m]; rfl⟩
      neg_mem' := fun ⟨x, a⟩ => ⟨-x, fun v m => by rw [map_neg, a v m]; rfl⟩ }) fun v _ => ?_⟩
  obtain ⟨a, b, p, q, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 (Set.apply_rangeSplitting c ⟨_, v, rfl⟩)
  refine ⟨morMatrixGt a p - morMatrixGt b q, fun w m => ?_⟩
  have k := fun v : valuationSubringInProof F => (congrArg derivationAddSubmonoid (pow_one v.asIdeal).symm).trans (asIdealEqSingle v 1)
  have := congrArg (derivationAddSubmonoid · w) e
  simp only [mulEqAdd_31 (mt Ideal.span_singleton_eq_bot.1 p) (ne_bot _), mulEqAdd_31 (mt Ideal.span_singleton_eq_bot.1 q) (ne_bot _), k,
    Finsupp.add_apply, Finsupp.single_eq_of_ne' fun z => m ⟨_, z⟩, add_zero, Nat.cast_one] at this
  rw [map_sub, valuationIdentityEqSpan, valuationIdentityEqSpan, this, add_sub_cancel_left]
variable (F) in
theorem univIsTotallyComplex : Module.Finite ℤ (U (F := F) .univ) ∧ (IsTotallyComplex F → 2 * (finrank ℤ (U (F := F) .univ) + 1) = finrank ℚ F) := by
  let f : Additive (𝓞 F)ˣ →+ subalgebraInProof_8 F := (Units.map (j0Impl (F := F)).toMonoidHom).toAdditive
  have e : Additive (𝓞 F)ˣ ≃ₗ[ℤ] f.range := (AddMonoidHom.ofInjective (f := f) (Units.map_injective RingOfIntegers.coe_injective)).toIntLinearEquiv
  rw [show U .univ = f.range from le_antisymm (fun x h => by
    obtain ⟨a, p⟩ := mem_integers_of_valuation_le_one F (u x) fun v => (mvPolynomialDistinct_4.1 (h v trivial)).le
    obtain ⟨b, q⟩ := mem_integers_of_valuation_le_one F (u (-x)) fun v => (mvPolynomialDistinct_4.1 (neg_mem h v trivial)).le
    exact ⟨.ofMul (Units.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by
      rw [map_mul, p, q, ← addEqMul_3, add_neg_cancel]; rfl))), xEqY_21 p⟩) (by
    rintro _ ⟨a, rfl⟩ v -
    exact mvPolynomialDistinct_4.2 ((valuation_eq_one_iff_notMem v).2 fun m => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m a.toMul.isUnit)))]
  refine ⟨.equiv e, fun h => ?_⟩
  rw [← e.finrank_eq, NumberField.Units.finrank_eq, IsTotallyComplex.finrank, NumberField.Units.rank, Nat.sub_add_cancel Fintype.card_pos,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
theorem insertDistinct (f : R.Finite) (k : ℕ) : (V R k).relIndex (U R) ≠ 0 := by
  have := f.to_subtype
  have := fun v : R => Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero (k + 1) v.1.ne_bot)
  choose a h using fun x : U R => eNNRealIdentity f (t := fun _ => u x.1) (fun v m => (mvPolynomialDistinct_4.1 (x.2 v m)).le) fun _ => exp_ne_zero (a := -(k : ℤ))
  refine (comapDistinct (fun x (v : R) => Ideal.Quotient.mk (v.1.asIdeal ^ (k + 1)) (a x)) fun x y e => VsImpl.2 fun v m => ?_).1
  rw [mvPolynomialDistinct_4.1 (y.2 v m), mul_one, show u x.1 - u y.1 = j0Impl (a x - a y) - (j0Impl (a x) - u x.1) + (j0Impl (a y) - u y.1) by rw [map_sub]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ ((zModMatrix.2 (Ideal.Quotient.eq.1 (congrFun e ⟨v, m⟩))).trans_lt
    (exp_lt_exp.2 (by omega))) (h x v m)) (h y v m)
theorem finrankEqCard_3 (f : S.Finite) : Module.Finite ℤ (U Sᶜ) ∧ finrank ℤ (U Sᶜ) = Nat.card S + finrank ℤ (U (F := F) .univ) ∧
    ∀ k, (U Sᶜ ⊔ V S k).index ≠ 0 ∧ finrank ℤ ↥(U Sᶜ ⊓ V S k) = finrank ℤ (U (F := F) .univ) := by
  have := f.fintype
  have := (univIsTotallyComplex F).1
  let o : subalgebraInProof_8 F →+ S → ℤ := AddMonoidHom.pi fun v => valuationIdentity v.1
  have k1Impl : o.ker = U S := AddSubgroup.ext fun x => funext_iff.trans Subtype.forall
  have k2Impl : U Sᶜ ⊓ U S = U .univ := AddSubgroup.ext fun x => ⟨fun a v _ => (em (v ∈ S)).elim (a.2 v) (a.1 v),
    fun a => ⟨fun v _ => a v trivial, fun v _ => a v trivial⟩⟩
  have e : (⊤ : AddSubgroup (S → ℤ)) ≃ₗ[ℤ] S → ℤ := AddSubgroup.topEquiv.toIntLinearEquiv
  have := Module.Finite.equiv e.symm
  have := (finrankBound_27 (le_top (a := (U Sᶜ).map o))).1
  have : Module.Finite ℤ ↥(U Sᶜ ⊓ o.ker) := by rwa [k1Impl, k2Impl]
  have := hHol (H := U Sᶜ) o
  have z : ((U Sᶜ).map o).relIndex ⊤ ≠ 0 := fun z => by
    obtain ⟨h, p, q⟩ := subMemSubmodule F
    refine pow_ne_zero _ p ((AddSubgroup.index_range_nsmul (S → ℤ) h).symm.trans ((AddSubgroup.relIndex_top_right _).symm.trans
      (AddSubgroup.relIndex_eq_zero_of_le_left ?_ z)))
    rintro _ ⟨d, rfl⟩
    obtain ⟨x, a⟩ := q (.ofSupportFinite (fun v => if m : v ∈ S then d ⟨v, m⟩ else 0) (f.subset fun v m => by_contra fun n => m (dif_neg n)))
    exact ⟨x, fun v m => (DFunLike.congr_fun a v).trans ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (dif_neg m))),
      funext fun v => (DFunLike.congr_fun a v.1).trans ((Finsupp.smul_apply _ _ _).trans (congrArg (h • ·) (a₂ := d v) (dif_pos v.2)))⟩
  refine ⟨this, by rw [← (kerRange (H := U Sᶜ) o).2, k1Impl, k2Impl, (finrankIdentity_28 le_top z).2, e.finrank_eq, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card], fun k => ⟨?_, ?_⟩⟩
  · rw [← AddSubgroup.relIndex_top_right, ilImpl o le_top, top_inf_eq, k1Impl]
    exact mul_ne_zero (fun a => z (AddSubgroup.relIndex_eq_zero_of_le_left (AddSubgroup.map_mono le_sup_left)
      (AddSubgroup.relIndex_eq_zero_of_le_right le_top a))) fun a => insertDistinct f k
        (AddSubgroup.relIndex_eq_zero_of_le_left (le_inf le_sup_right transLeExpBoundLe) a)
  · have le := (inf_le_inf_left (U Sᶜ) (transLeExpBoundLe (R := S) (k := k))).trans k2Impl.le
    have := (finrankBound_27 le).1
    refine (finrankIdentity_28 le fun a => insertDistinct f k (AddSubgroup.relIndex_eq_zero_of_le_right (k2Impl.ge.trans inf_le_right) ?_)).2
    rw [← AddSubgroup.inf_relIndex_right]
    exact AddSubgroup.relIndex_eq_zero_of_le_left (le_inf (inf_le_right.trans (k2Impl.ge.trans inf_le_left)) inf_le_left) a
theorem subIffAsIdeal (v : valuationSubringInProof F) : ∃ g ∈ U {v}, (∀ x ∈ U {v}, ∃ m : ℕ, x - m • g ∈ V {v} 0) ∧
    ∀ m : ℕ, m • g ∈ V {v} 0 ↔ v.asIdeal.absNorm - 1 ∣ m := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨γ, h⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.asIdeal)ˣ)
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective γ.1
  have n : a ∉ v.asIdeal := fun m => γ.ne_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have z : a ≠ 0 := fun z => n (z ▸ zero_mem _)
  have g : morMatrixGt a z ∈ U {v} := fun _ q => q ▸ mvPolynomialDistinct_4.2 ((valuation_eq_one_iff_notMem v).2 n)
  have p : ∀ m : ℕ, u (m • morMatrixGt a z) = j0Impl (a ^ m) := fun m => (powIdentity_52 _ _).trans (map_pow j0Impl a m).symm
  refine ⟨_, g, fun x q => ?_, fun m => ?_⟩
  · have q := mvPolynomialDistinct_4.1 (q v rfl)
    obtain ⟨b, r⟩ := exists_valuation_sub_lt_of_integer v q.le 1
    obtain ⟨m, s⟩ := h (Units.mk0 (Ideal.Quotient.mk _ b) fun c => (valuation_eq_one_iff_notMem v).1
      (((polynomialMvPolynomial_3 v).map_eq_of_sub_lt (r.trans_eq q.symm)).trans q) (Ideal.Quotient.eq_zero_iff_mem.1 c))
    refine ⟨m, VsImpl.2 fun _ t => ?_⟩
    rw [t, mvPolynomialDistinct_4.1 (nsmul_mem g m v rfl), mul_one, p, ← sub_sub_sub_cancel_left _ _ (j0Impl b)]
    exact Valuation.map_sub_lt _ (subIffIdeal.2 (by rw [map_pow, e, ← Units.val_pow_eq_pow_val]; exact (congrArg Units.val s).symm)) r
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_units, ← orderOf_eq_card_of_forall_mem_powers h,
      orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, ← e, ← map_pow]
    exact forall_eq.trans ((iff_of_eq (by rw [p, map_one]; rfl)).trans (subIffIdeal (b := 1)))
theorem residueEqZero_2 (h : ∀ v ∈ R, polynomialMvPolynomial_3 v l = 1) (a : x ∈ V R 0) (k : ℕ) : ∃ c, x - l • c ∈ V R k := by
  induction k with
  | zero => exact ⟨0, by rwa [smul_zero, sub_zero]⟩
  | succ k ih =>
    obtain ⟨c, b⟩ := ih
    have e : ∀ v ∈ R, polynomialMvPolynomial_3 v (1 + (u (x - l • c) - 1) / l - 1) < exp (-(k : ℤ)) := fun v m => by
      rw [add_sub_cancel_left, map_div₀, h v m, div_one]; exact b v m
    have o := fun v m => valuationEqOne_9 _ ((e v m).trans_le (expBound_6 k))
    by_cases z : 1 + (u (x - l • c) - 1) / l = 0
    · exact ⟨0, fun v m => absurd (o v m) (by rw [z, map_zero]; exact zero_ne_one)⟩
    refine ⟨c + mk _ z, ?_⟩
    rw [smul_add, ← sub_sub]
    refine VsImpl.2 fun v m => ?_
    have analyticAtInProof := (Valuation.ne_zero_iff _).1 ((h v m).trans_ne one_ne_zero)
    rw [powIdentity_52, show u (mk _ z) = 1 + (u (x - l • c) - 1) / l from rfl, map_pow, o v m, one_pow, mul_one, Valuation.map_sub_swap]
    generalize hy : 1 + (u (x - l • c) - 1) / l = y at e o
    rw [show y ^ l - u (x - l • c) = (∑ j ∈ Finset.range l, y ^ j - l) * (y - 1) by
      rw [sub_mul, geom_sum_mul, ← hy]; field_simp; ring, map_mul, Nat.cast_succ, neg_add, exp_add]
    exact (mul_le_mul' (valuationLtIsAlgebraic _ (o v m).le l) ((lt_mul_exp_iff_le (y := exp (-1)) exp_ne_zero).1
      ((e v m).trans_le ((expBound_6 k).trans_eq (by rw [← exp_add]; rfl))))).trans_lt
      (mul_lt_mul_of_pos_right (e v m) exp_pos)

end PureShimura.SubmoduleMatrixCondition_3
