module

public import P.GaussianGeometryMethod.RandomIntegerVariables.MeasureProdCondition
public import P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
open UltrafilterFilterAtTopUniformOnData

section Index
variable {σ : Type} [Fintype σ]

theorem measureRealMonoSubmoduleLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  exact measureReal_mono fun ω hω => h ω hω

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := by
  exact measureReal_nonneg

theorem measureBound_2 {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % Q α) (Measure.pi fun α => measureInProof_6 (Q α)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω) p + fderivEqAdd (p.map fun x α => x α % Q α) (Measure.pi fun α => measureInProof_6 (Q α)) := by
  have := fun α => isProbabilityMeasureMeasure (hQ α)
  have hm' : Measurable fun ω α => Z α ω % Q α :=
    measurableInProof ((ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % Q α)
  have : IsProbabilityMeasure (productUniformMeasure.map fun ω α => Z α ω % Q α) :=
    ⟨by rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf : Measurable fun (x : σ → ℤ) α => x α % Q α := Measurable.of_discrete
  have : IsProbabilityMeasure (p.map fun x α => x α % Q α) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (addBound_17 _ (p.map fun x α => x α % Q α) _).trans
    (add_le_add (discreteMeasurableSpaceLe (ResidueGeometry.Loc.productSubmodules l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem measureIdentity_16 {E : MixedSampleSpace → σ → ZMod q} (h : IsUniformLocal E) :
    productUniformMeasure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => measureInProof_6 q := by
  classical
  have hq : (1 : ℤ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasureMeasure hq
  have hF : Measurable fun ω α => ((E ω α).val : ℤ) :=
    measurableInProof (h.1.comp fun e α => ((e α).val : ℤ))
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    map_measureReal_apply hF (measurableSet_singleton c), Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, uniformOnEqNcard_2 (Set.finite_Ico _ _)]
  by_cases hc : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · rw [Finset.prod_congr rfl fun α _ => if_pos (hc α)]
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        funext α
        simp
      · intro hE
        funext α
        simp only [hE, ZMod.val_intCast]
        exact Int.emod_eq_of_lt (hc α).1 (hc α).2
    rw [e]
    have h2 := h.2 fun α => (c α : ZMod q)
    unfold eventProbability at h2
    rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Int.card_Ico, sub_zero, Int.toNat_natCast]
    push_cast
    rw [one_div_pow]
  · push_neg at hc
    obtain ⟨α, hα⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (if_neg hα)]
    convert measureReal_empty (μ := productUniformMeasure)
    refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    rw [← hω]
    show (0 : ℤ) ≤ ((E ω α).val : ℤ) ∧ ((E ω α).val : ℤ) < q
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (E ω α)⟩

theorem measureNeZMod {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → MixedSampleSpace → ZMod q} (h : IsUniformLocal fun ω α => E α ω) :
    fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureInProof_6 q) ≤
      eventProbability fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← measureIdentity_16 h]
  refine (realBound_3 ((ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun e α => ((e α).val : ℤ))).trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  rw [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  exact hω (funext fun α => by
    show Z α ω % (q : ℤ) = ((E α ω).val : ℤ)
    rw [hc α, ZMod.val_intCast])

theorem zModLeMeasure {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → MixedSampleSpace → ZMod q,
    (IsUniformLocal fun ω α => E α ω) ∧ (eventProbability fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureInProof_6 q) := by
  obtain ⟨U, hU⟩ : ∃ U : MixedSampleSpace → σ → ZMod q, IsUniformLocal U := by
    classical
    by_cases h1 : Fintype.card (σ → ZMod q) ≤ 1
    · have : Subsingleton (σ → ZMod q) := Fintype.card_le_one_iff_subsingleton.1 h1
      refine ⟨fun _ => 0, ⟨⟨∅, fun _ _ _ => rfl⟩, fun c => ?_⟩⟩
      have hc : Fintype.card (σ → ZMod q) = 1 := le_antisymm h1 Fintype.card_pos
      rw [hc, ResidueGeometry.ExportDependsOnTheory.oneIdentity_10 fun _ => Subsingleton.elim _ _]
      simp
    · push_neg at h1
      let n : MixedAlphabetIndex := (Fintype.card (σ → ZMod q) - 2, 0)
      have hcard : Fintype.card (ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 {n}) =
          Fintype.card (σ → ZMod q) := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort ({n} : Finset MixedAlphabetIndex) (fun a => CoordinateAlphabet.size a),
          Finset.prod_singleton]
        show Fintype.card (σ → ZMod q) - 2 + 2 = _
        omega
      let e := Fintype.equivOfCardEq hcard
      refine ⟨fun ω => e (ResidueGeometry.submoduleSize {n} ω),
        ⟨(ResidueGeometry.ExportDependsOnTheory.locSubmoduleSize {n}).comp e, fun c => ?_⟩⟩
      have h2 := ResidueGeometry.ExportDependsOnTheory.submoduleSizeEqCard {n} (e.symm c)
      rw [map_measureReal_apply (ResidueGeometry.ExportDependsOnTheory.measurableSubmoduleSize _)
          (measurableSet_singleton _), hcard] at h2
      exact Eq.trans (congrArg productUniformMeasure.real (Set.ext fun ω => e.eq_symm_apply.symm)) h2
  have natDegreeEqQ : Loc fun ω α => ((U ω α).val : ℤ) := hU.1.comp fun e α => ((e α).val : ℤ)
  have complexCondition : Loc fun ω α => Z α ω % (q : ℤ) := (ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % (q : ℤ)
  obtain ⟨g, hg⟩ := realBound_2 natDegreeEqQ complexCondition
  rw [measureIdentity_16 hU, absSubCommMeasureEq] at hg
  refine ⟨fun α => moveVar g fun ω => U ω α, ⟨hU.1.locInProof g, fun c => ?_⟩,
    le_trans (measureRealMonoSubmoduleLe fun ω hω => ?_) hg⟩
  · exact (ResidueGeometry.locIdentity_2 g (hU.1.comp fun e => e = c)).trans (hU.2 c)
  · obtain ⟨α, hα⟩ := hω
    intro heq
    apply hα
    have h1 : ((U (g.1.symm ω) α).val : ℤ) = Z α ω % q := congrFun heq α
    show U (g.1.symm ω) α = (Z α ω : ZMod q)
    rw [← ZMod.intCast_mod (Z α ω) q, ← h1]
    simp

end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def polynomialInProof_8 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem surjectivePolynomial [DecidableEq σ] {α γ : σ} (hNeInProof : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (polynomialInProof_8 α γ b c) := by
  obtain ⟨u, rfl⟩ := hb
  intro y
  refine ⟨Function.update y α (↑u⁻¹ * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · subst hδ
    simp [polynomialInProof_8, hNeInProof.symm]
  · simp [polynomialInProof_8, Function.update_apply, hδ]

end Hom

variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem primeInProof_13 : ∀ᶠ p in R.algebraMapGt, p.2.Prime := by
  exact R.aMembershipEventuallyMem.mono fun p hp => (Finset.mem_filter.1 hp).2

theorem primesIff_2 {f g : ℕ × ℕ → ℝ} :
    f =O[R.algebraMapGt] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.filterPrimes] fun p => g (p.1, p.2) := by
  have hr : Set.range (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) ∈ R.algebraMapGt :=
    mem_of_superset primeInProof_13 fun p hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  have hm : Filter.map (fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) R.filterPrimes = R.algebraMapGt :=
    map_comap_of_mem hr
  have := isBigO_map (k := fun p : ℕ × Nat.Primes => (p.1, (p.2 : ℕ))) (l := R.filterPrimes)
    (f := f) (g := g)
  rw [hm] at this
  exact this

theorem primesIff {Z : σ → submoduleProjectiveVarieties} : R.MeasureUniformOnCondition_2 Z ↔
    (fun p : ℕ × Nat.Primes => fderivEqAdd (productUniformMeasure.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => measureInProof_6 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.filterPrimes] fun p => 1 / R.J p.1 := by
  rw [UltrafilterFilterAtTopUniformOnData.MeasureUniformOnCondition_2, primesIff_2]
  simp only [measureInProof_6, Nat.cast_pow]

theorem powLeExp_9 : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logInProof_17 p.1) := by
  have hL : ∀ᶠ i in (R.U : Filter ℕ), (11 * R.n + 1 : ℝ) ≤ Real.log (R.J i) ∧ 1 ≤ R.J i :=
    ((Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop _).and
      (tendstoFilter.eventually_ge_atTop 1)
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually hL] with p hw fieldRangeInProof_3 hP
  show R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ Real.exp (Real.log (R.J p.1) ^ 2)
  obtain ⟨hL1Impl, hJImpl⟩ := fieldRangeInProof_3
  have hle := (R.primeLePow hw hJImpl).2.2.1
  have hJ0Impl : 0 < R.J p.1 := by linarith
  have hn : (0 : ℝ) ≤ R.n := Nat.cast_nonneg _
  have h2 : Real.log 2 ≤ Real.log (R.J p.1) := by
    have := Real.log_two_lt_d9
    nlinarith
  have hpos : 0 < R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by positivity
  have differentiableOnEqExp : Real.log (R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n) ≤ Real.log (R.J p.1) ^ 2 := by
    rw [Real.log_mul hJ0Impl.ne' (by positivity), Real.log_pow,
      Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (2 * R.J p.1 ^ 10) ^ R.n := by
        push_cast
        gcongr
    _ ≤ _ := (Real.log_le_iff_le_exp hpos).1 differentiableOnEqExp

theorem mulLeExp_5 {z : ℕ → ℝ} (hz : R.FilterLogCondition z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.FilterExpCondition_2 (coeffEqSupport Q))
    (h : R.logHeightLeFinrank_2 (fun i => Real.log (Q i)) < R.logHeightLeFinrank_2 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have hTendstoIdentity_3 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have hsum := hTendstoIdentity_3.add hQ.filterGtLog.1
  rw [zero_add] at hsum
  filter_upwards [hsum.eventually_lt hz.tendstoGtAtTop_5 h, valuePos_18] with i hi hJImpl
  have hAevalGtElim : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJImpl, ← Real.log_mul hJImpl.ne' hAevalGtElim.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJImpl hAevalGtElim)).1 hi).le

theorem filterPrimesIsUnit {u : uniformOnInProof} (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.logLeSubmodule_2 u hu h0] with p hp hP
  show IsUnit ((u p.1 : ℤ) : ZMod (p.2 ^ R.n))
  have hpr : Prime ((p.2 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hP
  obtain ⟨a, b, hab⟩ := ((Prime.coprime_iff_not_dvd hpr).2 hp).symm.pow_right (n := R.n)
  have e := congrArg (Int.cast : ℤ → ZMod (p.2 ^ R.n)) hab
  have hz : ((p.2 : ZMod (p.2 ^ R.n))) ^ R.n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast at e
  rw [hz, mul_zero, add_zero] at e
  exact isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans e⟩

theorem fIdentityValueNonnegGt [DecidableEq σ] [DecidableEq τ] {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) {Z' : τ → submoduleProjectiveVarieties}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.filterPrimes, Function.Surjective (Φ p))
    (hZImpl : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.FilterPrimesPrimesCondition Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨h.1.mp (hΦ.mono fun p hs hU => ?_), ?_⟩
  · classical
    refine ⟨hU.1.comp (Φ p), fun c => ?_⟩
    have hcomp := ResidueGeometry.ExportDependsOnTheory.filterIdentity_3 hU.1 (fun x => Φ p x = c) (s := Finset.univ)
      fun _ => Finset.mem_univ _
    have hSLeUniv : ∀ b, (Finset.univ.filter fun x => Φ p x = b).card =
        (Finset.univ.filter fun x => Φ p x = c).card :=
      fun b => AddMonoidHom.card_fiber_eq_of_mem_range (Φ p) (hs b) (hs c)
    have coeffInProof_52 : Fintype.card (σ → ZMod ((p.2 : ℕ) ^ R.n)) =
        Fintype.card (τ → ZMod ((p.2 : ℕ) ^ R.n)) *
          (Finset.univ.filter fun x => Φ p x = c).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ p) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _]
      simp only [hSLeUniv, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpos : 0 < (Finset.univ.filter fun x => Φ p x = c).card := by
      obtain ⟨x, hx⟩ := hs c
      exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
    refine hcomp.trans ?_
    rw [Finset.sum_congr rfl fun x _ => hU.2 x, Finset.sum_const, nsmul_eq_mul, coeffInProof_52]
    push_cast
    field_simp
    congr
  · refine (IsBigO.of_bound' (Eventually.of_forall fun p => ?_)).trans h.2
    rw [Real.norm_of_nonneg (valueNonneg_6 _), Real.norm_of_nonneg (valueNonneg_6 _)]
    refine measureRealMonoSubmoduleLe fun ω hω => ?_
    obtain ⟨β, hβ⟩ := hω
    by_contra hc
    push_neg at hc
    apply hβ
    rw [← congrFun (hZImpl p ω) β]
    exact congrFun (congrArg (Φ p) (funext hc)) β

end ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
