import Mathlib.RepresentationTheory.Basic
import P.ExplicitAbelianVarieties.ThetaFunctions.ExistsRingAutAlgebraicClosure
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PadicAlgCl

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField
variable {K : intermediateFieldAlgebraicClosure_2} [NumberField K]

theorem isMaximalIdeal_2 (w : PlaceImpl K) : Nonempty (SubalgebraValuationCondition w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, hAevalEqPow, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraicClosureInProof →+* PadicAlgCl p :=
    (IsAlgClosed.lift : algebraicClosureInProof →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 algebraicClosureInProof) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K)
      (𝓞 algebraicClosureInProof))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 algebraicClosureInProof), R.IsPrime → (p : 𝓞 algebraicClosureInProof) ∈ R → ∀ n : ℤ,
      (n : 𝓞 algebraicClosureInProof) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 h6Impl n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using h6Impl))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 algebraicClosureInProof) ∈ PlaceImpl.idealAlgebraicClosure e := by
    change ‖e ((p : 𝓞 algebraicClosureInProof) : algebraicClosureInProof)‖ < 1
    rw [show ((p : 𝓞 algebraicClosureInProof) : algebraicClosureInProof) = p from map_natCast
      (algebraMap (𝓞 algebraicClosureInProof) algebraicClosureInProof) p, map_natCast,
      EmbeddingInProof.padicAlgClIff_2]
  have prodEqMul : (p : 𝓞 algebraicClosureInProof) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at hAevalEqPow
  obtain ⟨g, hg⟩ := algebraicClosureIff ℚ (PlaceImpl.idealAlgebraicClosure e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime prodEqMul])
  exact ⟨⟨p, e.comp (g : algebraicClosureInProof →+* algebraicClosureInProof), fun z => by
    rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem SubalgebraValuationCondition.iffAboveAlgebraicClosure {w : PlaceImpl K} (E : SubalgebraValuationCondition w) (n : ℤ) :
    PrimeSubmoduleDepCondition_3 w n ↔ (E.p : ℤ) ∣ n := by
  rw [PrimeSubmoduleDepCondition_3, E.above, show (((n : 𝓞 K) : K) : algebraicClosureInProof) = n from map_intCast
    (algebraMap (𝓞 K) algebraicClosureInProof) n,
    map_intCast, PlaceImpl.padicAlgClEqNorm_2, Padic.norm_intCast_lt_one_iff]

theorem prodLeFinrank {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Finset (PlaceImpl K), (∀ w, w ∈ S ↔ PrimeSubmoduleDepCondition_3 w n) ∧
    ∏ w ∈ S, cardAsIdeal w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : PlaceImpl K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, PrimeSubmoduleDepCondition_3, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField
variable {K : intermediateFieldAlgebraicClosure_2} [NumberField K]

theorem placeStrictBound_3 {c : algebraicClosureInProof} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : PlaceImpl K | ∃ E : SubalgebraValuationCondition w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 algebraicClosureInProof, (x : algebraicClosureInProof) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := prodLeFinrank (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.iffAboveAlgebraicClosure, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff,
    ← PlaceImpl.padicAlgClEqNorm_2,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 algebraicClosureInProof) algebraicClosureInProof),
      ← eq_intCast (algebraMap ℤ (𝓞 algebraicClosureInProof)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE
    (PlaceImpl.normLeOneInProof E.e d)

theorem placeDistinct_7 (z : algebraicClosureInProof) :
    {w : PlaceImpl K | ∃ g, ValuationCondition_9 w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ algebraicClosureInProof).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : algebraicClosureInProof | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite algebraicClosureInProof).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    placeStrictBound_3 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : algebraicClosureInProof →+* algebraicClosureInProof).toIntAlgHom,
    ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (PlaceImpl.normLeOneInProof_3 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : algebraicClosureInProof →+* algebraicClosureInProof).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem placeNotMem_2 {N : Subgroup (algebraicClosureInProof_2 K)} (ho : AlgebraicClosureCondition_3 N) :
    {w : PlaceImpl K | ∃ g, ValuationCondition_9 w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => placeDistinct_7 (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField
variable {K : intermediateFieldAlgebraicClosure_2}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M']
  [Group Γ] {ρ : Representation R (algebraicClosureInProof_2 K) M} {ρ' : Representation R (algebraicClosureInProof_2 K) M'}
  {e : M →+ M' →+ Additive algebraicClosureInProofˣ} {i : Γ →* algebraicClosureInProof_2 K}
variable [NumberField K] [Finite M] {w : PlaceImpl K} {E : SubalgebraValuationCondition w}

theorem placeNotMem {N : Subgroup (algebraicClosureInProof_2 K)} (ho : AlgebraicClosureCondition_3 N) :
    {w : PlaceImpl K | ∃ g, ValuationCondition_9 w g ∧ g ∉ N}.Finite :=
  placeNotMem_2 ho

end

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField
variable {K : intermediateFieldAlgebraicClosure_2}
variable [NumberField K] {w : PlaceImpl K}

theorem powIdentity_1108 (E : SubalgebraValuationCondition w) {N q : ℕ} (hw : ¬ PrimeSubmoduleDepCondition_3 w N)
    {g : RingAut algebraicClosureInProof} (hg : ExplicitBoundsCondition_4 E.e q g)
    {z : algebraicClosureInProof} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.iffAboveAlgebraicClosure, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (PlaceImpl.normEqOne_21 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (PlaceImpl.oneLeNorm_9 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField
variable {K : intermediateFieldAlgebraicClosure_2} [NumberField K] {w : PlaceImpl K}

theorem zIdentity_23 (E : SubalgebraValuationCondition w) {N : ℕ} (hw : ¬ PrimeSubmoduleDepCondition_3 w N)
    {g : algebraicClosureInProof_2 K} (hg : E.MonObjCondition g) {z : algebraicClosureInProof}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using powIdentity_1108 E hw hg hz

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open NumberField IsDedekindDomain WithZero
variable {K : intermediateFieldAlgebraicClosure_2} [NumberField K] {w : PlaceImpl K}

theorem placeEqW (E : SubalgebraValuationCondition w) :
    PlaceImpl.heightOneSpectrum_5 (E.e.comp (algebraMap K algebraicClosureInProof)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuationIffNorm_3 (E : SubalgebraValuationCondition w) {a : K} :
    w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := PlaceImpl.valuationIffNorm (E.e.comp (algebraMap K algebraicClosureInProof)) (z := a)
  rwa [placeEqW] at this

end ExplicitBounds.AbelianVarietyImpl

end
