import P.ArithmeticMiyaokaYau.NodalCharts.Tower2
import P.ArithmeticMiyaokaYau.NodalCharts.AdjoinRootMkC

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.MonicityComputeDegreeTheory
open SmoothCurve hiding X
open Polynomial IntermediateField ToLinearMapSmulEqZModAddRightData
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable (F : Type) {K : Type} [Field F] [Field K] [Algebra F K] (O : Type) [CommRing O] [IsDomain O]
  [UniqueFactorizationMonoid O] [Algebra O F] [IsFractionRing O F] [Algebra O K] [IsScalarTower O F K] (x : K)

@[instance_reducible]
def aevalAdjoinSimple : Algebra O[X] F⟮x⟯ := (aeval (AdjoinSimple.gen F x)).toAlgebra
@[instance_reducible]
def isAlgebraicInProof_8 : Algebra O[X] K :=
  ((algebraMap F⟮x⟯ K).comp (aeval (AdjoinSimple.gen F x)).toRingHom).toAlgebra
attribute [local instance] aevalAdjoinSimple
theorem towerImpl : letI := isAlgebraicInProof_8 F O x; IsScalarTower O[X] F⟮x⟯ K :=
  letI := isAlgebraicInProof_8 F O x; IsScalarTower.of_algebraMap_eq (fun _ => rfl)
theorem letIInProof_23 (p : O[X]) : letI := isAlgebraicInProof_8 F O x; algebraMap O[X] K p = aeval x p := by
  show algebraMap F⟮x⟯ K (aeval (AdjoinSimple.gen F x) p) = aeval x p
  have : IsScalarTower O F⟮x⟯ K := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply O F F⟮x⟯, ← IsScalarTower.algebraMap_apply F, ← IsScalarTower.algebraMap_apply]
  have h := aeval_algHom_apply (IsScalarTower.toAlgHom O F⟮x⟯ K) (AdjoinSimple.gen F x) p
  simpa using h.symm
theorem algebraMapEqAeval_13 (p : O[X]) : ((algebraMap O[X] F⟮x⟯ p : F⟮x⟯) : K) = aeval x p :=
  letIInProof_23 F O x p
theorem injectiveAlgebraMap (hx : Transcendental F x) : Function.Injective (algebraMap O[X] F⟮x⟯) := by
  intro p q h
  have h' := congrArg (fun w : F⟮x⟯ => (w : K)) h
  have e : ∀ r : O[X], aeval x r = aeval x (r.map (algebraMap O F)) :=
    fun r => (aeval_map_algebraMap F x r).symm
  simp only [algebraMapEqAeval_13] at h'
  rw [e p, e q] at h'
  exact Polynomial.map_injective _ (IsFractionRing.injective O F)
    ((transcendental_iff_injective.mp hx) h')
theorem basicOpenEqPresheaf (hx : Transcendental F x) : IsFractionRing O[X] F⟮x⟯ := by
  have : FaithfulSMul O[X] F⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (injectiveAlgebraMap F O x hx)
  refine IsFractionRing.of_field _ _ fun w => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := F) (α := x) (w : K)).mp w.2
  obtain ⟨b1Impl, hb1, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) r
  obtain ⟨b2Impl, hb2, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) s
  refine ⟨C b2Impl * IsLocalization.integerNormalization (nonZeroDivisors O) r,
    C b1Impl * IsLocalization.integerNormalization (nonZeroDivisors O) s, ?_⟩
  apply Subtype.val_injective
  have e : ∀ t : O[X], aeval x t = aeval x (t.map (algebraMap O F)) :=
    fun t => (aeval_map_algebraMap F x t).symm
  have hNeInProof : ∀ b ∈ nonZeroDivisors O, algebraMap F K (algebraMap O F b) ≠ 0 := by
    intro b hb
    rw [map_ne_zero_iff _ (algebraMap F K).injective,
      map_ne_zero_iff _ (IsFractionRing.injective O F)]
    exact nonZeroDivisors.ne_zero hb
  rw [IntermediateField.coe_div, algebraMapEqAeval_13, algebraMapEqAeval_13]
  simp only [map_mul, aeval_C]
  rw [e (IsLocalization.integerNormalization _ r), e (IsLocalization.integerNormalization _ s),
    h1, h2, hrs]
  rw [← algebraMap_smul F b1Impl r, ← algebraMap_smul F b2Impl s, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def]
  simp only [IsScalarTower.algebraMap_apply O F K]
  rw [show ∀ u v A B : K, u * (v * A) / (v * (u * B)) = (u * v) * A / ((u * v) * B) by
    intros; ring_nf]
  rw [mul_div_mul_left _ _ (mul_ne_zero (hNeInProof b2Impl hb2) (hNeInProof b1Impl hb1))]
theorem valuationLeMul {z : K} (hz : z ∈ existsCharZeroIsAlgClosed_2 O x) : letI := isAlgebraicInProof_8 F O x; IsIntegral O[X] z := by
  letI := isAlgebraicInProof_8 F O x
  have hz' : IsIntegral (Algebra.adjoin O {x}) z := hz
  obtain ⟨f, hf, hfz⟩ := hz'
  have hmem : ∀ p : O[X], aeval x p ∈ Algebra.adjoin O {x} := fun p => by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
  let φ : O[X] →+* Algebra.adjoin O {x} := (aeval x).toRingHom.codRestrict _ hmem
  have hφ : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨p, rfl⟩ := hw
    exact ⟨p, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts f).mpr (map_surjective φ hφ f)) hf
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap O[X] K = (algebraMap (Algebra.adjoin O {x}) K).comp φ := by
    exact RingHom.ext fun p => letIInProof_23 F O x p
  rw [hcomp, ← eval₂_map, hq]
  exact hfz
theorem conj (hx : Transcendental F x) {y z : K} (hyL : y ∉ F⟮x⟯)
    (c p q : F⟮x⟯) (hc : y ^ 2 = c) (hz : letI := isAlgebraicInProof_8 F O x; IsIntegral O[X] z)
    (hZcLeLog_2 : z = p + q * y) :
    (∃ P, algebraMap O[X] F⟮x⟯ P = 2 * p) ∧ ∃ N, algebraMap O[X] F⟮x⟯ N = p ^ 2 - q ^ 2 * c := by
  letI := isAlgebraicInProof_8 F O x
  haveI := towerImpl F O x
  haveI := basicOpenEqPresheaf F O x hx
  by_cases hq : q = 0
  · subst hq
    have hp : IsIntegral O[X] p := by
      refine IsIntegral.tower_bot (algebraMap F⟮x⟯ K).injective ?_
      simpa [hZcLeLog_2] using hz
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hp
    exact ⟨⟨2 * P, by rw [map_mul, map_ofNat, hP]⟩, P ^ 2, by rw [map_pow, hP]; ring⟩
  · set g : F⟮x⟯[X] := Polynomial.X ^ 2 - C (2 * p) * Polynomial.X + C (p ^ 2 - q ^ 2 * c)
      with hgdef
    have hgm : g.Monic := by rw [hgdef]; monicity!
    have hgd : g.natDegree = 2 := by rw [hgdef]; compute_degree!
    have hgzImpl : aeval z g = 0 := by
      rw [hgdef]
      have two : ((2 : F⟮x⟯) : K) = 2 := map_ofNat (algebraMap F⟮x⟯ K) 2
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
        IntermediateField.algebraMap_apply, two]
      rw [hZcLeLog_2]
      linear_combination (q : K) ^ 2 * hc
    have hzi : IsIntegral F⟮x⟯ z := ⟨g, hgm, by simpa [aeval_def] using hgzImpl⟩
    have hnot : z ∉ (algebraMap F⟮x⟯ K).range := by
      rintro ⟨w, hw⟩
      apply hyL
      have hq' : (q : K) ≠ 0 := by exact_mod_cast hq
      have hy : y = (((w - p) / q : F⟮x⟯) : K) := by
        push_cast
        rw [eq_div_iff hq']
        have hw' : (w : K) = z := hw
        rw [hw', hZcLeLog_2]
        ring
      rw [hy]
      exact SetLike.coe_mem _
    have hdegImpl : 2 ≤ (minpoly F⟮x⟯ z).natDegree := by
      have h1 := minpoly.natDegree_pos hzi
      have h1Impl : (minpoly F⟮x⟯ z).natDegree ≠ 1 :=
        fun h => hnot (minpoly.natDegree_eq_one_iff.mp h)
      omega
    have hminImpl : g = minpoly F⟮x⟯ z :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzi) hgm (minpoly.dvd _ _ hgzImpl)
        (by rw [hgd]; exact hdegImpl)
    have hmapImpl := minpoly.isIntegrallyClosed_eq_field_fractions' F⟮x⟯ hz
    rw [← hminImpl] at hmapImpl
    have c1 := congrArg (fun f => f.coeff 1) hmapImpl
    have c0 := congrArg (fun f => f.coeff 0) hmapImpl
    simp only [hgdef, coeff_map, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_C] at c1 c0
    norm_num at c1 c0
    refine ⟨⟨-(minpoly O[X] z).coeff 1, ?_⟩, ⟨(minpoly O[X] z).coeff 0, ?_⟩⟩
    · rw [map_neg]
      linear_combination c1
    · linear_combination -c0

variable {F O x} in
theorem adjoinIdentity_2 (hJImpl : NodalFamilyLemmas.PresentationDerivationCondition) [CharZero K] {y : K} {h f : O[X]} (h2 : Prime (2 : O[X]))
    (hx : Transcendental F x) (hxy : adjoin F {x, y} = ⊤) (hy : y ^ 2 = aeval x (h ^ 2 + 4 * f)) (hyL : y ∉ F⟮x⟯)
    (hsq : Squarefree (h ^ 2 + 4 * f)) (hm : (h ^ 2 + 4 * f).Monic) (hH : IsDomainAevalCondition_2 h f) :
    Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) ∧
    (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] existsCharZeroIsAlgClosed_2 O x)) ∧
    ∃ (δ : Derivation O (existsCharZeroIsAlgClosed_2 O x) (existsCharZeroIsAlgClosed_2 O x)) (m : x ∈ existsCharZeroIsAlgClosed_2 O x), (δ ⟨x, m⟩ : K) = -y ∧ IsDualising δ ∧
      IsNodal δ := by
  classical
  letI := aevalAdjoinSimple F O x
  haveI := basicOpenEqPresheaf F O x hx
  obtain ⟨v, hvImpl⟩ : ∃ v, y = 2 * v + aeval x h := ⟨(y - aeval x h) / 2, by ring⟩
  have e : v ^ 2 + aeval x h * v = aeval x f := by
    rw [hvImpl, map_add, map_mul, map_pow, map_ofNat] at hy
    linear_combination hy / 4
  have hc : y ^ 2 = ((algebraMap O[X] F⟮x⟯ (h ^ 2 + 4 * f) : F⟮x⟯) : K) := by rw [algebraMapEqAeval_13, hy]
  have rep : ∀ z ∈ existsCharZeroIsAlgClosed_2 O x, ∃ p q : O[X], z = aeval x p + aeval x q * v := fun z hz => by
    obtain ⟨p, q, hpq⟩ := letIHaveI.mvPowerSeriesIdentity x hxy _ hc z
    obtain ⟨⟨P, hP⟩, N, hN⟩ := conj F O x hx hyL _ p q hc (valuationLeMul F O x hz) hpq
    have hSqrtEqSqrtNonneg : (2 * q) ^ 2 * algebraMap O[X] F⟮x⟯ (h ^ 2 + 4 * f) = algebraMap O[X] F⟮x⟯ (P ^ 2 - 4 * N) := by
      rw [map_sub, map_pow _ P, map_mul _ _ N, map_ofNat, hP, hN]; ring
    obtain ⟨Q, hQ⟩ := algebraMapEqQ_2 hsq hSqrtEqSqrtNonneg
    rw [← hQ, ← map_pow, ← map_mul] at hSqrtEqSqrtNonneg
    have h3 := injectiveAlgebraMap F O x hx hSqrtEqSqrtNonneg
    obtain ⟨S, hS⟩ := h2.dvd_of_dvd_pow (a := P + Q * h) (n := 2)
      ⟨P ^ 2 - 2 * N + P * Q * h - 2 * Q ^ 2 * f, by linear_combination h3⟩
    refine ⟨S, Q, ?_⟩
    have two : ((2 : F⟮x⟯) : K) = 2 := map_ofNat (algebraMap F⟮x⟯ K) 2
    have hP' : aeval x P = 2 * p := by rw [← algebraMapEqAeval_13 F, hP, IntermediateField.coe_mul, two]
    have hQ' : aeval x Q = 2 * q := by rw [← algebraMapEqAeval_13 F, hQ, IntermediateField.coe_mul, two]
    have hS' := congrArg (aeval x) hS
    rw [map_add, map_mul, map_mul, map_ofNat, hP', hQ'] at hS'
    rw [hpq, hvImpl, hQ']
    linear_combination hS' / 2
  have hinImpl : ∀ r : O[X], aeval x r ∈ Algebra.adjoin O {x} := fun r => aeval_mem_adjoin_singleton O x
  have valuationBound : x ∈ existsCharZeroIsAlgClosed_2 O x :=
    isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin O {x}))
  have mv : v ∈ existsCharZeroIsAlgClosed_2 O x := by
    show IsIntegral (Algebra.adjoin O {x}) v
    refine ⟨X ^ 2 + C ⟨_, hinImpl h⟩ * X - C ⟨_, hinImpl f⟩, by monicity!, ?_⟩
    simp [e]
  have co : ∀ p : O[X], ((aeval (⟨x, valuationBound⟩ : existsCharZeroIsAlgClosed_2 O x) p : existsCharZeroIsAlgClosed_2 O x) : K) = aeval x p := fun p =>
    aeval_subalgebra_coe p _ _
  have H : CoeffConditionCondition h f (⟨x, valuationBound⟩ : existsCharZeroIsAlgClosed_2 O x) ⟨v, mv⟩ := by
    refine ⟨fun b => ?_, fun {p q} h0 => ?_, Subtype.ext (by simpa [co] using e)⟩
    · obtain ⟨p, q, h⟩ := rep b b.2
      exact ⟨p, q, Subtype.ext (by simpa [co] using h)⟩
    · replace h0 : aeval x p + aeval x q * v = 0 := by simpa [co] using congrArg Subtype.val h0
      have inj : ∀ r : O[X], aeval x r = 0 → r = 0 := fun r hr =>
        injectiveAlgebraMap F O x hx (Subtype.ext (by rw [algebraMapEqAeval_13, algebraMapEqAeval_13, hr, map_zero]))
      have mem : ∀ r : O[X], aeval x r ∈ F⟮x⟯ := fun r => algebraMapEqAeval_13 F O x r ▸ SetLike.coe_mem _
      obtain rfl : q = 0 := by
        by_contra hq
        have hq' : aeval x q ≠ 0 := fun h0 => hq (inj q h0)
        have : v = -(aeval x p) / aeval x q := by
          field_simp
          linear_combination h0
        refine hyL ?_
        rw [hvImpl, this, two_mul]
        have := div_mem (neg_mem (mem p)) (mem q)
        exact add_mem (add_mem this this) (mem h)
      exact ⟨inj p (by simpa using h0), rfl⟩
  obtain ⟨δ, d, hD, hN⟩ := H.aevalEqPolynomial hJImpl hH
  refine ⟨⟨⟨{1, ⟨v, mv⟩}, Submodule.eq_top_iff'.2 fun z => ?_⟩⟩, fun k _ _ => H.polynomialIdentity hm k, δ, valuationBound, ?_, hD, hN⟩
  · obtain ⟨p, q, hz⟩ := rep z z.2
    rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
    exact ⟨⟨_, hinImpl p⟩, ⟨_, hinImpl q⟩, Subtype.ext (by simp [Algebra.smul_def, hz])⟩
  · rw [d, hvImpl, ← co h, two_mul, two_mul]
    rfl

end Arithmetic.Parshin.SchemeSetting.MonicityComputeDegreeTheory
