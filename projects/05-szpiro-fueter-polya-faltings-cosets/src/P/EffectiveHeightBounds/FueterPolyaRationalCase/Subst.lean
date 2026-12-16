module

public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace BinaryPolynomialMonicCondition_3

variable {K : Type} [Field K]

theorem aevalAevalEqRed {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →ₐ[K] B) (x y : A) (p : K[X][X]) :
    g (aevalAeval x y p) = aevalAeval (g x) (g y) p := by
  have h := (aevalAevalEquiv K B).apply_symm_apply (g.comp (aevalAeval x y))
  rw [← AlgHom.comp_apply, ← h]
  simp

theorem evalEqAevalAeval {A : Type} [CommRing A] [Algebra K A] (x y : A) (p : K[X][X]) :
    p.eval₂ (aeval x).toRingHom y = aevalAeval x y p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [eval₂_add, hp, hr, map_add]
  | monomial n a _ => simp [eval₂_mul, eval₂_pow]

theorem zEqAlgebraMap_3 {z : RatFunc K} {a : K}
    (h : z ^ 3 = algebraMap K (RatFunc K) a) : ∃ r : K, z = algebraMap K (RatFunc K) r := by
  have hz : IsIntegral K[X] z :=
    ⟨X ^ 3 - C (C a), monic_X_pow_sub_C _ (by norm_num), by simp [h, RatFunc.algebraMap_C]⟩
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  have hp : p ^ 3 = C a := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h
  have hd : p.natDegree = 0 := by
    have := congrArg natDegree hp
    rw [natDegree_pow, natDegree_C] at this
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hd]
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

def expIdentity (c : K) : RatFunc K := algebraMap K[X] (RatFunc K) (C c * X ^ 3)

theorem expIdentityEqAlgebraMap (c : K) : expIdentity c = algebraMap K (RatFunc K) c * RatFunc.X ^ 3 := by
  simp [expIdentity, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]

theorem expIdentityEqRatFunc {c : K} (hc : c ≠ 0) : ¬∃ a, expIdentity c = RatFunc.C a := by
  rintro ⟨a, ha⟩
  have := congrArg (fun f => f.num.natDegree) ha
  simp only [expIdentity, RatFunc.num_algebraMap, RatFunc.num_C, natDegree_C] at this
  rw [natDegree_C_mul_X_pow 3 c hc] at this
  omega

theorem injectiveAeval_11 {c : K} (hc : c ≠ 0) :
    Function.Injective (aeval (expIdentity c) : K[X] →ₐ[K] RatFunc K) :=
  transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C _ (expIdentityEqRatFunc hc))

def subst {c : K} (hc : c ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (expIdentity c))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (injectiveAeval_11 hc))

theorem algebraMapEqMvPolynomial {c : K} (hc : c ≠ 0) (p : K[X]) :
    subst hc (algebraMap K[X] (RatFunc K) p) = aeval (expIdentity c) p := by
  rw [subst, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one,
    div_one]

abbrev ratFunc_71 (R : K[X][X]) : (RatFunc K)[X] := R.map (algebraMap K[X] (RatFunc K))

theorem irreducibleRatFunc_2 {R : K[X][X]} (hm : R.Monic) (hi : Irreducible R) :
    Irreducible (ratFunc_71 R) :=
  hm.irreducible_iff_irreducible_map_fraction_map.mp hi

theorem evalEqZero_26 {R : K[X][X]} {c : K} (hc : c ≠ 0) {q : K[X]}
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    (ratFunc_71 R).eval₂ (subst hc : RatFunc K →+* RatFunc K)
      (algebraMap K[X] (RatFunc K) q) = 0 := by
  have hcomp : ((subst hc : RatFunc K →+* RatFunc K).comp (algebraMap K[X] (RatFunc K))) =
      (aeval (expIdentity c)).toRingHom := by
    exact RingHom.ext fun p => algebraMapEqMvPolynomial hc p
  rw [eval₂_map, hcomp, evalEqAevalAeval]
  have := aevalAevalEqRed (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (C c * X ^ 3) q R
  rw [h, map_zero] at this
  simpa [expIdentity] using this.symm

variable {R : K[X][X]} {c : K} {q : K[X]}

def mvPolynomialFractionRing_3 (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    AdjoinRoot (ratFunc_71 R) →ₐ[K] RatFunc K :=
  AdjoinRoot.liftAlgHom (ratFunc_71 R) (subst hc) (algebraMap K[X] (RatFunc K) q) (evalEqZero_26 hc h)

theorem adjoinRootEqExpIdentity (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    mvPolynomialFractionRing_3 hc h (AdjoinRoot.of (ratFunc_71 R) RatFunc.X) = expIdentity c := by
  rw [mvPolynomialFractionRing_3, AdjoinRoot.liftAlgHom_of, ← RatFunc.algebraMap_X, algebraMapEqMvPolynomial, aeval_X]

theorem finrankIdentity_125 (hc : c ≠ 0) : Module.finrank K⟮expIdentity c⟯ (RatFunc K) = 3 := by
  rw [RatFunc.finrank_eq_max_natDegree, expIdentity, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_C_mul_X_pow 3 c hc, natDegree_one]
  rfl

theorem algebraMapNotMemExpIdentity (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) (hc : c ≠ 0)
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    algebraMap K[X] (RatFunc K) q ∉ K⟮expIdentity c⟯ := by
  intro hq
  have hle : K⟮expIdentity c⟯ ≤ (subst hc).fieldRange := by
    rw [adjoin_simple_le_iff]
    refine ⟨RatFunc.X, ?_⟩
    rw [← RatFunc.algebraMap_X]
    exact (algebraMapEqMvPolynomial hc X).trans (aeval_X _)
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.mp (hle hq)
  have h0 := evalEqZero_26 hc h
  rw [← hg] at h0
  have h0Impl : (subst hc : RatFunc K →+* RatFunc K) ((ratFunc_71 R).eval g) = 0 := by
    rw [← eval₂_at_apply]; exact h0
  have oneLeExpExp : (ratFunc_71 R).IsRoot g :=
    (map_eq_zero_iff _ (subst hc : RatFunc K →+* RatFunc K).injective).mp h0Impl
  have hirr := irreducibleRatFunc_2 hm hi
  have h1 := degree_eq_one_of_irreducible_of_root hirr oneLeExpExp
  rw [degree_eq_natDegree hirr.ne_zero, hm.natDegree_map] at h1
  norm_cast at h1
  omega

theorem surjectiveInProof_46 (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree)
    (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) : Function.Surjective (mvPolynomialFractionRing_3 hc h) := by
  have : Fact (Irreducible (ratFunc_71 R)) := ⟨irreducibleRatFunc_2 hm hi⟩
  set F := K⟮expIdentity c⟯
  set Q := algebraMap K[X] (RatFunc K) q
  have hfin : Module.finrank F (RatFunc K) = 3 := finrankIdentity_125 hc
  have : FiniteDimensional F (RatFunc K) := Module.finite_of_finrank_pos (by omega)
  have hdvd : Module.finrank F F⟮Q⟯ ∣ 3 :=
    hfin ▸ ⟨_, (Module.finrank_mul_finrank F F⟮Q⟯ (RatFunc K)).symm⟩
  have hNeInProof : Module.finrank F F⟮Q⟯ ≠ 1 := by
    rw [ne_eq, IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot]
    rintro ⟨y, hy⟩
    refine algebraMapNotMemExpIdentity hm hi hd hc h ?_
    rw [show algebraMap K[X] (RatFunc K) q = Q from rfl, ← hy]
    exact y.2
  have h3 : Module.finrank F F⟮Q⟯ = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left hNeInProof
  have htop : F⟮Q⟯ = ⊤ := eq_of_le_of_finrank_eq le_top (by rw [h3, finrank_top', hfin])
  have hF : F ≤ (mvPolynomialFractionRing_3 hc h).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨_, adjoinRootEqExpIdentity hc h⟩
  have hle : (F⟮Q⟯).restrictScalars K ≤ (mvPolynomialFractionRing_3 hc h).fieldRange := by
    rw [restrictScalars_adjoin, adjoin_le_iff]
    refine Set.union_subset (fun y hy => hF hy) ?_
    rw [Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root _, by simp [mvPolynomialFractionRing_3, Q]⟩
  intro y
  have hy : y ∈ (F⟮Q⟯).restrictScalars K := by
    rw [mem_restrictScalars, htop]
    trivial
  exact AlgHom.mem_fieldRange.mp (hle hy)

theorem primrecIffNatAbs (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) {c' : K}
    {q' : K[X]} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0)
    (h' : aevalAeval (C c' * X ^ 3) q' R = 0) : ∃ r : K, c = c' * r ^ 3 := by
  have : Fact (Irreducible (ratFunc_71 R)) := ⟨irreducibleRatFunc_2 hm hi⟩
  obtain ⟨e, he⟩ := surjectiveInProof_46 hm hi hd hc' h' RatFunc.X
  have h1 : algebraMap K (AdjoinRoot (ratFunc_71 R)) c' * e ^ 3 =
      AdjoinRoot.of (ratFunc_71 R) RatFunc.X := by
    apply (mvPolynomialFractionRing_3 hc' h' : AdjoinRoot (ratFunc_71 R) →+* RatFunc K).injective
    simp only [RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes, he, adjoinRootEqExpIdentity, expIdentityEqAlgebraMap]
  have h2 := congrArg (mvPolynomialFractionRing_3 hc h) h1
  rw [map_mul, map_pow, AlgHom.commutes, adjoinRootEqExpIdentity, expIdentityEqAlgebraMap] at h2
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hcImpl : algebraMap K (RatFunc K) c' ≠ 0 := by simpa using hc'
  have hw : (mvPolynomialFractionRing_3 hc h e / RatFunc.X) ^ 3 = algebraMap K (RatFunc K) (c / c') := by
    rw [div_pow, map_div₀, div_eq_div_iff (pow_ne_zero 3 hX) hcImpl, mul_comm, h2]
  obtain ⟨r, hr⟩ := zEqAlgebraMap_3 hw
  have h3 : algebraMap K (RatFunc K) (r ^ 3) = algebraMap K (RatFunc K) (c / c') := by
    rw [map_pow, ← hr, hw]
  have h4 := (algebraMap K (RatFunc K)).injective h3
  refine ⟨r, ?_⟩
  rw [h4]
  field_simp

end BinaryPolynomialMonicCondition_3

theorem hcInProof : BinaryPolynomialMonicCondition_3 := fun _ _ _ _ _ hm hi hd hc hc' h h' =>
  BinaryPolynomialMonicCondition_3.primrecIffNatAbs hm hi hd hc hc' h h'

end Arithmetic.Deduction.RationalValues
