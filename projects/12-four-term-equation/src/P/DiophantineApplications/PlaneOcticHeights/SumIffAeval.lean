import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace irreducibleXPowSubCIrreducibleOf
open Polynomial IntermediateField

theorem powNeAlgebraMap {k : Type} [Field k] [IsAlgClosed k] (f : k[X]) (hf : Squarefree f)
    (hd : 0 < f.natDegree) : ∀ b : RatFunc k, b ^ 2 ≠ algebraMap k[X] (RatFunc k) f := by
  intro b hb
  have rEqZero : f ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree rEqZero]; exact_mod_cast hd.ne')
  have h1 : rootMultiplicity a f = 1 := by
    have hpos : 0 < rootMultiplicity a f := (rootMultiplicity_pos rEqZero).2 ha
    have hle : rootMultiplicity a f ≤ 1 := by
      by_contra h
      have h2 : (X - C a) ^ 2 ∣ f := (le_rootMultiplicity_iff rEqZero).1 (by omega)
      exact not_isUnit_X_sub_C a (hf (X - C a) (by rwa [← pow_two]))
    omega
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := IsFractionRing.injective _ _
  have hq : b.denom ≠ 0 := b.denom_ne_zero
  have hq' : algebraMap k[X] (RatFunc k) b.denom ≠ 0 := by
    intro h; exact hq (hinj (by rw [h, map_zero]))
  have key : b.num ^ 2 = f * b.denom ^ 2 := by
    apply hinj
    rw [← b.num_div_denom, div_pow, div_eq_iff (pow_ne_zero 2 hq')] at hb
    simp only [map_pow, map_mul]
    exact hb
  have hp : b.num ≠ 0 := by
    intro h0
    rw [h0] at key
    have : f * b.denom ^ 2 = 0 := by rw [← key]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact rEqZero h
    · exact hq (pow_eq_zero_iff two_ne_zero |>.1 h)
  have e1 : rootMultiplicity a (b.num ^ 2) = 2 * rootMultiplicity a b.num := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  have e2 : rootMultiplicity a (f * b.denom ^ 2) = 1 + 2 * rootMultiplicity a b.denom := by
    rw [rootMultiplicity_mul (mul_ne_zero rEqZero (pow_ne_zero 2 hq)), h1, pow_two,
      rootMultiplicity_mul (mul_ne_zero hq hq)]; ring
  have e3Impl := congrArg (rootMultiplicity a) key
  omega

def starRingEndEqPadicAlgCl {k : Type} [Field k] (f : k[X]) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) f)

section Field
variable {k : Type} [Field k] (f : k[X]) [Fact (Irreducible (starRingEndEqPadicAlgCl f))]

def sumIffAeval : AdjoinRoot (starRingEndEqPadicAlgCl f) := algebraMap (RatFunc k) (AdjoinRoot (starRingEndEqPadicAlgCl f)) RatFunc.X

theorem aevalEqAlgebraMap_72 (p : k[X]) :
    aeval (sumIffAeval f) p =
      algebraMap (RatFunc k) (AdjoinRoot (starRingEndEqPadicAlgCl f)) (algebraMap k[X] (RatFunc k) p) := by
  rw [sumIffAeval, aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
    aeval_X_left_apply]

theorem tensorProductMemAdjoin (E : IntermediateField k (AdjoinRoot (starRingEndEqPadicAlgCl f))) (ht : sumIffAeval f ∈ E) (r : RatFunc k) :
    algebraMap (RatFunc k) (AdjoinRoot (starRingEndEqPadicAlgCl f)) r ∈ E := by
  have hp : ∀ p : k[X], aeval (sumIffAeval f) p ∈ E := by
    intro p
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (E.algebraMap_mem _) (pow_mem ht i)
  rw [← r.num_div_denom, map_div₀, ← aevalEqAlgebraMap_72, ← aevalEqAlgebraMap_72]
  exact div_mem (hp _) (hp _)

theorem finrankIdentity_133 : Module.finrank (RatFunc k) (AdjoinRoot (starRingEndEqPadicAlgCl f)) = 2 := by
  have h0 : starRingEndEqPadicAlgCl f ≠ 0 := (Fact.out : Irreducible (starRingEndEqPadicAlgCl f)).ne_zero
  rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim, starRingEndEqPadicAlgCl, natDegree_X_pow_sub_C]

theorem finrankIdentity_59 :
    Module.finrank k⟮sumIffAeval f⟯ (AdjoinRoot (starRingEndEqPadicAlgCl f)) = 2 := by
  let φ : RatFunc k →+* k⟮sumIffAeval f⟯ :=
    (algebraMap (RatFunc k) (AdjoinRoot (starRingEndEqPadicAlgCl f))).codRestrict k⟮sumIffAeval f⟯
      (tensorProductMemAdjoin f _ (mem_adjoin_simple_self k _))
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap (RatFunc k) (AdjoinRoot (starRingEndEqPadicAlgCl f))).injective
      (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    let ψ := IsScalarTower.toAlgHom k (RatFunc k) (AdjoinRoot (starRingEndEqPadicAlgCl f))
    have hle : k⟮sumIffAeval f⟯ ≤ ψ.fieldRange :=
      adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨RatFunc.X, rfl⟩)
    obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle hx)
    exact ⟨r, Subtype.ext hr⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective φ hbij)
    (RingEquiv.refl (AdjoinRoot (starRingEndEqPadicAlgCl f))) (by ext r; rfl)]
  exact finrankIdentity_133 f

theorem intermediateFieldEqTop_8 : k⟮sumIffAeval f, AdjoinRoot.root (starRingEndEqPadicAlgCl f)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : sumIffAeval f ∈ k⟮sumIffAeval f, AdjoinRoot.root (starRingEndEqPadicAlgCl f)⟯ := subset_adjoin k _ (by simp)
  have hy : AdjoinRoot.root (starRingEndEqPadicAlgCl f) ∈ k⟮sumIffAeval f, AdjoinRoot.root (starRingEndEqPadicAlgCl f)⟯ :=
    subset_adjoin k _ (by simp)
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (tensorProductMemAdjoin f _ ht _) (pow_mem hy i)

theorem adjoinRootIdentity_4 : AdjoinRoot.root (starRingEndEqPadicAlgCl f) ^ 2 = aeval (sumIffAeval f) f := by
  have h : eval₂ (AdjoinRoot.of (starRingEndEqPadicAlgCl f)) (AdjoinRoot.root (starRingEndEqPadicAlgCl f))
      (X ^ 2 - C (algebraMap k[X] (RatFunc k) f)) = 0 := AdjoinRoot.eval₂_root (starRingEndEqPadicAlgCl f)
  rw [aevalEqAlgebraMap_72]
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

end Field

end irreducibleXPowSubCIrreducibleOf

theorem irreducibleXPowSubCIrreducibleOf : UniformlyEncardCondition := by
  intro k _ _ _ f hf hd
  have hirr : Irreducible (irreducibleXPowSubCIrreducibleOf.starRingEndEqPadicAlgCl f) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (irreducibleXPowSubCIrreducibleOf.powNeAlgebraMap f hf hd)
  have : Fact (Irreducible (irreducibleXPowSubCIrreducibleOf.starRingEndEqPadicAlgCl f)) := ⟨hirr⟩
  have htrImpl : Transcendental k (irreducibleXPowSubCIrreducibleOf.sumIffAeval f) :=
    (transcendental_algebraMap_iff
      (algebraMap (RatFunc k) (AdjoinRoot (irreducibleXPowSubCIrreducibleOf.starRingEndEqPadicAlgCl f))).injective).2
      RatFunc.transcendental_X
  have hfin := irreducibleXPowSubCIrreducibleOf.finrankIdentity_59 f
  refine ⟨AdjoinRoot (irreducibleXPowSubCIrreducibleOf.starRingEndEqPadicAlgCl f), inferInstance, inferInstance, irreducibleXPowSubCIrreducibleOf.sumIffAeval f,
    AdjoinRoot.root _, ⟨⟨irreducibleXPowSubCIrreducibleOf.sumIffAeval f, htrImpl,
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)⟩, ?_⟩,
    htrImpl, irreducibleXPowSubCIrreducibleOf.intermediateFieldEqTop_8 f, irreducibleXPowSubCIrreducibleOf.adjoinRootIdentity_4 f, hfin⟩
  intro x hx
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
  exact ⟨c, hc⟩

end Arithmetic.PlaneOctic
