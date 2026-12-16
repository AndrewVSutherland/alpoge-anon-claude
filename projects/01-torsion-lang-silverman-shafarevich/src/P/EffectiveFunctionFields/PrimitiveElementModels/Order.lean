module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.OfDigitsFin

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm

namespace MinimalPrimTheory

theorem nNeMvPolynomial {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) q = (N : MvPolynomial σ ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨a.den, a.den_nz, monomial s a.num, ?_⟩
    have h : algebraMap ℤ ℚ a.num = (a.den : ℚ) * a := by
      rw [eq_intCast, mul_comm]; exact (Rat.mul_den_eq_num a).symm
    rw [map_monomial, h, ← C_mul_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ)]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : MvPolynomial σ ℤ) * q₁ + (N₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    rw [map_add, map_mul, map_mul, h₁, h₂, map_natCast, map_natCast, Nat.cast_mul]
    ring

theorem nNePolynomial {σ : Type} (p : Polynomial (MvPolynomial σ ℚ)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ q : Polynomial (MvPolynomial σ ℤ), q.map (map (algebraMap ℤ ℚ)) = (N : _) * p := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨N, hN, q, hq⟩ := nNeMvPolynomial a
    refine ⟨N, hN, Polynomial.monomial n q, ?_⟩
    rw [Polynomial.map_monomial, hq, ← Polynomial.C_mul_monomial, ← map_natCast Polynomial.C]
  | add p q hp hq =>
    obtain ⟨N₁, hN₁, q₁, h₁⟩ := hp
    obtain ⟨N₂, hN₂, q₂, h₂⟩ := hq
    refine ⟨N₁ * N₂, mul_ne_zero hN₁ hN₂, (N₂ : Polynomial (MvPolynomial σ ℤ)) * q₁ + (N₁ : _) * q₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, h₁, h₂, Polynomial.map_natCast,
      Polynomial.map_natCast, Nat.cast_mul]
    ring

end MinimalPrimTheory

open MinimalPrimTheory

variable {E : FieldCharZeroCharZeroQuotData} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ModelInProof
variable (M : ModelInProof g w)

attribute [local instance] mvPolynomialDim fractionRingMvPolynomial_3

def polynomialMvPolynomial_52 : Polynomial (MvPolynomial (Fin M.dim) ℚ) := M.minimal.map (map (algebraMap ℤ ℚ))

theorem monicInProof_25 : M.polynomialMvPolynomial_52.Monic := M.minimalMonic.map _

theorem natDegreeEqMinimal : M.polynomialMvPolynomial_52.natDegree = M.minimal.natDegree :=
  M.minimalMonic.natDegree_map _

theorem polynomialEqEval_18 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (x : gen w) :
    ((Polynomial.aeval x (q.map (map (algebraMap ℤ ℚ))) : gen w) : E.K) =
      q.eval₂ (aeval (R := ℤ) M.ofDigitsFin).toRingHom (x : E.K) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have h := Polynomial.hom_eval₂ q ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    (map (algebraMap ℤ ℚ))) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.ofDigitsFin).toRingHom := RingHom.ext fun p => by
    show ((algebraMap _ (gen w) (map (algebraMap ℤ ℚ) p) : gen w) : E.K) = _
    rw [algebraMapEqAeval_6, aeval_map_algebraMap]
    rfl
  rw [hc] at h
  exact h

theorem polynomialIffMinimal (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    Polynomial.aeval M.genInProof_12 (q.map (map (algebraMap ℤ ℚ))) = 0 ↔ M.minimal ∣ q := by
  rw [← M.polynomialMvPolynomial_33, evalAeval_2]
  change _ ↔ Polynomial.eval₂ _ M.aevalPrim q = 0
  rw [← genEqAevalPrim, ← polynomialEqEval_18]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.val_injective h⟩

theorem polynomialEqZero_22 : Polynomial.aeval M.genInProof_12 M.polynomialMvPolynomial_52 = 0 := (M.polynomialIffMinimal _).mpr dvd_rfl

theorem isIntegralMvPolynomial_4 : IsIntegral (MvPolynomial (Fin M.dim) ℚ) M.genInProof_12 :=
  ⟨M.polynomialMvPolynomial_52, M.monicInProof_25, M.polynomialEqZero_22⟩

theorem minpolyIdentity_8 : minpoly (MvPolynomial (Fin M.dim) ℚ) M.genInProof_12 = M.polynomialMvPolynomial_52 := by
  refine Polynomial.eq_of_monic_of_associated (minpoly.monic M.isIntegralMvPolynomial_4) M.monicInProof_25
    (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd M.isIntegralMvPolynomial_4 M.polynomialEqZero_22) ?_)
  obtain ⟨N, hN, q, hq⟩ := nNePolynomial (minpoly (MvPolynomial (Fin M.dim) ℚ) M.genInProof_12)
  have hq0Impl : Polynomial.aeval M.genInProof_12 (q.map (map (algebraMap ℤ ℚ))) = 0 := by
    rw [hq, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨r, hr⟩ := (M.polynomialIffMinimal q).mp hq0Impl
  have hunit : IsUnit ((N : Polynomial (MvPolynomial (Fin M.dim) ℚ))) := by
    have h := ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN : (N : ℚ) ≠ 0)).map
      (MvPolynomial.C : ℚ →+* MvPolynomial (Fin M.dim) ℚ)).map
      (Polynomial.C : MvPolynomial (Fin M.dim) ℚ →+* Polynomial (MvPolynomial (Fin M.dim) ℚ))
    simpa only [map_natCast] using h
  obtain ⟨u, hu⟩ := hunit
  refine ⟨↑u⁻¹ * r.map (map (algebraMap ℤ ℚ)), ?_⟩
  rw [← mul_assoc, mul_comm M.polynomialMvPolynomial_52, mul_assoc, polynomialMvPolynomial_52, ← Polynomial.map_mul, ← hr, hq, ← mul_assoc,
    ← hu, Units.inv_mul, one_mul]

theorem aevalInProof_51 (p : MvPolynomial (Fin M.dim) ℤ) :
    aeval w (aeval (R := ℤ) M.base p) = aeval (R := ℤ) M.ofDigitsFin p := by
  rw [← AlgHom.comp_apply, comp_aeval]; rfl

theorem aevalEval_2 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    aeval w (q.eval₂ (aeval (R := ℤ) M.base).toRingHom u) =
      q.eval₂ (aeval (R := ℤ) M.ofDigitsFin).toRingHom (aeval w u) := by
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.ofDigitsFin).toRingHom := RingHom.ext M.aevalInProof_51
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact h2

theorem algebraMapEqPolynomial_3 (l : ι) :
    algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) * genInProof_15 w l =
      Polynomial.aeval M.genInProof_12 ((M.num l).map (map (algebraMap ℤ ℚ))) := by
  apply Subtype.val_injective
  have h := M.den_mul l
  rw [evalEqZero_4, RingHom.mem_ker, map_sub, map_mul, aeval_X] at h
  change aeval w (aeval (R := ℤ) M.base M.den) * w l -
    aeval w ((M.num l).eval₂ (aeval (R := ℤ) M.base).toRingHom M.prim) = 0 at h
  rw [aevalInProof_51, aevalEval_2, sub_eq_zero] at h
  rw [IntermediateField.coe_mul, algebraMapEqAeval_6, aeval_map_algebraMap, polynomialEqEval_18, genEqAevalPrim]
  exact h

theorem adjoinEqTop_25 : Algebra.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.genInProof_12} = ⊤ := by
  have hint : IsIntegral (FractionRing (MvPolynomial (Fin M.dim) ℚ)) M.genInProof_12 := M.isIntegralMvPolynomial_4.tower_top
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, eq_top_iff]
  intro x _
  let S := IntermediateField.adjoin (FractionRing (MvPolynomial (Fin M.dim) ℚ)) {M.genInProof_12}
  let T : IntermediateField ℚ (gen w) := S.toSubfield.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have aevalEqEvalEval : ∀ p : Polynomial (MvPolynomial (Fin M.dim) ℚ), Polynomial.aeval M.genInProof_12 p ∈ T := fun p => by
    show _ ∈ S
    rw [← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin M.dim) ℚ))]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hw : ∀ l, genInProof_15 w l ∈ T := fun l => by
    have hd : algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.injectiveAlgebraMap_2.eq_iff,
        ← map_zero (map (algebraMap ℤ ℚ) : MvPolynomial (Fin M.dim) ℤ →+* _),
        (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int).eq_iff]
      exact M.den_ne_zero
    have hm : genInProof_15 w l = Polynomial.aeval M.genInProof_12 ((M.num l).map (map (algebraMap ℤ ℚ))) /
        algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) (map (algebraMap ℤ ℚ) M.den) := by
      rw [eq_div_iff hd, mul_comm, M.algebraMapEqPolynomial_3]
    rw [hm]
    refine div_mem (aevalEqEvalEval _) ?_
    show _ ∈ S
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (gen w)]
    exact IntermediateField.algebraMap_mem _ _
  have hle : gen w ≤ T.map (gen w).val :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact ⟨genInProof_15 w l, hw l, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  show x ∈ S
  exact this ▸ hy

def powerBasisFractionRing : PowerBasis (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  PowerBasis.ofAdjoinEqTop M.isIntegralMvPolynomial_4.tower_top M.adjoinEqTop_25

theorem genIdentity_13 : M.powerBasisFractionRing.gen = M.genInProof_12 := PowerBasis.ofAdjoinEqTop_gen _ _

instance instFiniteDimensionalFractionRing : FiniteDimensional (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  M.powerBasisFractionRing.finite

theorem dimEqMinimal : M.powerBasisFractionRing.dim = M.minimal.natDegree := by
  rw [← PowerBasis.natDegree_minpoly, genIdentity_13,
    minpoly.isIntegrallyClosed_eq_field_fractions' _ M.isIntegralMvPolynomial_4, minpolyIdentity_8,
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), natDegreeEqMinimal]

def order : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w) := Algebra.adjoin _ {M.genInProof_12}

theorem subalgebraEqSubmodule : Subalgebra.toSubmodule M.order =
    Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range M.powerBasisFractionRing.basis) := by
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, order, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    have hpos : 0 < M.polynomialMvPolynomial_52.natDegree := by
      rw [← M.minpolyIdentity_8]; exact minpoly.natDegree_pos M.isIntegralMvPolynomial_4
    have hne1 : M.polynomialMvPolynomial_52 ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hpos; exact lt_irrefl _ hpos
    have hlt := Polynomial.natDegree_modByMonic_lt p M.monicInProof_25 hne1
    rw [natDegreeEqMinimal, ← dimEqMinimal] at hlt
    show Polynomial.aeval M.genInProof_12 p ∈ _
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root M.polynomialEqZero_22, Polynomial.aeval_eq_sum_range' hlt]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩)
    rw [PowerBasis.coe_basis, genIdentity_13]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [PowerBasis.coe_basis, genIdentity_13]
    exact Subalgebra.pow_mem M.order (Algebra.subset_adjoin (Set.mem_singleton _)) (i : ℕ)

theorem linearIndependentMvPolynomial : LinearIndependent (MvPolynomial (Fin M.dim) ℚ) M.powerBasisFractionRing.basis :=
  M.powerBasisFractionRing.basis.linearIndependent.restrict_scalars (fun a b h => IsFractionRing.injective
    (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
      (by simpa only [Algebra.algebraMap_eq_smul_one] using h))

end ModelInProof

namespace MinimalPrimTheory

theorem algebraMapEqC_5 {A F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field F]
    [Algebra A F] [IsFractionRing A F] (c : F)
    (h : ∀ π : A, Prime π → ∃ a : A, ¬π ∣ a ∧ ∃ r, algebraMap A F r = algebraMap A F a * c) :
    ∃ r, algebraMap A F r = c := by
  obtain ⟨u, v, huv, rfl⟩ := IsFractionRing.exists_reduced_fraction A c
  by_cases hvImpl : IsUnit (v : A)
  · obtain ⟨t, ht⟩ := hvImpl
    refine ⟨u * ↑t⁻¹, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
    rw [← map_mul, mul_assoc, ← ht, Units.inv_mul, mul_one]
  · exfalso
    obtain ⟨π, hπ, hValuationLtOne⟩ := WfDvdMonoid.exists_irreducible_factor hvImpl (nonZeroDivisors.coe_ne_zero v)
    have hπ' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    obtain ⟨a, ha, r, hr⟩ := h π hπ'
    have hrv : r * v = a * u := IsFractionRing.injective A F (by
      rw [map_mul, map_mul, hr, mul_assoc, IsLocalization.mk'_spec])
    have hdvd : π ∣ a * u := hrv ▸ dvd_mul_of_dvd_right hValuationLtOne r
    rcases hπ'.dvd_or_dvd hdvd with h1 | h1
    · exact ha h1
    · exact hπ'.not_isUnit (huv h1 hValuationLtOne)

end MinimalPrimTheory

namespace ModelInProof
variable (M : ModelInProof g w)
attribute [local instance] mvPolynomialDim fractionRingMvPolynomial_3

theorem subalgebraToSubmodule_2 : MvPolynomialPrimeCondition (Subalgebra.toSubmodule M.order) := by
  intro x hx
  have hc : ∀ i, ∃ r, algebraMap (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ)) r =
      M.powerBasisFractionRing.basis.repr x i := fun i => by
    refine algebraMapEqC_5 _ fun π hπ => ?_
    obtain ⟨a, ha, hax⟩ := hx π hπ
    refine ⟨a, ha, ?_⟩
    rw [subalgebraEqSubmodule, Submodule.mem_span_range_iff_exists_fun] at hax
    obtain ⟨c, hc⟩ := hax
    refine ⟨c i, ?_⟩
    have h1 := congrArg (fun y => M.powerBasisFractionRing.basis.repr y i) hc
    simp only [← algebraMap_smul (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (c _), ← algebraMap_smul
      (FractionRing (MvPolynomial (Fin M.dim) ℚ)) a, map_smul, Module.Basis.repr_sum_self] at h1
    simpa [Algebra.smul_def] using h1
  choose r hr using hc
  rw [← M.powerBasisFractionRing.basis.sum_repr x, subalgebraEqSubmodule]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← hr i, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end ModelInProof
end Arithmetic.EffectiveAlgebra
