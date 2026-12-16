module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.IntermediateFieldAdjoin

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.Order
open MvPolynomial Arithmetic.V.EffectiveForm

section SchemeSetting
variable (E : FieldCharZeroCharZeroQuotData)

def toGeneralPositionImpl : (MvPolynomial E.τ ℚ) →ₐ[ℚ] gen E.y :=
  aeval fun i => ⟨E.y i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

theorem aevalIdentity_847 (a : (MvPolynomial E.τ ℚ)) : (toGeneralPositionImpl E a : E.K) = aeval E.y a := by
  change (gen E.y).val (toGeneralPositionImpl E a) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp [toGeneralPositionImpl]

theorem injectiveInProof_213 : Function.Injective (toGeneralPositionImpl E) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp E.indep (by rw [← aevalIdentity_847, ← aevalIdentity_847, h])

def fractionRingMvPolynomial_11 : FractionRing (MvPolynomial E.τ ℚ) →+* gen E.y :=
  IsFractionRing.lift (g := (toGeneralPositionImpl E).toRingHom) (injectiveInProof_213 E)

theorem algebraMapIdentity_608 (a : (MvPolynomial E.τ ℚ)) :
    fractionRingMvPolynomial_11 E (algebraMap _ (FractionRing (MvPolynomial E.τ ℚ)) a) = toGeneralPositionImpl E a :=
  IsFractionRing.lift_algebraMap _ _

theorem surjectiveInProof_38 : Function.Surjective (fractionRingMvPolynomial_11 E) := by
  intro f
  let S : Subfield E.K := ((gen E.y).val.toRingHom.comp (fractionRingMvPolynomial_11 E)).fieldRange
  let M : IntermediateField ℚ E.K := S.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
  have hle : gen E.y ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (X i), ?_⟩
    simp [algebraMapIdentity_608, aevalIdentity_847])
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (hle f.2)
  exact ⟨a, Subtype.ext ha⟩

def fractionRingMvPolynomial_8 : FractionRing (MvPolynomial E.τ ℚ) ≃+* gen E.y :=
  RingEquiv.ofBijective (fractionRingMvPolynomial_11 E) ⟨(fractionRingMvPolynomial_11 E).injective, surjectiveInProof_38 E⟩

theorem arithmeticOrderEq (q : FractionRing (MvPolynomial E.τ ℚ)) : fractionRingMvPolynomial_8 E q = fractionRingMvPolynomial_11 E q := rfl

theorem aevalIff_40 (hTR : MvPolynomialTraceCondition) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (subalgebraInProof_16 E.y) (Set.range z))
    (hIntermediateFieldMembership : ∀ l, z l ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (subalgebraInProof_16 E.y) x → aeval E.y D * x ∈ O) {x : E.K} (hx : x ∈ O) :
    (∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
      ∀ w ∈ O, ∀ i, ∃ c ∈ subalgebraInProof_16 E.y, intermediateFieldAdjoin_20 E θ (x * w) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  classical
  have hOL : ∀ v ∈ O, v ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := fun v hvImpl => by
    obtain ⟨a, ha, rfl⟩ := (sumIdentity_98 hO).mp hvImpl
    exact sum_mem fun k _ => mul_mem
      (IntermediateField.algebraMap_mem _ (⟨a k, rMemGen (ha k)⟩ : gen E.y)) (hIntermediateFieldMembership k)
  let iA : Algebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (toGeneralPositionImpl E).toRingHom).toAlgebra
  let fractionRingMvPolynomial_13 : Algebra (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (fractionRingMvPolynomial_8 E).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (toGeneralPositionImpl E a) = algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (fractionRingMvPolynomial_11 E (algebraMap _ _ a))
    rw [algebraMapIdentity_608]
  have : FiniteDimensional (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := by
    have b := (IntermediateField.adjoin.powerBasis hθ).basis.mapCoeffs (fractionRingMvPolynomial_8 E).symm (fun c v => by
      change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (fractionRingMvPolynomial_8 E ((fractionRingMvPolynomial_8 E).symm c)) * v = c • v
      rw [RingEquiv.apply_symm_apply, Algebra.smul_def])
    exact Module.Finite.of_basis b
  have hAevalIdentity_31 : aeval E.y (map (algebraMap ℤ ℚ) D) = aeval E.y D := aeval_map_algebraMap (R := ℤ) (A := ℚ) _ _
  have hValueNonneg_52 : map (algebraMap ℤ ℚ) D ≠ 0 := fun h =>
    hD0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have hsmulImpl : ∀ (a : (MvPolynomial E.τ ℚ)) (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), ((a • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) = aeval E.y a * v := fun a v => by
    rw [Algebra.smul_def, MulMemClass.coe_mul]
    change ((toGeneralPositionImpl E a : gen E.y) : E.K) * v = _
    rw [aevalIdentity_847]
  let valuationSubringInProof_118 : Subalgebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) :=
    { carrier := {v | (v : E.K) ∈ O}
      mul_mem' := fun {a b} ha hb => by simpa using O.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa using O.add_mem ha hb
      algebraMap_mem' := fun a => by
        change ((toGeneralPositionImpl E a : gen E.y) : E.K) ∈ O
        rw [aevalIdentity_847]
        exact rMemO hO (aevalMemElim a) }
  have hFG : valuationSubringInProof_118.toSubmodule.FG := by
    refine ⟨Finset.univ.image fun l => (⟨z l, hIntermediateFieldMembership l⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v hvImpl
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hvImpl
      obtain ⟨l, rfl⟩ := hvImpl
      change z l ∈ O
      rw [← SetLike.mem_coe, hO]
      exact Submodule.subset_span ⟨l, rfl⟩
    · intro v hvImpl
      change (v : E.K) ∈ O at hvImpl
      obtain ⟨a, ha, hva⟩ := (sumIdentity_98 hO).mp hvImpl
      choose c hc using fun k => totalDegreeEqAeval_3 (ha k)
      have hv' : v = ∑ k, c k • (⟨z k, hIntermediateFieldMembership k⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) := by
        apply Subtype.ext
        rw [hva]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsmulImpl, hc]
      rw [hv']
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hAlgebraMapIdentity_64 : ∀ v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (MvPolynomial E.τ ℚ) v → map (algebraMap ℤ ℚ) D • v ∈ valuationSubringInProof_118 := fun v hvImpl => by
    change ((map (algebraMap ℤ ℚ) D • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) ∈ O
    rw [hsmulImpl, hAevalIdentity_31]
    refine hint v v.2 ?_
    obtain ⟨p, hpmImpl, hpe⟩ := hvImpl
    let φ : (MvPolynomial E.τ ℚ) →ₐ[ℚ] subalgebraInProof_16 E.y := (aeval E.y).codRestrict (subalgebraInProof_16 E.y) aevalMemElim
    refine ⟨p.map φ.toRingHom, hpmImpl.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (subalgebraInProof_16 E.y) E.K).comp φ.toRingHom = (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K).comp (algebraMap (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) :=
      RingHom.ext fun a => by
        change aeval E.y a = ((toGeneralPositionImpl E a : gen E.y) : E.K)
        rw [aevalIdentity_847]
    have h := congrArg (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K) hpe
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp] at h
    exact h
  have key := hTR E.τ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) valuationSubringInProof_118 (map (algebraMap ℤ ℚ) D) hFG hValueNonneg_52 hAlgebraMapIdentity_64 ⟨x, hOL x hx⟩ (show _ ∈ valuationSubringInProof_118 from hx)
  have hL : (⟨x, hOL x hx⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) ∈ arithmeticInProof_64 valuationSubringInProof_118 (map (algebraMap ℤ ℚ) D) ↔
      ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u := by
    constructor
    · rintro ⟨-, n, u, hu, hxu⟩
      refine ⟨n, u, hu, ?_⟩
      have h := congrArg (fun v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) => (v : E.K)) hxu
      simp only [SubmonoidClass.coe_pow] at h
      rw [h, hsmulImpl, hAevalIdentity_31]
    · rintro ⟨n, u, hu, hxu⟩
      refine ⟨hx, n, ⟨u, hOL u hu⟩, hu, Subtype.ext ?_⟩
      rw [SubmonoidClass.coe_pow, hsmulImpl, hAevalIdentity_31]
      exact hxu
  have hmapImpl : ∀ q r : FractionRing (MvPolynomial E.τ ℚ), q = r ↔ ((fractionRingMvPolynomial_8 E q : gen E.y) : E.K) = ((fractionRingMvPolynomial_8 E r : gen E.y) : E.K) :=
    fun q r => ⟨fun h => by rw [h], fun h => (fractionRingMvPolynomial_8 E).injective (Subtype.ext h)⟩
  have halg : ∀ a : (MvPolynomial E.τ ℚ), ((fractionRingMvPolynomial_8 E (algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) a) : gen E.y) : E.K) = aeval E.y a :=
    fun a => by rw [arithmeticOrderEq, algebraMapIdentity_608, aevalIdentity_847]
  have hcondImpl : ∀ (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) (i : E.τ), (∃ c : (MvPolynomial E.τ ℚ), Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v *
      algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (pderiv i (map (algebraMap ℤ ℚ) D)) =
        algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (map (algebraMap ℤ ℚ) D * c)) ↔
      ∃ c ∈ subalgebraInProof_16 E.y, intermediateFieldAdjoin_20 E θ v * aeval E.y (pderiv i D) = aeval E.y D * c := by
    intro v i
    have htrImpl : ((fractionRingMvPolynomial_8 E (Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v) : gen E.y) : E.K) = intermediateFieldAdjoin_20 E θ v := by
      rw [Algebra.trace_eq_of_ringEquiv (fractionRingMvPolynomial_8 E) rfl, traceIdentity_43]
    have hpd : aeval E.y (pderiv i (map (algebraMap ℤ ℚ) D)) = aeval E.y (pderiv i D) := by
      rw [pderiv_map, aeval_map_algebraMap]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨aeval E.y c, aevalMemElim c, ?_⟩
      have h := (hmapImpl _ _).mp hc
      simp only [map_mul, IntermediateField.coe_mul, htrImpl, halg] at h
      rw [hpd, hAevalIdentity_31] at h
      exact h
    · rintro ⟨c, hc, hce⟩
      obtain ⟨c', rfl⟩ := totalDegreeEqAeval_3 hc
      refine ⟨c', (hmapImpl _ _).mpr ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, htrImpl, halg]
      rw [hpd, hAevalIdentity_31]
      exact hce
  rw [← hL, key]
  constructor
  · intro h w hw i
    exact (hcondImpl _ i).mp (h ⟨w, hOL w hw⟩ hw i)
  · intro h v hvImpl i
    exact (hcondImpl _ i).mpr (h v hvImpl i)

end SchemeSetting

end Arithmetic.EffectiveAlgebra.Order
