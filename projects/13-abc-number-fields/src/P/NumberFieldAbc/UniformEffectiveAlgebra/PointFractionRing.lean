import P.NumberFieldAbc.UniformEffectiveAlgebra.ArithmeticVariantsCondition

section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveLogDerivatives

namespace CharZeroPointCondition_2

theorem isLocalizationIdentity {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : PointImpl K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def mvPolynomialFractionRing_3 : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem iffIdealQuotient (r : MvPolynomial ι z.A) : mvPolynomialFractionRing_3 z q r = 0 ↔ r ∈ q := by
  simp [mvPolynomialFractionRing_3, Ideal.Quotient.eq_zero_iff_mem]

theorem isFractionRingField (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem injectiveInProof_75 {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((mvPolynomialFractionRing_3 z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (iffIdealQuotient z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((mvPolynomialFractionRing_3 z q).comp C))

def toOverFunctionField : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem isFractionRingLiftAlgebraMapEq (a : z.A) : toOverFunctionField z q hC a = mvPolynomialFractionRing_3 z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem evalIdentity_131 (r : MvPolynomial ι z.A) :
    eval₂ ((toOverFunctionField z q hC).comp z.A.subtype) (fun i => mvPolynomialFractionRing_3 z q (X i)) r = mvPolynomialFractionRing_3 z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [isFractionRingLiftAlgebraMapEq]) fun i => by simp) r

end Field

abbrev idealMvPolynomial_30 : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (idealMvPolynomial_30 z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem isUnitInProof_40 (hq : q ≤ idealMvPolynomial_30 z x) (s : (idealMvPolynomial_30 z x).primeCompl) :
    IsUnit (mvPolynomialFractionRing_3 z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((iffIdealQuotient z q _).mp h))

variable (x) in
theorem isUnitEval (s : (idealMvPolynomial_30 z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def localizationAtPrime_3 (hq : q ≤ idealMvPolynomial_30 z x) : Localization.AtPrime (idealMvPolynomial_30 z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (isUnitInProof_40 z hq)

variable (x) in
def localizationAtPrime_2 : Localization.AtPrime (idealMvPolynomial_30 z x) →+* F :=
  IsLocalization.lift (isUnitEval z x)

theorem ringHomBound_3 (hq : q ≤ idealMvPolynomial_30 z x) : RingHom.ker (localizationAtPrime_3 z hq) ≤
    RingHom.ker (localizationAtPrime_2 z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (idealMvPolynomial_30 z x).primeCompl l
  rw [RingHom.mem_ker, localizationAtPrime_3, isLocalizationIdentity, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((iffIdealQuotient z q a).mp h))
    · exact absurd h (isUnitInProof_40 z hq s).ne_zero
  rw [RingHom.mem_ker, localizationAtPrime_2, isLocalizationIdentity, ha, zero_div]

def pointFractionRing (hq : q ≤ idealMvPolynomial_30 z x) : PointImpl (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (localizationAtPrime_3 z hq).range
  φ := (Ideal.Quotient.lift _ (localizationAtPrime_2 z x) fun _ h =>
      RingHom.mem_ker.mp (ringHomBound_3 z hq h)).comp
    (RingHom.quotientKerEquivRange (localizationAtPrime_3 z hq)).symm.toRingHom

theorem atPrimeMem (hq : q ≤ idealMvPolynomial_30 z x) (l : Localization.AtPrime (idealMvPolynomial_30 z x)) :
    localizationAtPrime_3 z hq l ∈ (pointFractionRing z hq).A :=
  ⟨l, rfl⟩

theorem pointReduceDIteEq (hq : q ≤ idealMvPolynomial_30 z x) (l : Localization.AtPrime (idealMvPolynomial_30 z x)) :
    (pointFractionRing z hq).val (localizationAtPrime_3 z hq l) = localizationAtPrime_2 z x l := by
  simp only [PointImpl.val, atPrimeMem z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (localizationAtPrime_3 z hq)).symm
      ⟨localizationAtPrime_3 z hq l, atPrimeMem z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (localizationAtPrime_2 z x)
      (fun _ h => RingHom.mem_ker.mp (ringHomBound_3 z hq h))
    ((RingHom.quotientKerEquivRange (localizationAtPrime_3 z hq)).symm ⟨localizationAtPrime_3 z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem isLocalizationMk'Surjective (hq : q ≤ idealMvPolynomial_30 z x) : SubmonoidEtaleCoordinatesIsOpenData (pointFractionRing z hq) := by
  rintro _ ⟨l, rfl⟩ hvImpl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (idealMvPolynomial_30 z x).primeCompl l
  rw [pointReduceDIteEq, localizationAtPrime_2, isLocalizationIdentity, div_ne_zero_iff] at hvImpl
  have ha : a ∈ (idealMvPolynomial_30 z x).primeCompl := fun h => hvImpl.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [localizationAtPrime_3, isLocalizationIdentity, inv_div]

end CharZeroPointCondition_2

open CharZeroPointCondition_2 in
theorem injectiveFractionRing : CharZeroPointCondition_2 := by
  intro K F ι _ _ _ _ _ z T x q hq hK hqPImpl hT
  have := hq
  have := isFractionRingField z hK
  have hC := injectiveInProof_75 hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (toOverFunctionField z q hC).toAlgebra
  have logHeightLeFinrank : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => mvPolynomialFractionRing_3 z q (X i)) r = mvPolynomialFractionRing_3 z q r := evalIdentity_131 z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (toOverFunctionField z q hC).toAlgebra,
    fun i => mvPolynomialFractionRing_3 z q (X i), pointFractionRing z hqPImpl, isLocalizationMk'Surjective z hqPImpl, fun f hf => ?_,
        fun i => ?_,
    fun r hr => by rw [logHeightLeFinrank, iffIdealQuotient]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = localizationAtPrime_3 z hqPImpl
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (idealMvPolynomial_30 z x)) (C ⟨f, hf⟩)) := by
      rw [localizationAtPrime_3, IsLocalization.lift_eq]
      exact isFractionRingLiftAlgebraMapEq z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨atPrimeMem z hqPImpl _, ?_⟩
    rw [pointReduceDIteEq, localizationAtPrime_2, IsLocalization.lift_eq]
    simp [PointImpl.val, hf]
  · have e : mvPolynomialFractionRing_3 z q (X i) = localizationAtPrime_3 z hqPImpl
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (idealMvPolynomial_30 z x)) (X i)) := by
      rw [localizationAtPrime_3, IsLocalization.lift_eq]
    change mvPolynomialFractionRing_3 z q (X i) ∈ (pointFractionRing z hqPImpl).A ∧ (pointFractionRing z hqPImpl).val (mvPolynomialFractionRing_3 z q (X i)) = x i
    rw [e]
    refine ⟨atPrimeMem z hqPImpl _, ?_⟩
    rw [pointReduceDIteEq, localizationAtPrime_2, IsLocalization.lift_eq]
    simp
  · have towerImpl : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, isFractionRingLiftAlgebraMapEq,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((iffIdealQuotient z q _).mp ?_)
    rw [← hp, ← logHeightLeFinrank, show (fun t : T => mvPolynomialFractionRing_3 z q (X (t : ι))) =
        (fun i => mvPolynomialFractionRing_3 z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, mvPolynomialFractionRing_3 z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => mvPolynomialFractionRing_3 z q (X i)) := by
      intro r
      rw [← logHeightLeFinrank]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
