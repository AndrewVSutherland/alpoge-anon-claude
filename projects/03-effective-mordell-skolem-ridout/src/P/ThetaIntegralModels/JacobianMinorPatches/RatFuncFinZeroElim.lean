module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition3
import P.ThetaIntegralModels.JacobianMinorPatches.MvPolynomialRingHom
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition MvPolynomial

private theorem ratFuncEqBot : localizationAwayMap (RatFunc ℚ) (1 : ℤ) = ⊥ := by
  simp [localizationAwayMap]

private noncomputable def ratFunc_68 : ℤ ≃ₐ[ℤ] localizationAwayMap (RatFunc ℚ) (1 : ℤ) :=
  (Algebra.botEquivOfInjective (algebraMap ℤ (RatFunc ℚ)).injective_int).symm.trans
    (Subalgebra.equivOfEq _ _ ratFuncEqBot.symm)

private theorem surjectiveAlgebraMap :
    Function.Surjective (algebraMap ℤ (localizationAwayMap (RatFunc ℚ) (1 : ℤ))) := fun b ↦
  ⟨ratFunc_68.symm b, by
    rw [← ratFunc_68.commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private instance instIsNoetherianRingRatFunc : IsNoetherianRing (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) :=
  isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ _) surjectiveAlgebraMap

private theorem chartEqBot (c : Unit) :
    chartImpl (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c = ⊥ := by
  simp [chartImpl, div_self (RatFunc.X_ne_zero (K := ℚ)), Set.range_const, Algebra.adjoin_singleton_one]

private noncomputable def awayCoordGenEquivMvPolynomial (c : Unit) :
    localizationAwayMap (RatFunc ℚ) (1 : ℤ) ≃ₐ[localizationAwayMap (RatFunc ℚ) (1 : ℤ)]
      chartImpl (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c :=
  ((Subalgebra.equivOfEq _ _ (chartEqBot c)).trans
    (Algebra.botEquivOfInjective Subtype.val_injective)).symm

private theorem surjectiveAlgebraMap_4 (c : Unit) :
    Function.Surjective (algebraMap (localizationAwayMap (RatFunc ℚ) (1 : ℤ))
      (chartImpl (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c)) := fun x ↦
  ⟨(awayCoordGenEquivMvPolynomial c).symm x, by
    rw [← (awayCoordGenEquivMvPolynomial c).commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private theorem transcendentalRatFunc_2 :
    Transcendental (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (RatFunc.X : RatFunc ℚ) := by
  intro h
  have hq : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
    (IsAlgebraic.of_ringHom_of_comp_eq (a := (RatFunc.X : RatFunc ℚ)) (algebraMap ℤ _)
      (RingHom.id _) h surjectiveAlgebraMap Function.injective_id
      (RingHom.ext_int _ _)).ringHom_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id _)
      (algebraMap ℤ ℚ).injective_int (RingHom.ext_int _ _)
  exact RatFunc.transcendental_X (K := ℚ) (by convert hq; exact Subsingleton.elim _ _)

private theorem ratFunc_69 :
    MvPolynomialAevalCondition_11 (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) := by
  intro G hG m
  rw [(algebraicIndependent_unique_type_iff.2 transcendentalRatFunc_2).eq_zero_of_aeval_eq_zero
    G hG]
  simp

private theorem iteratedPreimageEqSubmodule (m : ℕ) :
    iteratedPreimage (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m =
      Submodule.span _ {RatFunc.X ^ m} := by
  rw [iteratedPreimage, Set.range_const, Submodule.span_pow, Set.singleton_pow]

private noncomputable def iteratedPreimageRatFunc (m : ℕ) :
    iteratedPreimage (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m
      ≃ₗ[localizationAwayMap (RatFunc ℚ) (1 : ℤ)] localizationAwayMap (RatFunc ℚ) (1 : ℤ) :=
  (LinearEquiv.ofEq _ _ (iteratedPreimageEqSubmodule m)).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ _ (pow_ne_zero m RatFunc.X_ne_zero)).symm

private theorem oneIdentity_348 {m : ℕ}
    (s : iteratedPreimage (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m)
    (hs : (s : RatFunc ℚ) = RatFunc.X ^ m) : iteratedPreimageRatFunc m s = 1 := by
  rw [iteratedPreimageRatFunc, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext
  simp [hs]

private noncomputable def ratFunc_73 :
    DerivDerivationVolumeMinorData (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) Unit 0 fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) where
  deriv j := j.elim0
  carrierInProof_2 _ j := j.elim0
  volume := 1
  minor _ := 1
  hAlgebraMapEqVolume _ := by simp
  hIdealEqTop := by simp
  wronskian _ _ := by
    convert Submodule.zero_mem _ using 1
  gradient _ _ := by
    convert Submodule.zero_mem _ using 1

private theorem ratFunc_80 (c : Unit) : ratFunc_73.ChartDerivCondition c := by
  intro m u v _
  have := KaehlerDifferential.subsingleton_of_surjective _ _ (surjectiveAlgebraMap_4 c)
  exact Subsingleton.elim _ _

private theorem smoothRatFunc (c : Unit) :
    Algebra.Smooth (localizationAwayMap (RatFunc ℚ) (1 : ℤ))
      (chartImpl (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c) :=
  Algebra.Smooth.of_equiv (awayCoordGenEquivMvPolynomial c)

private theorem formallySmoothRatFunc : Algebra.FormallySmooth ℤ (localizationAwayMap (RatFunc ℚ) (1 : ℤ)) :=
  Algebra.FormallySmooth.of_equiv ratFunc_68

private noncomputable def ratFunc_64 (h : UniformCechExactness.IsNoetherianRingLinearOrderCondition) :
    OpenFrameMemberRedData ℤ (RatFunc ℚ) 0 where
  carrierInProof_3 := Unit
  carrierInProof_4 := Unit
  Open := Unit
  SubfieldWittVectorCondition := Unit
  Frame := Empty
  Member := Empty
  injective := (algebraMap ℤ (RatFunc ℚ)).injective_int
  scale := RingHom.id _
  exists_sum r := ⟨1, fun d ↦ if d = 0 then r else 0, fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*], by simp⟩
  coord _ := RatFunc.X
  valueNeZero_16 _ := RatFunc.X_ne_zero
  hScaleEqCoord _ := rfl
  origin := ()
  den _ := 1
  den_ne_zero _ := one_ne_zero
  hScaleEqAlgebraMap _ := ⟨0, by simp⟩
  deriv j := j.elim0
  carrierInProof_2 _ j := j.elim0
  volume := 1
  minor _ := 1
  naturalInProof_5 := 0
  integerInProof_2 := 0
  hScaleEqDeriv j := j.elim0
  hScaleEqPow _ j := j.elim0
  hScaleEqVolume := by simp
  denCoord _ := ratFunc_73
  hDenCoordEqDeriv _ j := j.elim0
  hDenCoordIdentity _ := rfl
  hDenCoordEqVolume _ := rfl
  hDenCoordEqAlgebraMap _ _ := (map_one _).symm
  smooth _ := smoothRatFunc
  faithful _ := ratFunc_80
  submoduleIdentity _ := ratFunc_69
  order := (ringHomBound_4 h (fun _ ↦ RatFunc.X_ne_zero) ratFunc_69
    smoothRatFunc).choose
  evalEqZero_6 _ := (ringHomBound_4 h (fun _ ↦ RatFunc.X_ne_zero) ratFunc_69
    smoothRatFunc).choose_spec
  rank := 0
  projective _ := .of_equiv' (iteratedPreimageRatFunc _).symm
  finrank_eq _ := by rw [(iteratedPreimageRatFunc _).finrank_eq, Module.finrank_self]
  mvPolynomialIteratedPreimage _ _ := 1
  monicConditionFactorial := 0
  redInProof_4 _ _ := by simp
  form _ _ := (iteratedPreimageRatFunc _).toLinearMap
  hFormEqAlgebraMap _ _ _ := by
    rw [map_one]
    exact oneIdentity_348 _ (by simp [depInProof_12])
  hIteratedPreimageEqForm _ := ⟨fun _ ↦ (iteratedPreimageRatFunc _).symm 1, fun t ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, LinearEquiv.coe_coe, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  supportLeLog := 1
  independent _ _ _ _ _ := ⟨fun b ↦ b.elim0, linearIndependent_empty_type⟩
  exists_point _ _ _ x := ⟨x.comp ((awayCoordGenEquivMvPolynomial ()).symm : _ →+* _), fun b ↦ by simp⟩
  frame f := f.elim
  jacobian f := f.elim
  naturalInProof_7 := 0
  hScaleEqAlgebraMap_2 f := f.elim
  hScaleEqAlgebraMap_3 f := f.elim
  formallySmoothBase _ := by
    convert formallySmoothRatFunc
    exact Subsingleton.elim _ _
  partDerivative _ f := f.elim

private noncomputable def ratFunc_32 (h : UniformCechExactness.IsNoetherianRingLinearOrderCondition) (k : Type) [Field k] :
    (ratFunc_64 h).NumberFieldFinrankCondition k where
  Red := MvPolynomial Empty k
  red := Int.castRingHom _
  grade := homogeneousSubmodule Empty k
  submoduleIdentity := MvPolynomial.gradedAlgebra
  hAdjoinEqTop := eq_top_iff.2 fun p _ ↦ by
    obtain ⟨a, rfl⟩ := C_surjective Empty p
    exact (Algebra.adjoin k _).algebraMap_mem a
  hRedMemGrade d r hr := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hx : algebraMap ℤ (RatFunc ℚ) r ≠ 0 := by simpa using hr0
    have h2 : (2 : RatFunc ℚ) ^ d = 1 := mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm)
    have hd : 2 ^ d = 1 := by exact_mod_cast h2
    obtain rfl : d = 0 := by simpa using hd
    change (r : MvPolynomial Empty k) ∈ homogeneousSubmodule Empty k 0
    rw [mem_homogeneousSubmodule, ← map_intCast (C : k →+* MvPolynomial Empty k)]
    exact isHomogeneous_C Empty (r : k)
  hValueNeZero_8 := by simp [ratFunc_64]
  hRedNeZero_2 _ := by simp [ratFunc_64]
  hRedNeZero f := f.elim
  qMemAlgebraMap u v _ hu := by simpa [ratFunc_64] using (hu ()).choose_spec
  regular := by
    intro i L _ _ _ _ _ a c
    have h1 : (⟨_, chartMembership (ratFunc_64 h).coord a c⟩ :
        chartImpl (localizationAwayMap (RatFunc ℚ) ((ratFunc_64 h).den i)) (ratFunc_64 h).coord c) = 1 :=
      Subtype.ext (div_self RatFunc.X_ne_zero)
    rw [h1, ← Algebra.TensorProduct.one_def]
    exact one_mem _

theorem ratFuncFinZeroElim : ArithmeticAbelianHeightsCondition_275 := fun h ↦
  ⟨ratFunc_64 h, (), finZeroElim, mul_one 1, fun k _ ↦ ⟨ratFunc_32 h k⟩⟩

end Arithmetic.AbelianHeights.MinorPatches
