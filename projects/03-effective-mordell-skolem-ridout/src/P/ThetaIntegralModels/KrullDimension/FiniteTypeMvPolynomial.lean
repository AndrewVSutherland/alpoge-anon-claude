module
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

open MvPolynomial DirectSum IsLocalization

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {σ : Type} (w : σ → ℕ)

private noncomputable def mvPolynomialInProof_969 (c : ℚ) : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  (toAlgebra ℚ (fun m ↦ weightedHomogeneousSubmodule ℚ w m)
    (fun m ↦ c ^ m • (weightedHomogeneousSubmodule ℚ w m).subtype)
    (by simp [SetLike.coe_gOne])
    (fun a b ↦ by
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, SetLike.coe_gMul, pow_add]
      rw [smul_mul_smul_comm])).comp
    (decomposeAlgEquiv (weightedHomogeneousSubmodule ℚ w)).toAlgHom

private lemma mvPolynomialEqPow_9 (c : ℚ) {m : ℕ} {P : MvPolynomial σ ℚ}
    (hP : P.IsWeightedHomogeneous w m) : mvPolynomialInProof_969 w c P = c ^ m • P := by
  have hmem : P ∈ weightedHomogeneousSubmodule ℚ w m := hP
  simp only [mvPolynomialInProof_969, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    decomposeAlgEquiv_apply, decompose_of_mem _ hmem, toAlgebra_apply]
  exact toSemiring_of
    (fun i ↦ (c ^ i • (weightedHomogeneousSubmodule ℚ w i).subtype).toAddMonoidHom) _ _ m _

private lemma supportEqP_3 (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm ↦ h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private lemma mvPolynomialEqSupport_30 (c : ℚ) (P : MvPolynomial σ ℚ) :
    mvPolynomialInProof_969 w c P = ∑ m ∈ P.support.image (Finsupp.weight w),
      c ^ m • weightedHomogeneousComponent w m P := by
  conv_lhs => rw [← supportEqP_3 w P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ mvPolynomialEqPow_9 w c
    (weightedHomogeneousComponent_isWeightedHomogeneous m P)

private lemma mvPolynomialEqP_7 {c : ℚ} (hc : c ≠ 0) (P : MvPolynomial σ ℚ) :
    mvPolynomialInProof_969 w c (mvPolynomialInProof_969 w c⁻¹ P) = P := by
  have h : (mvPolynomialInProof_969 w c).comp (mvPolynomialInProof_969 w c⁻¹) = AlgHom.id ℚ _ := by
    ext s
    have hX := isWeightedHomogeneous_X ℚ w s
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
      mvPolynomialEqPow_9 w _ hX, map_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_smul]
  exact DFunLike.congr_fun h P

variable (𝔭 : Ideal (MvPolynomial σ ℚ)) in
private def conductorImpl : Ideal (MvPolynomial σ ℚ) where
  carrier := {P | ∀ y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭), IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y →
    IsInteger (MvPolynomial σ ℚ ⧸ 𝔭) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) * y)}
  add_mem' {P Q} hP hQ y hy := by
    simpa [add_mul] using isInteger_add (hP y hy) (hQ y hy)
  zero_mem' y _ := by simpa using isInteger_zero
  smul_mem' Q P hP y hy := by
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
    exact isInteger_mul ⟨_, rfl⟩ (hP y hy)

private lemma algebraMapIdentity_308 (𝔭 : Ideal (MvPolynomial σ ℚ)) (q : ℚ) :
    algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (C q)) =
      algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) q := by
  rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
  rfl

private lemma uMembership_19 (hV : InfiniteSubmoduleCondition) {V : Type} [AddCommGroup V]
    [Module ℚ V] (U : Submodule ℚ V) (T : Finset ℕ) (x : ℕ → V)
    (hx : ∀ c : ℚ, c ≠ 0 → ∑ m ∈ T, c ^ m • x m ∈ U) : ∀ m ∈ T, x m ∈ U := by
  intro m hm
  have := hV ℚ V U (T.image (↑)) (fun i ↦ x i.toNat) (fun c hc ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    simpa using hx c hc) m (Finset.mem_image_of_mem _ hm)
  simpa using this

section ModelRedGradeData

variable {w} {𝔭 : Ideal (MvPolynomial σ ℚ)}
  (hWeightedHomogeneousComponent : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hWeightedHomogeneousComponent

private lemma mvPolynomialMembership_66 (c : ℚ) {P : MvPolynomial σ ℚ} (hP : P ∈ 𝔭) :
    mvPolynomialInProof_969 w c P ∈ 𝔭 := by
  rw [mvPolynomialEqSupport_30]
  exact Ideal.sum_mem _ fun m _ ↦ Submodule.smul_of_tower_mem _ _ (hWeightedHomogeneousComponent P hP m)

private noncomputable def mvPolynomialInProof_848 (c : ℚ) :
    MvPolynomial σ ℚ ⧸ 𝔭 →ₐ[ℚ] MvPolynomial σ ℚ ⧸ 𝔭 :=
  Ideal.quotientMapₐ 𝔭 (mvPolynomialInProof_969 w c) fun _ hP ↦ mvPolynomialMembership_66 hWeightedHomogeneousComponent c hP

private lemma mvPolynomialEqIdeal_4 (c : ℚ) (P : MvPolynomial σ ℚ) :
    mvPolynomialInProof_848 hWeightedHomogeneousComponent c (Ideal.Quotient.mk 𝔭 P) = Ideal.Quotient.mk 𝔭 (mvPolynomialInProof_969 w c P) :=
  rfl

private lemma mvPolynomialEqA_2 {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    mvPolynomialInProof_848 hWeightedHomogeneousComponent c (mvPolynomialInProof_848 hWeightedHomogeneousComponent c⁻¹ a) = a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mvPolynomialEqIdeal_4, mvPolynomialEqIdeal_4, mvPolynomialEqP_7 w hc]

private lemma injectiveMvPolynomial_14 {c : ℚ} (hc : c ≠ 0) :
    Function.Injective (mvPolynomialInProof_848 hWeightedHomogeneousComponent c) := by
  refine Function.LeftInverse.injective (g := mvPolynomialInProof_848 hWeightedHomogeneousComponent c⁻¹) fun a ↦ ?_
  simpa using mvPolynomialEqA_2 hWeightedHomogeneousComponent (inv_ne_zero hc) a

variable [𝔭.IsPrime]

private noncomputable def fractionRingMvPolynomial_9 {c : ℚ} (hc : c ≠ 0) :
    FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (mvPolynomialInProof_848 hWeightedHomogeneousComponent c).toRingHom)
    fun _ _ hab ↦ injectiveMvPolynomial_14 hWeightedHomogeneousComponent hc (IsFractionRing.injective _
      (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) hab)

private lemma algebraMapIdentity_510 {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    fractionRingMvPolynomial_9 hWeightedHomogeneousComponent hc (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) a) =
      algebraMap _ _ (mvPolynomialInProof_848 hWeightedHomogeneousComponent c a) :=
  IsFractionRing.lift_algebraMap _ _

private lemma invNeZeroEqY {c : ℚ} (hc : c ≠ 0) (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :
    fractionRingMvPolynomial_9 hWeightedHomogeneousComponent hc (fractionRingMvPolynomial_9 hWeightedHomogeneousComponent (inv_ne_zero hc) y) = y := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ ⧸ 𝔭) y
  simp only [map_div₀, algebraMapIdentity_510, mvPolynomialEqA_2 hWeightedHomogeneousComponent hc]

private lemma isIntegralMvPolynomial_6 {c : ℚ} (hc : c ≠ 0)
    {y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)} (hy : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (fractionRingMvPolynomial_9 hWeightedHomogeneousComponent hc y) :=
  hy.map_of_comp_eq (mvPolynomialInProof_848 hWeightedHomogeneousComponent c).toRingHom (fractionRingMvPolynomial_9 hWeightedHomogeneousComponent hc)
    (RingHom.ext fun a ↦ (algebraMapIdentity_510 hWeightedHomogeneousComponent hc a).symm)

private lemma mvPolynomialMemConductor {c : ℚ} (hc : c ≠ 0) {P : MvPolynomial σ ℚ}
    (hP : P ∈ conductorImpl 𝔭) : mvPolynomialInProof_969 w c P ∈ conductorImpl 𝔭 := by
  intro y hy
  obtain ⟨s, hs⟩ := hP _ (isIntegralMvPolynomial_6 hWeightedHomogeneousComponent (inv_ne_zero hc) hy)
  refine ⟨mvPolynomialInProof_848 hWeightedHomogeneousComponent c s, ?_⟩
  have := congrArg (fractionRingMvPolynomial_9 hWeightedHomogeneousComponent hc) hs
  rwa [algebraMapIdentity_510, map_mul, algebraMapIdentity_510, invNeZeroEqY,
    mvPolynomialEqIdeal_4] at this

end ModelRedGradeData

theorem finiteTypeMvPolynomial : ArithmeticAbelianHeightsCondition_407 := by
  intro onePointData hV σ _ w 𝔭 _ hWeightedHomogeneousComponent x hx
  have : Algebra.FiniteType ℚ (MvPolynomial σ ℚ ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ ℚ 𝔭) (Ideal.Quotient.mkₐ_surjective ℚ 𝔭)
  have hfin := (onePointData ℚ (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).1
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨⟨b, hb⟩, hbt⟩ := exist_integer_multiples (nonZeroDivisors (MvPolynomial σ ℚ ⧸ 𝔭)) t
    (fun y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) ↦
      (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))
  have hIntegralClosureMvPolynomial (y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :
      IsInteger (MvPolynomial σ ℚ ⧸ 𝔭)
        (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) b * (y : FractionRing _)) := by
    have hy : y ∈ Submodule.span _ (t : Set _) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => simpa [Algebra.smul_def] using hbt z hz
    | zero => simpa using isInteger_zero
    | add z z' _ _ h h' => simpa [mul_add] using isInteger_add h h'
    | smul r z _ h =>
      rw [Subalgebra.coe_smul, mul_smul_comm]
      exact isInteger_smul h
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hB : B ∈ conductorImpl 𝔭 := fun y hy ↦ hIntegralClosureMvPolynomial ⟨y, hy⟩
  have hWeightedHomogeneousComponent_2 : B ∉ 𝔭 := fun h ↦
    nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hcomp := uMembership_19 hV ((conductorImpl 𝔭).restrictScalars ℚ)
    (B.support.image (Finsupp.weight w)) (fun m ↦ weightedHomogeneousComponent w m B)
    fun c hc ↦ by
      rw [← mvPolynomialEqSupport_30]
      exact mvPolynomialMemConductor hWeightedHomogeneousComponent hc hB
  obtain ⟨d, hdT, hSupportImage⟩ : ∃ d ∈ B.support.image (Finsupp.weight w),
      weightedHomogeneousComponent w d B ∉ 𝔭 := by
    by_contra! h
    exact hWeightedHomogeneousComponent_2 (supportEqP_3 w B ▸ Ideal.sum_mem _ h)
  set h := weightedHomogeneousComponent w d B
  have hHEqEval : h.IsWeightedHomogeneous w d := weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have ha0 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      fun h0 ↦ hSupportImage (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨s₀, hs₀⟩ := hcomp d hdT x hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have hxe : x = ∑ m ∈ P.support.image (Finsupp.weight w),
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h) := by
    rw [← Finset.sum_div, ← map_sum, ← map_sum, supportEqP_3, hs₀,
      mul_div_cancel_left₀ _ ha0]
  refine ⟨h, d, hHEqEval, hSupportImage, P.support.image (Finsupp.weight w),
    fun m ↦ weightedHomogeneousComponent w m P,
    fun m ↦ weightedHomogeneousComponent_isWeightedHomogeneous _ _, hxe, ?_⟩
  let U : Submodule ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    { carrier := {z | IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) z}
      add_mem' := IsIntegral.add
      zero_mem' := isIntegral_zero
      smul_mem' := fun q z hz ↦ by
        change IsIntegral _ (q • z)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
        exact isIntegral_algebraMap.mul hz }
  refine uMembership_19 hV U _ _ fun c hc ↦ ?_
  have key : ∑ m ∈ P.support.image (Finsupp.weight w), c ^ m •
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h)) = c ^ d • fractionRingMvPolynomial_9 hWeightedHomogeneousComponent hc x := by
    have hc' : algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) c ≠ 0 := (map_ne_zero _).2 hc
    rw [hxe, map_sum]
    simp only [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_div₀, algebraMapIdentity_510, algebraMapIdentity_510, mvPolynomialEqIdeal_4,
      mvPolynomialEqIdeal_4, mvPolynomialEqPow_9 w c hHEqEval,
      mvPolynomialEqPow_9 w c
        (weightedHomogeneousComponent_isWeightedHomogeneous m P), smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, algebraMapIdentity_308, map_pow]
    field_simp
  exact key ▸ U.smul_mem _ (isIntegralMvPolynomial_6 hWeightedHomogeneousComponent hc hx)

end Arithmetic.AbelianHeights.SubringCarrier
