module
public import P.ThetaNullHeights.GradedReductionModels.RedCoord
public import P.ThetaNullHeights.GradedReductionModels.PartDerivative

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts.OnBaseAlgebraMapEqInlTheory

open MvPolynomial TrivSqZeroExt

variable (k : Type) [Field k] [CharP k 2]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev sNeToFinset : UltrafilterTendstoTendstoCharZero k where
  Base := MvPolynomial Unit ℤ
  Red := MvPolynomial Unit k
  EtaleCoordinates := Unit
  Func := Unit
  SubfieldWittVectorCondition := Bool
  Frame := Unit
  Coord := Unit
  dim := 1
  order := 0
  maxMaxCandidateOrder := 1
  rank := 1
  red := map (Int.castRingHom k)
  grade := homogeneousSubmodule Unit k
  frame _ := X
  jacobian _ := 1
  naturalInProof_7 := 0
  hRedMemGrade_2 _ := by rw [map_one]; exact isHomogeneous_one Unit k
  integerInProof_5 := 0
  monicConditionFactorial := 0
  integerInProof_2 := 0

noncomputable def mvPolynomialInProof_926 : PartDerivationExpandOnFunData ℤ (X : Unit → MvPolynomial Unit ℤ) 1 where
  part := pderiv
  hPartIdentity _ _ := by simp
  expand b := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp_all [add_smul]
    | mul_X a i ha => simp_all [add_smul, smul_smul, mul_comm]

theorem formForms {B R : Type} [CommRing B] [CommRing R] [CharP R 2] (π : B →+* R) :
    (funcDualNumber π).IsAlgClosedPrimeCondition 1 := fun z γ => by
  have h : ∀ l j, (funcDualNumber π).form l ((subgroupGtArithmeticAction π).formsInProof (z j)) =
      cond l 1 0 * (z j : DualNumber R).snd := fun l j => by
    cases l
    exacts [(zero_mul _).symm, (one_mul _).symm]
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, h]
  ring

noncomputable abbrev cardIdentity : ModelInProof (sNeToFinset k) (MvPolynomial Unit k) where
  carrierInProof_5 := MvPolynomial Unit ℤ
  Lift := Polynomial (MvPolynomial Unit ℤ)
  Total := DualNumber (MvPolynomial Unit k)
  subgroupGtArithmeticAction := subgroupGtArithmeticAction (map (Int.castRingHom k))
  coord := AlgHom.id _ _
  hBaseEqCoord _ := rfl
  smooth := by
    convert Algebra.instFormallySmoothMvPolynomial (R := ℤ) Unit
    exact Subsingleton.elim _ _
  formallySmoothBase := inferInstance
  partDerivative _ := mvPolynomialInProof_926
  funcDualNumber := funcDualNumber _
  formForms := formForms _

noncomputable def mvPolynomialOnFun {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (subgroupGtArithmeticAction π).OnFunMatrixMatrixOnFunData (subgroupGtArithmeticAction π') where
  mvPolynomialInProof_36 := φ
  onFun := dualNumber_11 φ
  matrix := 1
  hOnFunEqAlgebraMap r := by ext <;> simp [algebraMap_eq_inl, dualNumber_11]
  hChartMembership_3 _ _ _ := trivial
  hOnFunEqPole _ := map_one _
  hFieldEqMatrix b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [subgroupGtArithmeticAction, inlIdentity_79, dualNumber_11]

theorem dualNumberPush {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (funcDualNumber π).OnFunFuncCondition (funcDualNumber π') (mvPolynomialOnFun π π' φ) 1 1 :=
  ⟨fun _ => by ext <;> simp [funcDualNumber, mvPolynomialOnFun, dualNumber_11], fun l ω => by
    cases l <;> simp [funcDualNumber, mvPolynomialOnFun, dualNumber_11, BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.push]⟩

noncomputable def evalIff {A : Type} [CommRing A] (V : Type) [CommRing V] (ξ : A →+* V) (τ x : V) :
    MvPolynomial Unit A →+* V := eval₂Hom ξ fun _ => τ * x

theorem evalIffEqPow_3 {A V : Type} [CommRing A] [CommRing V] (ξ : MvPolynomial Unit A →+* V)
    (τ : V) {d : ℕ} {a : MvPolynomial Unit A} (ha : a.IsHomogeneous d) :
    evalIff V (ξ.comp C) τ (ξ (X ())) a = τ ^ d * ξ a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial e r he =>
    obtain rfl : e () = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
    simp [evalIff, monomial_eq, Finsupp.prod_fintype, mul_pow, mul_left_comm]

def polynomialMvPolynomial_81 (d : ℤ) : Set (Polynomial (MvPolynomial Unit ℤ)) :=
  {w | ∃ (m j : ℕ) (b : MvPolynomial Unit ℤ),
    d = m ∧ b.IsHomogeneous m ∧ w = Polynomial.monomial j b}

theorem vMemAddSubgroup_2 (v : Polynomial (MvPolynomial Unit ℤ)) :
    v ∈ AddSubgroup.closure (⋃ d, polynomialMvPolynomial_81 d) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial j b =>
    rw [← sum_homogeneousComponent b, map_sum]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, j, _, rfl, homogeneousComponent_isHomogeneous m b, rfl⟩)

noncomputable def submoduleInProof_332 : (cardIdentity k).subgroupGtArithmeticAction.DegreeAlgebraMapMemAlgebraMapOnFun where
  integerInProof_6 d := {b : MvPolynomial Unit ℤ | ∃ m : ℕ, d = m ∧ b.IsHomogeneous m}
  degree := polynomialMvPolynomial_81
  algebraMap_mem _ b := fun ⟨m, hm, hb⟩ => ⟨m, 0, b, hm, hb, rfl⟩
  hAddSubgroupEqTop_2 := top_unique fun (b : MvPolynomial Unit ℤ) _ => by
    rw [← sum_homogeneousComponent b]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, rfl, homogeneousComponent_isHomogeneous m b⟩)
  hAddSubgroupEqTop := top_unique fun v _ => vMemAddSubgroup_2 v
  hMem_10 _ v _ :=
    AddSubgroup.closure_mono (Set.subset_inter le_rfl fun _ _ => trivial) (vMemAddSubgroup_2 v)
  twist V _ ξ τ := by
    let mvPolynomialInProof_1018 : Polynomial (MvPolynomial Unit ℤ) →+* V := ξ
    refine ⟨Polynomial.eval₂RingHom (evalIff V ((mvPolynomialInProof_1018.comp Polynomial.C).comp C) τ
      (mvPolynomialInProof_1018.comp Polynomial.C (X ()))) (mvPolynomialInProof_1018 Polynomial.X), ?_⟩
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change Polynomial.eval₂ _ _ _ = _ * mvPolynomialInProof_1018 _
    rw [Polynomial.eval₂_monomial, evalIffEqPow_3 _ _ hb, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mul_assoc]

noncomputable def mvPolynomialInProof_707 (t : kˣ) : MvPolynomial Unit k →ₐ[k] MvPolynomial Unit k :=
  aeval fun _ => C (t : k) * X ()

omit [CharP k 2] in
theorem mvPolynomialEqPow_23 (t : kˣ) {d : ℕ} {a : MvPolynomial Unit k} (ha : a.IsHomogeneous d) :
    mvPolynomialInProof_707 k t a = C ((t : k) ^ d) * a := by
  rw [map_pow]
  exact evalIffEqPow_3 (RingHom.id (MvPolynomial Unit k)) (C (t : k)) ha

noncomputable def cardIdentitySubmodule (t : kˣ) : (cardIdentity k).ModelRedGradeData (submoduleInProof_332 k) t where
  toOnFunMatrixMatrixOnFunData := mvPolynomialOnFun (map (Int.castRingHom k)) (map (Int.castRingHom k))
    (mvPolynomialInProof_707 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  redInProof_5 := mvPolynomialInProof_707 k t
  hGradeEqPow _ _ ha := by rw [mvPolynomialEqPow_23 k t ha, smul_eq_C_mul]
  hMvPolynomialEqCoord _ := rfl
  hDegreeMembership := by
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change dualNumber_11 _ (Polynomial.eval₂ _ _ _) = C _ • Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    have h : dualNumber_11 (mvPolynomialInProof_707 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
        DualNumber.eps = DualNumber.eps := by ext1 <;> simp [dualNumber_11]
    rw [h, ← smul_mul_assoc]
    congr 1
    ext1 <;> simp [dualNumber_11, algebraMap_eq_inl, mvPolynomialEqPow_23 k t (hb.map _)]
  compatible := by
    simpa only [zpow_zero, map_one] using dualNumberPush (map (Int.castRingHom k))
      (map (Int.castRingHom k)) (mvPolynomialInProof_707 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  hMatrixEqAlgebraMap := by
    rw [zpow_zero, map_one]
    exact Matrix.det_one

noncomputable abbrev insertLeSpan : GenIndexLocRedData (sNeToFinset k) where
  Gen := MvPolynomial Unit k
  Index := Unit
  Loc _ := MvPolynomial Unit k
  gen := cardIdentity k
  loc _ := cardIdentity k
  res _ :=
    { toOnFunMatrixMatrixOnFunData := mvPolynomialOnFun (map (Int.castRingHom k)) (map (Int.castRingHom k)) (RingHom.id _)
      onBase := RingHom.id _
      hMap_67 := RingHom.id _
      hAlgebraMapIdentity_5 _ := rfl
      hRedEqOnFun _ := by ext1 <;> simp [mvPolynomialOnFun, dualNumber_11]
      hMem_8 _ _ _ := trivial
      hOnBaseEqAlgebraMap _ := rfl
      hMvPolynomialEqCoord _ := rfl
      injectiveMvPolynomial_2 := Function.injective_id
      compatible := dualNumberPush _ _ _
      hMatrixEqAlgebraMap := Matrix.det_one }
  coord_injective := Function.injective_id
  univLeAdd z _ := ⟨z, rfl⟩
  isUnitGen _ := by rw [map_one, map_one]; exact isUnit_one
  split _ := condDualNumber _
  depInProof_18 := submoduleInProof_332 k
  hAlgebraMapMemDep _ i := ⟨1, rfl, isHomogeneous_X ℤ i⟩
  toAlgebraSubtype := cardIdentitySubmodule k

theorem regularInProof {A : Type} [Field A] (x : MvPolynomial Unit k →+* A) :
    (insertLeSpan k).RegularImpl x := by
  refine ⟨(), x, fun _ => rfl, ⟨x.comp ((fstHom k _ _).toRingHom.comp
    (Subalgebra.val ⊤).toRingHom), fun _ => rfl⟩, fun _ => (), ?_⟩
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h₁ : x 1 = 0 := congrFun h true
  simp at h₁

theorem elimCondition_10 {A : Type} [CommRing A] (x : MvPolynomial Unit k →+* A) :
    (insertLeSpan k).ElimCondition_2 x :=
  ⟨Set.univ, Ideal.span_univ, fun _ _ => ⟨(), (algebraMap A _).comp x, fun _ => rfl⟩⟩

end Arithmetic.AbelianHeights.PDerivationLifts.OnBaseAlgebraMapEqInlTheory
