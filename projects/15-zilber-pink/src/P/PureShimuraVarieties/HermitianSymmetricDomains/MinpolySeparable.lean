import P.PureShimuraVarieties.HermitianSymmetricDomains.BoundedDegreeRename
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.HeckeWronskians.Q
open Matrix Complex PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H PureShimura.HeckeWronskians.P
open PureShimura.L (lieInProof_3 lieInProof_6 canonicalHeights)
open PureShimura.AdelicGaloisAction (pderivDivisibility HdImpl)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols)
variable {D : Dt} {α β : FlipCondition D.n ℚ}

theorem isUnitDet_4 (h : D.subsemiringDep D α) : IsUnit α.det := Ne.isUnit fun z =>
  (aevalMemSubmodule h).1.1.ne_zero (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem subsemiringDep_7 (u : IsUnit α.det) (h : L.MvPolynomialIsHomogeneousCondition D.L α) (m : ∀ y ∈ D.X, valuationStrictBound D α y ∈ D.X) : D.subsemiringDep D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem subringEqNorm (h : D.subsemiringDep D α) (y : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D α⁻¹ (valuationStrictBound D α y) = y := by
  rw [← mulIdentity_18, nonsing_inv_mul _ (isUnitDet_4 h)]
  exact (congrArg (· *ᵥ y) L.matrixEqOne).trans (one_mulVec y)
theorem subsemiringDep_2 (h : D.subsemiringDep D α) (h' : D.subsemiringDep D β) : D.subsemiringDep D (α * β) :=
  subsemiringDep_7 (by rw [det_mul]; exact (isUnitDet_4 h).mul (isUnitDet_4 h')) (L.MvPolynomialIsHomogeneousCondition.mul h.2.2.1 h'.2.2.1) fun y m => by
    rw [mulIdentity_18]; exact shiftBoundSubtype h (shiftBoundSubtype h' m)
theorem subsemiringDep_3 (h : D.subsemiringDep D α) : D.subsemiringDep D α⁻¹ :=
  subsemiringDep_7 (isUnit_nonsing_inv_det _ (isUnitDet_4 h)) (L.MvPolynomialIsHomogeneousCondition.fderivIdentity h.2.2.1 (mul_nonsing_inv _ (isUnitDet_4 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (L.bijectiveSubsetMatrix h).2 m
    exact Set.mem_of_eq_of_mem (subringEqNorm h z) a
theorem aIdentity_49 (C : D.BaseBaseIsAlgebraicYData) {δ : memPts D.n} (d : δ ∈ D.subMembership 3) {a : MatrixMvPolynomialCondition D.n ℚ} (h : ∀ x ∈ D.X, HdImpl D x a) : algebraMapIffMul δ *ᵥ a = a := by
  obtain ⟨n, A, -, n0, e, -⟩ := AdelicGaloisAction.existsElimInl a a
  have k : δ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (((C.wf _ _ _ _ ((AdelicGaloisAction.linExpSym C).one' mvPolynomialEqSum d)).2.2.2.2 (((δ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x m => by
      rw [e, show isAdicCompleteIdeal ((n : ℚ) • a) = (n : ℝ) • isAdicCompleteIdeal a from funext fun i => by simp [isAdicCompleteIdeal], mulVec_smul, h x m, smul_zero]) i)
    (Nat.lt_succ_self _))
  have := AdelicGaloisAction.castInProof δ.1 A
  rw [k, e, mulVec_smul] at this
  exact ((AdelicGaloisAction.overEqLift n0).1 this).symm
theorem uEqV_16 {n : ℕ} {J : FlipCondition n ℂ} (h : J.det ≠ 0) {u v : Fin n → ℂ}
    (e : ∀ p, (J.updateRow p u).det = (J.updateRow p v).det) : u = v := by
  have k := mulVec_cramer Jᵀ u
  rw [show cramer Jᵀ u = cramer Jᵀ v from funext fun p => by rw [cramer_transpose_apply, cramer_transpose_apply, e],
    mulVec_cramer, det_transpose] at k
  exact (smul_right_injective _ h k).symm

theorem minpolySeparable_2 (cn : BasisAevalIdentityCondition) (wn : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) : PolynomialNatDegreeCondition := by
  intro D C c k w q α β ⟨⟨a, _⟩, _, a'⟩ ⟨⟨b, _⟩, _, b'⟩ x m e
  have B := (C.base 3 three_pos dvd_rfl).1
  have W := wn D 3 _ _ _ three_pos dvd_rfl B c
  have ho : ∀ i, D.OpensDifferentiableAtToMulData (polynomialMvPolynomial C i) := fun i => (B.differentiableAtGtTop i).1
  obtain ⟨I, hI⟩ := (W x m).2
  have up : ∀ p f, pderivDivisibility c (Function.update (polynomialMvPolynomial C ∘ I) p f) x =
      ((of fun i => jt c (polynomialMvPolynomial C (I i)) x).updateRow p (jt c f x)).det := fun p f =>
    congrArg det (funext fun i => Function.apply_update (fun _ f => jt c f x) (polynomialMvPolynomial C ∘ I) p f i)
  have j1Impl : ∀ i, jt c (HeckeWronskians.sNeMass α k (polynomialMvPolynomial C i)) x = jt c (HeckeWronskians.sNeMass β k (polynomialMvPolynomial C i)) x := fun i => uEqV_16 hI fun p =>
    (up p _).symm.trans ((mul_right_cancel₀ (pow_ne_zero _ hI) (e (I, p, i))).trans (up p _))
  obtain ⟨δ, d, hδ⟩ := (B.sep _ (shiftBoundSubtype a m) _ (shiftBoundSubtype b m)).1 ⟨D.castGt (idealEqFinrank β) x ^ k / D.castGt (idealEqFinrank α) x ^ k,
    div_ne_zero (pow_ne_zero _ (matrixSubmodule_3 cn b m)) (pow_ne_zero _ (matrixSubmodule_3 cn a m)), funext fun i =>
      ((eq_div_iff (pow_ne_zero _ (matrixSubmodule_3 cn b m))).1 (congrFun (j1Impl i) 0)).symm.trans (by
        change C.θ 3 (valuationStrictBound D α x) i / _ * _ = _ / _ * C.θ 3 (valuationStrictBound D α x) i
        ring)⟩
  have hArithmeticActionIdentity_7 : ∀ y, valuationStrictBound D (algebraMapIffMul δ) y = arithmeticAction δ y := congrFun (TorCondition.matrixEqArithmeticAction δ)
  obtain ⟨s, S, hs, mvPolynomialBound_2⟩ : ∃ s, D.subsemiringDep D s ∧ β * s = algebraMapIffMul δ * α ∧ valuationStrictBound D s x = x :=
    ⟨_, subsemiringDep_2 (subsemiringDep_3 b) (subsemiringDep_2 ((canonicalHeights D 3).2 δ (((canonicalHeights D 3).1 δ).1 d).1) a),
      mul_nonsing_inv_cancel_left _ _ (isUnitDet_4 b), by rw [mulIdentity_18, mulIdentity_18, hArithmeticActionIdentity_7, ← hδ, subringEqNorm b]⟩
  refine ⟨δ, d, (mul_one β).symm.trans ((congrArg (β * ·) ?_).trans hs)⟩
  obtain ⟨T, -, t1, t2⟩ := mulIdentity_760 c lieInProof_3 lieInProof_6 (aevalMemSubmodule S) m
  obtain ⟨r, t2⟩ := t2 _ (castGtGt_2 cn S k)
  rw [show matrixInProof_4 s *ᵥ x = x from mvPolynomialBound_2] at t1 t2
  have j2Impl : ∀ i, jt c (HeckeWronskians.sNeMass β k (polynomialMvPolynomial C i)) x = jt c (HeckeWronskians.sNeMass β k (polynomialMvPolynomial C i)) x ᵥ* detEqFromCols _ r _ := fun i =>
    (j1Impl i).symm.trans ((nilConsEq_2 c (fun y n => by
      have e1 := powIdentity_96 cn (α := algebraMapIffMul δ) (k := k) (f := polynomialMvPolynomial C i) a n
      rw [← hs, powIdentity_96 cn S n, subringIdentity_13] at e1
      refine Eq.trans ?_ (e1.symm.trans ((div_eq_mul_one_div _ _).trans (mul_comm _ _)))
      exact congrArg (· / _) (subringIdentity_5 cn (subringGt w i) d (shiftBoundSubtype a n)).symm) m).trans (t2 _ (powGt
        (bijMulVecLinMem c lieInProof_3 lieInProof_6 (aevalMemSubmodule b) (B.differentiableAtGtTop i)).1 (castGtMembership cn _).1 (fun y n => matrixSubmodule_3 cn b n) k)))
  obtain ⟨J, hJImpl⟩ := (W _ (shiftBoundSubtype b m)).2
  have n0 : (of fun i => jt c (HeckeWronskians.sNeMass β k (polynomialMvPolynomial C (J i))) x).det ≠ 0 :=
    (pderivDivisibilityIdentity_2 c lieInProof_3 lieInProof_6 cn b m fun i => ho (J i)).trans_ne (div_ne_zero hJImpl (pow_ne_zero _ (matrixSubmodule_3 cn b m)))
  have o := ((isUnit_iff_isUnit_det _).2 n0.isUnit).mul_left_cancel ((mul_one _).trans (funext fun i => j2Impl (J i) :
    (of fun i => jt c (HeckeWronskians.sNeMass β k (polynomialMvPolynomial C (J i))) x) = (of fun i => jt c (HeckeWronskians.sNeMass β k (polynomialMvPolynomial C (J i))) x) * detEqFromCols _ r _))
  generalize 1 / D.castGt (idealEqFinrank s) x ^ k = z at o
  obtain rfl : 1 = z := (one_apply_eq _).symm.trans (congrFun₂ o 0 0)
  obtain rfl : 1 = T := Matrix.ext fun i j => by simpa [detEqFromCols, one_apply] using congrFun₂ o i.succ j.succ
  obtain ⟨G, -, g2⟩ := finrankIdentity c lieInProof_3 lieInProof_6 m
  have p1 : D.pm x = (matrixInProof_4 s).map ofReal * D.pm x := by
    rw [Matrix.mul_one] at t1
    exact g2.symm.trans ((congrArg (· * G) t1).trans (by rw [Matrix.mul_assoc, g2]))
  have p2 : matrixInProof_4 s * ad D.L ℝ x = ad D.L ℝ x := Matrix.ext fun i j => by
    have matrixInProof_8 : ∀ A B : FlipCondition D.n ℝ, A.map ofReal * B.map ofReal = (A * B).map ofReal := fun A B =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [Dt.pm, Dt.ofRealIdentity_2, L.comapIdentityEqOfRealHom, pow_two, mul_smul_comm, mul_sub, mul_smul_comm, matrixInProof_8, matrixInProof_8, matrixInProof_8] at p1
    have := congrArg im (congrFun₂ (smul_right_injective _ (inv_ne_zero two_ne_zero) p1) i j)
    generalize matrixInProof_4 s * (ad D.L ℝ x * ad D.L ℝ x) = A₁, ad D.L ℝ x * ad D.L ℝ x = A₂, matrixInProof_4 s * ad D.L ℝ x = A₃ at this
    simpa using this.symm
  obtain ⟨⟨U, u1, primrecGtUnpair, wittVector⟩, -⟩ := sp D
  have le : U ⊔ D.cenImpl U ≤ LinearMap.eqLocus s.mulVecLin .id := sup_le ((wittVector x m).1.2 _
    (fun v (h : s *ᵥ v = v) v' (h' : s *ᵥ v' = v') => show s *ᵥ _ = _ from (L.MvPolynomialIsHomogeneousCondition.colIdentity S.2.2.1 v v').trans (by rw [h, h']; rfl))
    fun y ⟨_, v, h⟩ => L.toRMemSubmodule.2 fun φ => (L.matrixIdentity_24 φ s y).symm.trans (congrArg (φ ∘ ·) (by
      rw [← h]; exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) p2)))) fun v h =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnitDet_4 b)) (show β *ᵥ s *ᵥ v = β *ᵥ v by
      rw [mulVec_mulVec, hs, ← mulVec_mulVec, a' v ((primrecGtUnpair v).1 h), b' v ((primrecGtUnpair v).1 h), aIdentity_49 C d ((primrecGtUnpair v).1 h)])
  rw [u1.sup_eq_top] at le
  exact ext_iff_mulVec.2 fun v => (one_mulVec v).trans (le Submodule.mem_top).symm

end PureShimura.HeckeWronskians.Q
