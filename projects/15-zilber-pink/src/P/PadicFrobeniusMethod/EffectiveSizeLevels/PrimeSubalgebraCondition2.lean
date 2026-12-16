import P.PadicFrobeniusMethod.EffectiveSizeLevels.ToLocConstantCoeff
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubalgebraAutSubmoduleMatrix
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A MvPowerSeries IsLocalRing
open FrobeniusMatrices (aevalIdentity_7 isAlgebraicValuation analyticAtGtDet addMemIsUnitNonsingInvIff isUnitOneDiagonal kerRange mulEqSubmodule insertDistinct evalIff_3 derivationSubmoduleIdentity)
open submoduleInProof_18 hiding adjoinEqTop_5
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
abbrev SubalgebraLocCondition_2 {naturalInProof_36 Sₜ} {Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop} (_ : SubgroupTopCondition naturalInProof_36 Sₜ Q) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}
  [Fact p.Prime] (e : padicAlgCl D C p) : Prop := Q e 0
abbrev PrimeSubalgebraCondition {naturalInProof_36 Sₜ} {Q : ∀ (_ : ℕ) {n l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop} (_ : SubalgebraPrimeCondition naturalInProof_36 Sₜ Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p N N' m : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {P Q : Pt e} {Λ : ChevalleyGroups.LtImpl e.l} {h h' h₃ b : FlipCondition e.s.N e.K}
  {r : subringPadicAlgCl e.toLoc} {G G' Γ k k' : FlipCondition e.s.N (SubmoduleSystemMatrixCondition m e.W)} {G₀ γ : FlipCondition e.s.N e.W} {ε : SubmoduleSystemMatrixCondition m e.W →+* e.w.V} {φ : SubmoduleSystemMatrixCondition m e.W →+* SubmoduleSystemMatrixCondition m e.W}
variable (E : ackIterateSuccApply e) (psImpl : PrimeLiftCondition)
include E
theorem isoPhiReplace_2 {matrixMulVec : MvPolynomialTopCondition_26} (nb : PrimeSubalgebraCondition matrixMulVec e.toLoc) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (φ i) : MvPowerSeriesLiftCondition e.H Δ.a (e.subMemSubmodule Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, f3Impl, f4⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.constantCoeffMemSubalgebra
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.toRingHomSubtype Δ.a.φ (.id _) Δ.F Δ.a.G G _ (phiReplace e u.1 f) (valuationLift E Δ)
    ⟨1, (E.K Λ).ackMembership o (factorialMemIdeal mvPolynomialIsHomogeneous E.submoduleSubgroup o.pad.1) Δ.a.φ, (one_mul _).symm⟩ f3Impl (mulNonsingInvCancelRightMulAssoc f4 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (rangeIdentity_7 (liftInProof E) (E.elimBound.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
include psImpl
theorem famEqConstantCoeff_2 {bothIdealIdentity : MvPolynomialTopCondition_14} (sumLeIsNonarchimedean : PrimeSubalgebraCondition bothIdealIdentity e.toLoc) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (w1Impl : e.Wf Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.SubalgebraToSubringCondition h₃ Δ.h)
    {G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)} (wn : submoduleInProof_38 p e.H e.μ Λ G) (w : e.Wf Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, FamImpl p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ PrimrecPrimrecRelCondition e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ polynomialInProof_3 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * padicIntDistinct e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, s3Impl⟩ := sl
  obtain ⟨j, j1Impl, rfl⟩ := E.subInProof_6.1 s2
  have o := Δ.ok.1
  have j2Impl : padicIntDistinct e j ∈ ChevalleyGroups.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (padicIntDistinct e j) (isUnitDet_2 w.1), ← s3Impl]; exact mul_mem (intermediateFieldEqTop_3 e.hH.1 w.1).1 w1Impl.1
  have cm : CommuteIsHomogeneousCondition e.toRingHomSubtype (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := injectiveInProof_11 ((E.overEqLift (adjoinEqTop_4 w.1) w.2.2).1.mul_left_cancel (by
    have := w1Impl.2.2
    rw [s3Impl, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : repEqZero p e.H Δ.a e.toRingHomSubtype constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [comapIdentity psImpl mvPolynomialIsHomogeneous (valuationLift E Δ)]; exact (E.K Λ).ackMembership o E.pderivEqTotalDegree _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := sumLeIsNonarchimedean Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.finrankEqSubmodule.1 (isReducedIdeal E psImpl) fb wn
    ⟨(E.subgroupEquiv_2 (.id _) j1Impl).1.1, fun a b c => diagonalZeroMem j2Impl a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, hRLeY, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.pderivEqTotalDegree y.1).2 Y y
  obtain ⟨_, subalgebraAutSubmoduleMatrix, isUnitMemMaximalIdeal⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, addGt_17 E psImpl a1 ?_, j1Impl, s3Impl⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analyticAtGtDet y2), map_mul]
  exact mul_mem j2Impl ((E.subgroupEquiv_2 (.id _) (subalgebraAutSubmoduleMatrix.aut isUnitMemMaximalIdeal (subalgebraAutSubmoduleMatrix.isOpenMemTarget isUnitMemMaximalIdeal y2 (E.valuationBound ▸ hRLeY))).2).2.2 _)
theorem polynomialMemExistsSingle {matrixMulVec : MvPolynomialTopCondition_26} (nb : PrimeSubalgebraCondition matrixMulVec e.toLoc) {bothIdealIdentity : MvPolynomialTopCondition_14} (sumLeIsNonarchimedean : PrimeSubalgebraCondition bothIdealIdentity e.toLoc) (subIsSymm : ∀ P Q : Pt e, subringInProof_13 P Q → subringInProof_13 Q P) (Δ : ValuationAlgebraMapNatTraceDualData Λ P)
    (m : intermediateFieldMatrix P h b) (sl : e.SubalgebraToSubringCondition h h₃) {G : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)} (wn : submoduleInProof_38 p e.H e.μ Λ G) (w : e.Wf Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : SubmoduleSystemMatrixCondition Δ.m e.W →+* SubmoduleSystemMatrixCondition 1 e.W) (κ : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) (P' : Pt e), DerivationSubmoduleDiagonalCondition e.H Λ κ ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ κ ∧ polynomialInProof_3 0 Λ κ ∧
      distLeAdd (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ subringInProof_13 P P' ∧ P'.a ∈ existsSingle D p 3 ∧ frameInProof P' h₃ b ∧
      PrimeOverCondition Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨k1Impl, s1, w1Impl⟩ := constantCoeffMemSubalgebra E psImpl subIsSymm Δ m
  obtain ⟨ξ, κ, Y, fa, y, polynomialInProof_122, j1Impl, s3Impl⟩ := famEqConstantCoeff_2 (r := r) E psImpl sumLeIsNonarchimedean Δ w1Impl (mulMemMatrix (mulNonsingInvCancelRightMulMem sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, f3Impl, f4⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.constantCoeffMemSubalgebra
  have o := Δ.ok.1
  have K := E.K Λ
  have ackBound_6 : DerivationSubmoduleDiagonalCondition e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := psImpl p 1 _ _ mvPolynomialIsHomogeneous E.valuationInProof_2 (liftInProof E)
  have q := comapIdentity psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1
  have evalEqZero_3 := famInProof_21 K o (E.K ⊤) (phiReplace e u.1 f) ackBound_6 (isoPhiReplace_2 E nb Δ φ) f2 f3Impl f4 le_top z.2.2.1 (z.2.1 _ r.finrankEqSubmodule.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ PrimrecPrimrecRelCondition e.H (subMemSubmodule Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, nilCons (pull K o (E.K ⊤) (phiReplace e u.1 f) ackBound_6 (isoPhiReplace_2 E nb Δ φ) E.pderivEqTotalDegree y.1 y) (subMemSubmodule Δ.c).φ (subMemSubmodule Δ.c).G⟩
  have y1Impl := E.isOpenMemTarget u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (analyticAtGtDet (aevalIdentity_7 ackBound_6 _)))
  obtain ⟨P', r', v⟩ := existsRelativeInequalityAt_2 E.submoduleSubgroup u (subIff_9.1 t.valuationStrictBound_2) (matrixInProof_23 e (h₃ * padicIntDistinct e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : subringInProof_13 P P' := E.trans n (resInProof_10 r' (by
    rw [show comapIffValuation e (Y'.map e.ι) = matrixInProof_23 e (padicIntDistinct e Y') from rfl, ← map_mul (matrixInProof_23 e), Matrix.mul_assoc, ← map_mul (padicIntDistinct e), e1, map_mul (padicIntDistinct e) (_ * _),
      ← Matrix.mul_assoc, ← s3Impl, map_mul (matrixInProof_23 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, isNonarchimedeanFactorial, on⟩ := mulMemExistsSingle_2 v
  have k2Impl : (κ * Δ.k.map ξ).map constantCoeff ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (analyticAtGtDet (E.subgroupEquiv_2 (.id _) y1Impl).1), e1]
    exact mul_mem (mul_mem j1Impl k1Impl) (E.subgroupEquiv_2 (.id _) y1Impl).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, polynomialInProof_122, y.1, subringInProof_140 n' s, isNonarchimedeanFactorial, ?_, ⟨φ, f, evalEqZero_3⟩, E', on, rfl⟩
  obtain ⟨-, b2Impl, F', b3Impl, b4Impl⟩ := evalEqZero_3
  exact ⟨_, E.subInProof_6.2 ⟨_, k2Impl, rfl⟩, kerRange (kerRange b2Impl _) _, mul_mem (adjoinEqTop_4 w.1) ((E.subgroupEquiv_2 (.id _) k2Impl).2.2 _), Δ.c, _, relativeInequalityAtIff v s, φ, _, f,
    ringHomCompAssoc_2 b3Impl _ q, differentiableAtEqToP w.2.2 (mvPolynomialInProof_41 b4Impl _ q)⟩
end PureShimura.PadicFrobenius.Y
