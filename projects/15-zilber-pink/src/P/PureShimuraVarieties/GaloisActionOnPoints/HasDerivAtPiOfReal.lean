import P.PureShimuraVarieties.GaloisActionOnPoints.RelativeInequalityAt
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.PureShimuraVarieties.HermitianSymmetricDomains.SummableGtExp

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable {D : Dt} {e : FlipCondition D.n ℝ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem spanIff (a w : MatrixMvPolynomialCondition D.n ℂ) : (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w).trace = 0 := by
  have u := (detNeZero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (isKillingDistinct D.L ℂ)⁻¹).trace) (show (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w)ᵀ * isKillingDistinct D.L ℂ =
      isKillingDistinct D.L ℂ * -(ad D.L ℂ w * (ad D.L ℂ a * ad D.L ℂ a)) by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad D.L ℂ w)ᵀ * (ad D.L ℂ a)ᵀ * mulIdentity_13 (L := D.L) a -
      (ad D.L ℂ w)ᵀ * mulIdentity_13 (L := D.L) a * ad D.L ℂ a + mulIdentity_13 (L := D.L) w * ad D.L ℂ a * ad D.L ℂ a)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose] at this
  rw [trace_mul_cycle (isKillingDistinct D.L ℂ), nonsing_inv_mul _ u, one_mul, trace_neg, trace_mul_comm (ad D.L ℂ w)] at this
  linear_combination this / 2
theorem singleEqComapIdentity {n : ℕ} (i : Fin n) : (Pi.single i 1 : MatrixMvPolynomialCondition n ℂ) = comapIdentity (Pi.single i 1) := funext fun j => by
  simp [comapIdentity, Pi.single_apply, apply_ite ofReal]
theorem hasDerivAtGtAdd_3 {u v : ℝ → MatrixMvPolynomialCondition D.n ℂ} {u' v' : MatrixMvPolynomialCondition D.n ℂ} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => ad D.L ℂ (u t) *ᵥ v t) (ad D.L ℂ u' *ᵥ v 0 + ad D.L ℂ (u 0) *ᵥ v') 0 := hasDerivAt_pi.2 fun i => by
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul_const _).fun_mul (hasDerivAt_pi.1 b j)
theorem detLog {P : MatrixMvPolynomialCondition D.n ℂ → Prop} (k : ∀ᶠ x in 𝓝[D.X] y, P (comapIdentity x)) (Z : MatrixMvPolynomialCondition D.n ℝ) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧
    ∃ u : ℝ → MatrixMvPolynomialCondition D.n ℂ, u 0 = comapIdentity x ∧ HasDerivAt u (ad D.L ℂ (comapIdentity Z) *ᵥ comapIdentity x) 0 ∧ ∀ᶠ t in 𝓝 0, P (u t) :=
  (Eventually.and self_mem_nhdsWithin (eventually_eventually_nhdsWithin.2 k)).mono fun x m =>
    ⟨m.1, fun t => comapIdentity (exp (t • ad D.L ℝ Z) *ᵥ x), by simp, (derivationRatFunc_2 _ x (ofRealAmToLinearMap _)).congr_deriv (comapIdentityIdentity_4 Z x).symm,
      (tendsto_nhdsWithin_iff.2 ⟨((continuousGtExp _).matrix_mulVec continuous_const).tendsto' 0 x (by simp),
        .of_forall fun t => by rw [← matrixMapSmulEq]; exact expMembership _ m.1⟩).eventually m.2⟩
variable (y) in
def diagonalFMembershipDiagonal : Set (MatrixMvPolynomialCondition D.n ℂ) := {w | ∀ᶠ x in 𝓝[D.X] y, -I • ad D.L ℂ (comapIdentity x) *ᵥ w + ad D.L ℂ (comapIdentity x) *ᵥ ad D.L ℂ (comapIdentity x) *ᵥ w = 0}
theorem comapIdentityMembership_2 (Z : MatrixMvPolynomialCondition D.n ℝ) : ∀ w ∈ diagonalFMembershipDiagonal y, ad D.L ℂ (comapIdentity Z) *ᵥ w ∈ diagonalFMembershipDiagonal y := fun w m =>
  (detLog (P := fun u => -I • ad D.L ℂ u *ᵥ w + ad D.L ℂ u *ᵥ ad D.L ℂ u *ᵥ w = 0) m Z).mono fun x ⟨_, u, u0, d, k⟩ => by
    have d1 := hasDerivAtGtAdd_3 d (hasDerivAt_const 0 w)
    have := ((d1.fun_const_smul (-I)).fun_add (hasDerivAtGtAdd_3 d d1)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq k)
    have z := congrArg (ad D.L ℂ (comapIdentity Z) *ᵥ ·) k.self_of_nhds
    simp only [u0, mulIdentity_3, sub_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero, mulVec_sub, mulVec_add, mulVec_smul] at this z
    linear_combination (norm := module) z - this
theorem comapIdentityMembership_4 {g : FlipCondition D.n ℂ} (a : N.IsUnitCondition D g) (k : ∀ᶠ x in 𝓝[D.X] y, N.ComapIdentitySubmoduleCondition D g x x) (Z : MatrixMvPolynomialCondition D.n ℝ) :
    g *ᵥ comapIdentity Z - comapIdentity Z ∈ diagonalFMembershipDiagonal y := by
  refine (detLog (P := fun u => I • ad D.L ℂ u *ᵥ (u - g *ᵥ u) = -(u - g *ᵥ u)) (k.mono fun x m => ?_) Z).mono
    fun x ⟨m, u, u0, d, k⟩ => ?_
  · rw [← smul_mulVec]
    exact mvPolynomialInProof_6.wt (comapIdentity_5 (yMemPts m.1)) (by rw [mvPolynomialInProof_6, ← comapIdentityIdentity_2]; exact m.2)
  have d1 : HasDerivAt (fun t => u t - g *ᵥ u t) (_ - g *ᵥ ad D.L ℂ (comapIdentity Z) *ᵥ comapIdentity x) 0 :=
    d.fun_sub (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 d j).const_mul (g i j))
  have t := ((hasDerivAtGtAdd_3 d d1).fun_const_smul I).unique (d1.fun_neg.congr_of_eventuallyEq k)
  have z := k.self_of_nhds
  rw [u0] at z t
  have l := congrArg (· *ᵥ (g *ᵥ comapIdentity Z - comapIdentity Z)) (finitePlaceLeInfinitePlace (comapIdentity_5 (yMemPts m)) (W := ad D.L ℂ (comapIdentity x - g *ᵥ comapIdentity x)) (by
    rw [← mulIdentity_152, homogeneousComponentEqBind, smul_mulVec, z, matrixMapNegEq])).2.1
  have r : I • ad D.L ℂ (comapIdentity x) *ᵥ ad D.L ℂ (g *ᵥ comapIdentity Z - comapIdentity Z) *ᵥ g *ᵥ comapIdentity x = -(ad D.L ℂ (g *ᵥ comapIdentity Z - comapIdentity Z) *ᵥ g *ᵥ comapIdentity x) := by
    have z := congrArg (ad D.L ℂ (comapIdentity Z) *ᵥ ·) z
    simp only [mulIdentity_3, subIdentity, MvPolynomialIsHomogeneousCondition.colIdentity a.2, sub_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_neg] at t z ⊢
    linear_combination (norm := module) z - t
  generalize g *ᵥ comapIdentity Z - comapIdentity Z = w at l r ⊢
  rw [show ad D.L ℂ w *ᵥ g *ᵥ comapIdentity x = ad D.L ℂ (comapIdentity x - g *ᵥ comapIdentity x) *ᵥ w - ad D.L ℂ (comapIdentity x) *ᵥ w by
    rw [subIdentity, sub_mulVec, mulVecDotProductEq w]; abel] at r
  have r := congrArg (ad D.L ℂ (comapIdentity x) *ᵥ ·) r
  have c := congrArg (· *ᵥ w) (comapIdentityIdentity (yMemPts m))
  simp only [noncommRing_2, homogeneousComponentEqBind, smul_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, zero_mulVec, mulVec_sub, mulVec_neg, pow_three,
    neg_mulVec] at l r c
  generalize ad D.L ℂ (comapIdentity x - g *ᵥ comapIdentity x) *ᵥ w = q at l r
  have l' := (smul_eq_zero.1 (show (2⁻¹ * I) • (ad D.L ℂ (comapIdentity x) *ᵥ q + I • ad D.L ℂ (comapIdentity x) *ᵥ ad D.L ℂ (comapIdentity x) *ᵥ q) = 0 by
    linear_combination (norm := module) l)).resolve_left (by simp)
  linear_combination (norm := module) l' - r - I • c

variable (h : SubmoduleSpanCondition_4 D e)
include h
theorem subalgebraMatrixOfReal : subalgebraMatrix D (e.map ofReal) := (ofRealIdentity_6 h).map ofRealHom
theorem colLeSpan (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) {W : Set (MatrixMvPolynomialCondition D.n ℂ)} (c : ∀ Z, ∀ w ∈ W, ad D.L ℂ (comapIdentity Z) *ᵥ w ∈ W)
    (k : ∀ w ∈ W, s • ad D.L ℂ (comapIdentity y) *ᵥ w + ad D.L ℂ (comapIdentity y) *ᵥ ad D.L ℂ (comapIdentity y) *ᵥ w = 0) : ∀ w ∈ W, e.map ofReal *ᵥ w = 0 := by
  let S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) :=
    { carrier := {v | ∀ w ∈ W, ofRealAmToLinearMap _ v ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ w = 0}
      add_mem' := fun a b w p => by rw [map_add, add_dotProduct, a w p, b w p, add_zero]
      zero_mem' := fun w _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r a b w p => by rw [map_smul, smul_dotProduct, b w p, smul_zero] }
  have m : y ∈ S := fun w p => by
    have := congrArg trace (ext_of_mulVec_single (M := s • (ad D.L ℂ (comapIdentity y) * ad D.L ℂ w) +
      ad D.L ℂ (comapIdentity y) * ad D.L ℂ (comapIdentity y) * ad D.L ℂ w) (N := 0) fun i => by
        simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec, mulVecDotProductEq w, singleEqComapIdentity, mulVec_neg, smul_neg, ← neg_add, neg_eq_zero]
        exact k _ (c _ w p))
    rw [trace_add, spanIff, add_zero, trace_smul, trace_zero, ← traceIdentity] at this
    exact (smul_eq_zero.1 this).resolve_left s0
  have le : mvPolynomialIdentity_8 D ≤ S := Submodule.span_le.2 fun x p => by
    obtain ⟨b, q, rfl⟩ := (isClosedIdentity (yMemPts hy)).1.le ((connectedComponentInEqPtsEq hy).ge p)
    obtain ⟨Y, -, r, -⟩ := expIdentity_27 (yMemPts hy) q
    exact r ▸ (N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.1 _ _).2.1 S (fun v a w p => by
      rw [← continuousComapIdentity, ← comapIdentityIdentity_4, Dt.ofRealIdentity_2, vecMulTransposeDotProductMulVecEq, neg_eq_zero]; exact a _ (c Y w p)) y m
  refine fun w p => eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (funext fun i => ?_)
  have := le (h.2 (Pi.single i 1)).1 w p
  rw [mulVec_single_one] at this
  rwa [mulVec_mulVec, ← (subalgebraMatrixOfReal h).isKillingDistinct, ← mulVec_mulVec]
theorem ofRealEqComapIdentity_2 (hy : y ∈ D.X) : e.map ofReal *ᵥ comapIdentity y = comapIdentity y := by rw [← comapIdentityEqOfReal, h.1 y hy]
theorem ofRealIdentity_18 (hy : y ∈ D.X) : e.map ofReal * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y := by
  rw [Dt.natDegreeNeEval_2, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, Dt.ofRealIdentity_2, ← (subalgebraMatrixOfReal h).ad, ofRealEqComapIdentity_2 h hy]
theorem cjImpl (c : numberFieldHeight D) (s : ∀ i j, c.σ (e i j) = e i j) : c.h * e.map ofReal = e.map ofReal * c.h := by
  obtain ⟨m, m', a, -, o⟩ := c.ok
  have i := mul_nonsing_inv _ a.1
  have i' := mul_eq_one_comm.1 i
  have p := ofRealIdentity_18 h m'
  have subalgebraMatrixOfReal := subalgebraMatrixOfReal h
  have toNNRealInProof : c.σ.mapMatrix (e.map ofReal) = e.map ofReal := Matrix.ext s
  have q : e.map ofReal * e.map ofReal = e.map ofReal := (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [sNeMass h]; rfl)
  have id := fun W => colLeSpan h m I_ne_zero (W := W)
  generalize c.h⁻¹ = g at i i'
  generalize e.map ofReal = E at *
  have c1 : subalgebraMatrix D (1 - g * E * c.h) := fun x => by
    linear_combination (norm := noncomm_ring) i' * ad D.L ℂ x * g * E * c.h - g * a.2 x * g * E * c.h -
      g * ad D.L ℂ (c.h *ᵥ x) * i * E * c.h - g * subalgebraMatrixOfReal (c.h *ᵥ x) * c.h + g * E * a.2 x
  have c2 : subalgebraMatrix D (c.σ.mapMatrix.symm (1 - g * E * c.h)) := c1.map c.σ.symm.toRingHom
  have z : c.σ.mapMatrix.symm (1 - g * E * c.h) * D.natDegreeNeEval_2 c.y = 0 := c.σ.mapMatrix.injective (by
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, RingEquiv.mapMatrix_apply]
    linear_combination (norm := noncomm_ring) g * E * o - g * p * c.h * (D.natDegreeNeEval_2 c.y).map c.σ - g * o - i' * (D.natDegreeNeEval_2 c.y).map c.σ)
  have z' := congrArg c.σ.mapMatrix (show E * c.σ.mapMatrix.symm (1 - g * E * c.h) = 0 from mulVec_injective (funext fun v => (mulVec_mulVec v E _).symm.trans
    ((id (Set.range (c.σ.mapMatrix.symm (1 - g * E * c.h)).mulVec) (by
      rintro Z _ ⟨v, rfl⟩; exact ⟨ad D.L ℂ (comapIdentity Z) *ᵥ v, by rw [mulVec_mulVec, mulVec_mulVec, c2]⟩) (by
      rintro _ ⟨v, rfl⟩
      rw [Dt.natDegreeNeEval_2, mul_neg, neg_eq_zero, mul_smul_comm, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), mul_add, mul_smul_comm, pow_two, ← mul_assoc,
        Dt.ofRealIdentity_2, ← c2, mul_assoc (ad _ _ _), ← c2] at z
      simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec] using congrArg (· *ᵥ v) z) _ ⟨v, rfl⟩).trans
        (zero_mulVec v).symm)))
  rw [map_mul, RingEquiv.apply_symm_apply, map_zero, toNNRealInProof] at z'
  have d := toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := toLin' (g * E * c.h - E)) (by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul]
    congr 1
    linear_combination (norm := noncomm_ring) g * E * i * E * c.h + g * q * c.h + q + z' + z' - subalgebraMatrixOfReal.specIdentity_2 c1)).1 (by
    rw [trace_toLin'_eq, trace_sub, trace_mul_cycle, i, one_mul, sub_self]))
  linear_combination (norm := noncomm_ring) i * E * c.h - c.h * d
omit h
theorem epsilonMulVecMulVec : OfRealCondition := fun D e h => ⟨sNeMass h, fun x => ⟨((subalgebraMatrixOfReal h).ad x).symm, (subalgebraMatrixOfReal h x).trans ((subalgebraMatrixOfReal h).ad x).symm⟩, cjImpl h,
  fun y hy => ⟨fun g g' q => ⟨congrArg Classical.epsilon (funext fun x => by
    rw [N.ComapIdentitySubmoduleCondition, N.ComapIdentitySubmoduleCondition, ← ofRealEqComapIdentity_2 h hy, mulVec_mulVec, mulVec_mulVec, q]), by
    have c : D.e2 (D.co D.y₀ y) * e.map ofReal = e.map ofReal * D.e2 (D.co D.y₀ y) :=
      ((Commute.one_left _).add_left (subalgebraMatrixOfReal h _)).add_left ((Commute.pow_left (subalgebraMatrixOfReal h _) 2).smul_left _)
    have k : ∀ g, D.natDegreeNeEval_2 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.natDegreeNeEval_2 D.y₀ =
        D.natDegreeNeEval_2 D.y₀ * (g * e.map ofReal) * D.e2 (D.co D.y₀ y) * D.natDegreeNeEval_2 D.y₀ := fun g => by
      linear_combination (norm := noncomm_ring) D.natDegreeNeEval_2 D.y₀ * g * c * D.natDegreeNeEval_2 D.y₀ - D.natDegreeNeEval_2 D.y₀ * g * D.e2 (D.co D.y₀ y) * ofRealIdentity_18 h memConnectedComponentInMemMem
    rw [Dt.castGt, Dt.castGt, k g, k g', q]⟩, fun g a k => by
    have z : e.map ofReal * g = e.map ofReal := ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, singleEqComapIdentity]
      exact colLeSpan h hy (neg_ne_zero.2 I_ne_zero) comapIdentityMembership_2 (fun w m => m.self_of_nhdsWithin hy) _ (comapIdentityMembership_4 a k _)
    refine ((isUnit_iff_isUnit_det (gᵀ * isKillingDistinct D.L ℂ)).2 (by
      rw [det_mul, det_transpose]; exact a.1.mul (detNeZero D.mem).isUnit)).mul_left_cancel ?_
    rw [← mul_assoc, MvPolynomialIsHomogeneousCondition.isKillingDistinct a.2 (mul_nonsing_inv g a.1), mul_assoc, ← (subalgebraMatrixOfReal h).isKillingDistinct, ← mul_assoc, ← transpose_mul, z]⟩⟩

end PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory
