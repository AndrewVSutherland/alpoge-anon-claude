import P.PureShimuraVarieties.LieLattices.BallX
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Chart

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.AddEqOfEqSubTransposePowTheory
open Matrix Complex Filter Topology PureShimura.Dt SymplecticEmbeddingZilberPink.B

section
variable {X κ ι : Type} (𝓡 : Subalgebra ℂ (X → ℂ))
def submonoidInProof_3 (A : X → Matrix κ κ ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡
def ElimSubmonoidCondition (v : X → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
variable {𝓡} {A B : X → Matrix κ κ ℂ} {v w : X → κ → ℂ}
theorem submonoidInProof_3.const (C : Matrix κ κ ℂ) : submonoidInProof_3 𝓡 fun _ => C := fun i j => 𝓡.algebraMap_mem (C i j)
theorem ElimSubmonoidCondition.const (C : κ → ℂ) : ElimSubmonoidCondition 𝓡 fun _ => C := fun i => 𝓡.algebraMap_mem (C i)
theorem submonoidInProof_3.add (h : submonoidInProof_3 𝓡 A) (k : submonoidInProof_3 𝓡 B) : submonoidInProof_3 𝓡 fun x => A x + B x := fun i j => add_mem (h i j) (k i j)
theorem submonoidInProof_3.smul {c : X → ℂ} (k : c ∈ 𝓡) (h : submonoidInProof_3 𝓡 A) : submonoidInProof_3 𝓡 fun x => c x • A x := fun i j => mul_mem k (h i j)
theorem ElimSubmonoidCondition.smul (c : ℂ) (h : ElimSubmonoidCondition 𝓡 v) : ElimSubmonoidCondition 𝓡 fun x => c • v x := fun i => 𝓡.smul_mem (h i) c
theorem ElimSubmonoidCondition.existsCharZeroIsAlgClosed (h : ElimSubmonoidCondition 𝓡 v) : ElimSubmonoidCondition 𝓡 fun x => -v x := fun i => neg_mem (h i)
theorem submonoidInProof_3.algebraicIndependentEqZero (h : submonoidInProof_3 𝓡 A) : submonoidInProof_3 𝓡 fun x => (A x)ᵀ := fun i j => h j i
theorem rootMultiplicityEqD [Fintype ι] {f g : ι → X → ℂ} (h : ∀ i, f i ∈ 𝓡) (k : ∀ i, g i ∈ 𝓡) : (fun x => ∑ i, f i x * g i x) ∈ 𝓡 := by
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun i _ => mul_mem (h i) (k i)
  convert this using 1
  ext
  simp
theorem submonoidInProof_3.mul [Fintype κ] (h : submonoidInProof_3 𝓡 A) (k : submonoidInProof_3 𝓡 B) : submonoidInProof_3 𝓡 fun x => A x * B x := fun i j => rootMultiplicityEqD (h i) fun l => k l j
theorem submonoidInProof_3.valuationStrictBound [Fintype κ] (h : submonoidInProof_3 𝓡 A) (k : ElimSubmonoidCondition 𝓡 v) : ElimSubmonoidCondition 𝓡 fun x => A x *ᵥ v x := fun i => rootMultiplicityEqD (h i) k
theorem ElimSubmonoidCondition.prodIdentity_3 [Fintype ι] {c : X → ι → ℂ} (h : ElimSubmonoidCondition 𝓡 c) (ξ : ι → κ → ℂ) : ElimSubmonoidCondition 𝓡 fun x => ∑ j, c x j • ξ j := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact rootMultiplicityEqD h fun j => 𝓡.algebraMap_mem (ξ j i)
theorem ElimSubmonoidCondition.ad {D : Dt} {v : X → MatrixMvPolynomialCondition D.n ℂ} (h : ElimSubmonoidCondition 𝓡 v) : submonoidInProof_3 𝓡 fun x => ad D.L ℂ (v x) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact rootMultiplicityEqD h fun k => 𝓡.algebraMap_mem ((D.L.c k).map (Int.cast : ℤ → ℂ) i j)
theorem ElimSubmonoidCondition.e2 {D : Dt} {v : X → MatrixMvPolynomialCondition D.n ℂ} (h : ElimSubmonoidCondition 𝓡 v) : submonoidInProof_3 𝓡 fun x => D.e2 (v x) := by
  simp only [Dt.e2, pow_two]
  exact ((submonoidInProof_3.const 1).add h.ad).add (submonoidInProof_3.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) (h.ad.mul h.ad))
end

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype κ]
def subalgebraInProof_14 (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' a b := AnalyticAt.mul a b
  add_mem' a b := AnalyticAt.add a b
  algebraMap_mem' _ := analyticAt_const
theorem subalgebraIffAnalyticAt {x : E} {v : E → κ → ℂ} : ElimSubmonoidCondition (subalgebraInProof_14 x) v ↔ AnalyticAt ℂ v x := (analyticAt_pi_iff (f := fun i w => v w i)).symm
theorem submonoidInProof_3.analyticAtGtPolynomial {x : E} {A : E → κ → κ → ℂ} (h : submonoidInProof_3 (subalgebraInProof_14 x) A) : AnalyticAt ℂ A x :=
  (analyticAt_pi_iff (f := fun i w => A w i)).2 fun i => subalgebraIffAnalyticAt.1 (h i)
theorem fderivIdentity_3 {Φ : E → F} {ψ : ℂ → F} {x V : E} {c : F} (a : DifferentiableAt ℂ Φ x) (b : DifferentiableAt ℂ ψ 0)
    (e : ∀ t : ℂ, Φ (x + t • V) = c + t • ψ t) : fderiv ℂ Φ x V = ψ 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • V) V 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add x
  have h2 : HasDerivAt (fun t : ℂ => c + t • ψ t) (ψ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_smul b.hasDerivAt).const_add c
  rw [← funext e] at h2
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h2
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A E X : Matrix κ κ ℂ} {c : ℂ} {v : κ → ℂ}
def idealSpan_2 (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (I • A - A ^ 2)
def evalEqFderivGt (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := -((2 : ℂ)⁻¹ • (I • A + A ^ 2))
theorem idealSpanEqMul (h : X * A = -I • X) : X * idealSpan_2 A = X ∧ X * evalEqFderivGt A = 0 := by
  have := I_mul_I
  simp only [idealSpan_2, evalEqFderivGt, mul_neg, mul_smul_comm, mul_sub, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  constructor <;> match_scalars <;> grind
theorem mulEqX (h : X * A = I • X) : X * evalEqFderivGt A = X := by
  have := I_mul_I
  simp only [evalEqFderivGt, mul_neg, mul_smul_comm, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  match_scalars
  grind
theorem vIdentity_15 (h : A *ᵥ v = I • v) : evalEqFderivGt A *ᵥ v = v := by
  have := I_mul_I
  simp only [evalEqFderivGt, neg_mulVec, smul_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul]
  match_scalars
  grind
theorem idealSpanEqZero (h : A *ᵥ v = 0) : idealSpan_2 A *ᵥ v = 0 := by
  simp only [idealSpan_2, smul_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_self]
theorem idealSpanIdentity_9 (h : A * X = X * E) : idealSpan_2 A * X = X * idealSpan_2 E := by
  simp only [idealSpan_2, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, pow_two, mul_assoc, h]
  rw [← mul_assoc A, h, mul_assoc]
theorem matrixGt_4 (A : Matrix κ κ ℂ) : I • (evalEqFderivGt A - idealSpan_2 A) = A := by
  have := I_mul_I
  rw [evalEqFderivGt, idealSpan_2]
  match_scalars <;> grind
variable (h : A ^ 3 = -A)
include h
theorem idealSpanIdentity : idealSpan_2 A * A = -I • idealSpan_2 A := by
  have := I_mul_I
  rw [idealSpan_2, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem mulIdentity_168 : evalEqFderivGt A * A = I • evalEqFderivGt A := by
  have := I_mul_I
  rw [evalEqFderivGt, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem idealSpanIdentity_2 : idealSpan_2 A * idealSpan_2 A = idealSpan_2 A := (idealSpanEqMul (idealSpanIdentity h)).1
theorem aevalElim (e : X * A = c • X) (hc : c * c = -4) : X = 0 := by
  have := congrArg (X * ·) h
  simp only [pow_three', ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_neg] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem vEqZero_50 (e : A *ᵥ v = c • v) (hc : c * c = -4) : v = 0 := by
  have := congrArg (· *ᵥ v) h
  simp only [pow_three', ← mulVec_mulVec, e, mulVec_smul, smul_smul, neg_mulVec] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem mulVecMulVecSmulMulVecEq_2 (e : idealSpan_2 A *ᵥ v = v) : A *ᵥ v = -I • v := by
  rw [← e, mulVec_mulVec, ← idealSpanIdentity_9 rfl, idealSpanIdentity h, smul_mulVec]
omit h
theorem finsuppEqAdd_3 {ToRToRIdentityCondition matrixInProof_958 subsemiringMvPolynomial ratFuncSubmodule C : Matrix κ κ ℂ} (h1 : matrixInProof_958 * ratFuncSubmodule = matrixInProof_958) (h2 : ratFuncSubmodule * matrixInProof_958 = ratFuncSubmodule) (h3 : subsemiringMvPolynomial * ToRToRIdentityCondition = ToRToRIdentityCondition) (h4 : ToRToRIdentityCondition * subsemiringMvPolynomial = subsemiringMvPolynomial)
    (a : ratFuncSubmodule * subsemiringMvPolynomial = 0) (b : subsemiringMvPolynomial * subsemiringMvPolynomial = subsemiringMvPolynomial) (c : ratFuncSubmodule * ratFuncSubmodule = ratFuncSubmodule)
    (e : C = (subsemiringMvPolynomial - ratFuncSubmodule) * (ToRToRIdentityCondition - matrixInProof_958) - (ToRToRIdentityCondition - matrixInProof_958) * (subsemiringMvPolynomial - ratFuncSubmodule) - (ToRToRIdentityCondition - matrixInProof_958) + (subsemiringMvPolynomial - ratFuncSubmodule)) :
    (subsemiringMvPolynomial - ratFuncSubmodule) * C - C * (subsemiringMvPolynomial - ratFuncSubmodule) = C + C := by
  have e1 : ratFuncSubmodule * ToRToRIdentityCondition = 0 := by rw [← h3, ← mul_assoc, a, zero_mul]
  have e2 : matrixInProof_958 * subsemiringMvPolynomial = 0 := by rw [← h1, mul_assoc, a, mul_zero]
  obtain rfl : C = ToRToRIdentityCondition * ratFuncSubmodule - subsemiringMvPolynomial * matrixInProof_958 := by
    simp only [e, mul_sub, sub_mul, h1, h2, h3, h4, e1, e2]
    abel
  linear_combination (norm := noncomm_ring) h3 * ratFuncSubmodule - b * matrixInProof_958 - e1 * ratFuncSubmodule + a * matrixInProof_958 - ToRToRIdentityCondition * a + subsemiringMvPolynomial * e2 + ToRToRIdentityCondition * c - subsemiringMvPolynomial * h1
theorem xEqE (u : A.det ≠ 0) (e : A * X = A * E) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_left_cancel e
theorem gIdentity_4 (u : A.det ≠ 0) (e : X * A = E * A) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_right_cancel e
end

variable {D : Dt} {a b : MatrixMvPolynomialCondition D.n ℂ}
theorem vEqZero_13 : 2 * I * (2 * I) = -4 ∧ -2 * I * (-2 * I) = -4 := by have := I_mul_I; grind
theorem injectiveLieAlgebra {R : Type} [Field R] [CharZero R] : Function.Injective (ad D.L R) :=
  (injective_iff_map_eq_zero (matrixInProof_14 D.L R)).2 fun _ => xEqZero_2 D.mem
theorem valueEqZero_5 {R : Type} [Field R] [CharZero R] (x : MatrixMvPolynomialCondition D.n R) : ad D.L R x *ᵥ x = 0 :=
  xEqZero_2 D.mem (by rw [mulIdentity_3, sub_self])
theorem idealSpanEqMul_2 (a : MatrixMvPolynomialCondition D.n ℂ) : (idealSpan_2 (ad D.L ℂ a))ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * evalEqFderivGt (ad D.L ℂ a) := by
  have t : (ad D.L ℂ a)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * -ad D.L ℂ a := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (addEqZero a)
  rw [show (idealSpan_2 (ad D.L ℂ a))ᵀ = idealSpan_2 (ad D.L ℂ a)ᵀ by simp only [idealSpan_2, transpose_smul, transpose_sub, transpose_pow], idealSpanIdentity_9 t,
    idealSpan_2, evalEqFderivGt, neg_sq]
  congr 1
  module

theorem linearMapIff (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h1 : idealSpan_2 (ad D.L ℂ a) * idealSpan_2 (ad D.L ℂ b) = idealSpan_2 (ad D.L ℂ a))
    (h2 : idealSpan_2 (ad D.L ℂ b) * idealSpan_2 (ad D.L ℂ a) = idealSpan_2 (ad D.L ℂ b)) : ad D.L ℂ b *ᵥ (b - a) = I • (b - a) := by
  have t : ∀ {a b}, idealSpan_2 (ad D.L ℂ a) * idealSpan_2 (ad D.L ℂ b) = idealSpan_2 (ad D.L ℂ a) → evalEqFderivGt (ad D.L ℂ b) * evalEqFderivGt (ad D.L ℂ a) = evalEqFderivGt (ad D.L ℂ a) :=
    fun h => xEqE (detNeZero D.mem) (by rw [← mul_assoc, ← idealSpanEqMul_2, mul_assoc, ← idealSpanEqMul_2, ← mul_assoc, ← transpose_mul, h])
  have := I_mul_I
  refine sub_eq_zero.1 (vEqZero_50 hb (injectiveLieAlgebra ?_) vEqZero_13.1)
  have e := finsuppEqAdd_3 h1 h2 (t h1) (t h2) (idealSpanEqMul (idealSpanIdentity hb)).2 (mulEqX (mulIdentity_168 hb)) (idealSpanIdentity_2 hb)
    (C := ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a))) (by
      rw [matrixIdentity_13 (_ - _), map_sub, map_smul, ← matrixIdentity_13 (_ *ᵥ _), mulIdentity_3, matrixIdentity_13 (_ - _), map_sub, ← matrixIdentity_13, ← matrixIdentity_13]
      have singleIdentity := matrixGt_4 (ad D.L ℂ a)
      have evalIdentity := matrixGt_4 (ad D.L ℂ b)
      generalize evalEqFderivGt (ad D.L ℂ a) - idealSpan_2 (ad D.L ℂ a) = S at *
      generalize evalEqFderivGt (ad D.L ℂ b) - idealSpan_2 (ad D.L ℂ b) = T at *
      rw [← singleIdentity, ← evalIdentity]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      match_scalars <;> grind)
  rw [mulIdentity_3, matrixIdentity_13 (_ • _), map_smul, ← matrixIdentity_13]
  generalize ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a)) = C at *
  rw [← matrixGt_4 (ad D.L ℂ b), smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
  module

theorem idealSpanIdentity_26 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : idealSpan_2 (ad D.L ℂ b) *ᵥ a = 0) :
    idealSpan_2 (ad D.L ℂ b) * ad D.L ℂ a * idealSpan_2 (ad D.L ℂ b) = idealSpan_2 (ad D.L ℂ b) * ad D.L ℂ a := by
  rw [idealSpan_2, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec] at h
  have e := congrArg (matrixInProof_14 D.L ℂ) h
  rw [map_smul, ← matrixIdentity_13, ← matrixIdentity_13, mulIdentity_3 b (_ *ᵥ _)] at e
  have k := aevalElim hb (X := idealSpan_2 (ad D.L ℂ b) * ad D.L ℂ (ad D.L ℂ b *ᵥ a)) (by
    rw [mul_assoc, eq_sub_of_add_eq' (add_eq_of_eq_sub e), mul_sub, ← mul_assoc, idealSpanIdentity hb, smul_mul_assoc, mul_smul_comm]
    module) vEqZero_13.2
  rw [mulIdentity_3, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, idealSpanIdentity hb, smul_mul_assoc] at k
  exact (idealSpanEqMul k.symm).1

theorem idealSpanEqZero_2 (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : idealSpan_2 (ad D.L ℂ b) *ᵥ a = a) : ad D.L ℂ a * idealSpan_2 (ad D.L ℂ b) = 0 := by
  have e := congrArg (matrixInProof_14 D.L ℂ) (mulVecMulVecSmulMulVecEq_2 hb h)
  rw [map_smul, ← matrixIdentity_13, ← matrixIdentity_13, mulIdentity_3] at e
  refine mvPolynomialIdentity_4 fun _ v => congrArg _ ((vEqZero_50 hb ?_ vEqZero_13.2).trans (zero_mulVec v).symm)
  rw [mulVec_mulVec, ← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, ← idealSpanIdentity_9 rfl, idealSpanIdentity hb, smul_mul_assoc,
    mul_smul_comm, add_mulVec, smul_mulVec]
  module

theorem comapIdentityEqOfRealHom_2 (y : MatrixMvPolynomialCondition D.n ℝ) : D.ofRealIdentity_2 y = (ad D.L ℝ y).map ofReal := by
  ext p q
  simp only [ofRealIdentity_2, comapIdentity, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast]
theorem ptsIff {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem expIdentity {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : ad D.L ℂ (comapIdentity y) ^ 3 = -ad D.L ℂ (comapIdentity y) := by
  have := congrArg ofRealHom.mapMatrix (ptsIff h).1
  rw [map_pow, map_neg] at this
  exact (congrArg (fun A => A ^ 3 = -A) (comapIdentityEqOfRealHom_2 y)).mpr this

section
variable {R : Type} [CommRing R] {g g' : FlipCondition D.n R}
theorem mulOneOneMulVec : IsUnitCondition D (1 : FlipCondition D.n R) := ⟨by simp, fun x => by simp⟩
theorem mulAssocMulNonsingInvCancelLeft (h : IsUnitCondition D g) (k : IsUnitCondition D g') : IsUnitCondition D (g * g') := ⟨by rw [det_mul]; exact h.1.mul k.1, fun x => by
  rw [mul_assoc, k.2, ← mul_assoc, h.2, mulVec_mulVec, mul_assoc]⟩
theorem mulEqLie (h : IsUnitCondition D g) (i : g * g' = 1) : IsUnitCondition D g' := ⟨isUnit_det_of_left_inverse i, fun x => by
  have := h.2 (g' *ᵥ x)
  rw [mulVec_mulVec, i, one_mulVec] at this
  rw [← mul_one (g' * _), ← i, ← mul_assoc, mul_assoc g', ← this, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]⟩
theorem mulIdentity_149 (h : IsUnitCondition D g) : gᵀ * isKillingDistinct D.L R * g = isKillingDistinct D.L R := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, ← mul_one (_ * ad _ _ (g *ᵥ v)),
    ← mul_nonsing_inv g h.1, ← mul_assoc, mul_assoc _ _ g, ← h.2, ← mul_assoc, ← h.2, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, nonsing_inv_mul g h.1, one_mul]
end

theorem grindInProof {x : MatrixMvPolynomialCondition D.n ℝ} (h : x ∈ D.X) : ComapIdentitySubmoduleCondition D 1 x x := ⟨h, by simp⟩

theorem expOfReal {y₀ y₁ : MatrixMvPolynomialCondition D.n ℝ} (h₀ : y₀ ∈ D.X) (h₁ : y₁ ∈ D.X) {k : FlipCondition D.n ℂ} (u : IsUnitCondition D k)
    (d : (D.pm y₁ * k * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)).det ≠ 0) (e : D.pm y₁ *ᵥ k *ᵥ comapIdentity y₀ = 0) :
    ComapIdentitySubmoduleCondition D k y₀ y₁ := by
  have f : D.pm y₁ * _ * D.pm y₁ = D.pm y₁ * _ := idealSpanIdentity_26 (expIdentity h₁) e
  have q : _ = k * D.pm y₀ := idealSpanIdentity_9 (u.2 (comapIdentity y₀)).symm
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := idealSpanIdentity_2 (expIdentity h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := idealSpanIdentity_2 (expIdentity h₁)
  have g1 : D.pm y₁ * idealSpan_2 (ad D.L ℂ (k *ᵥ comapIdentity y₀)) * D.pm y₁ = D.pm y₁ * idealSpan_2 (ad D.L ℂ (k *ᵥ comapIdentity y₀)) := by
    generalize ad D.L ℂ (k *ᵥ comapIdentity y₀) = A at *
    have : D.pm y₁ * (A * A) * D.pm y₁ = D.pm y₁ * (A * A) := by
      linear_combination (norm := noncomm_ring) D.pm y₁ * A * f + f * A - f * A * D.pm y₁
    simp only [idealSpan_2, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, pow_two, f, this]
  have i := mul_nonsing_inv k u.1
  suffices idealSpan_2 (ad D.L ℂ (k *ᵥ comapIdentity y₀)) * D.pm y₁ = idealSpan_2 (ad D.L ℂ (k *ᵥ comapIdentity y₀)) ∧
      D.pm y₁ * idealSpan_2 (ad D.L ℂ (k *ᵥ comapIdentity y₀)) = D.pm y₁ from ⟨h₁, vIdentity_15 (linearMapIff (expIdentity h₁) this.1 this.2)⟩
  generalize idealSpan_2 (ad D.L ℂ (k *ᵥ comapIdentity y₀)) = Q at *
  generalize D.pm y₀ = P₀ at *
  generalize D.pm y₁ = P₁ at *
  generalize k⁻¹ = k' at *
  have q' : Q = k * P₀ * k' := by rw [← q, mul_assoc, i, mul_one]
  have r : P₀ * k' * P₁ = P₀ * k' := xEqE d (by
    linear_combination (norm := noncomm_ring) g1 - P₁ * q' * (P₁ - 1) + (P₁ * k - (1 - P₁)) * s₀ * k' * (P₁ - 1))
  have r' : Q * P₁ = Q := by rw [q', mul_assoc k, mul_assoc k, r]
  refine ⟨r', gIdentity_4 d ?_⟩
  linear_combination (norm := noncomm_ring) P₁ * r' * (k * P₀ - (1 - P₀)) + P₁ * q * P₀ + P₁ * k * s₀
    - s₁ * (k * P₀ - (1 - P₀))

end PureShimura.N.AddEqOfEqSubTransposePowTheory
