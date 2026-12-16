import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.SpecialClosureComplexity
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff)
open E (snocLast subfieldInProof_2 canonicalHeights_3)
open PureShimura.Lie (IsUnitCondition colIdentity)
open Polynomial

section corootInProof_3
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

theorem addIdentity_630 (x y : MatrixMvPolynomialCondition n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem smulSumSmulSmulEq_3 (c : K) (x : MatrixMvPolynomialCondition n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem valueEqZero_1088 : ad L K (0 : MatrixMvPolynomialCondition n K) = 0 := by simp [ad]

theorem castInProof_75 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem colIdentityEqSum (x y : MatrixMvPolynomialCondition n K) (k : Fin n) :
    colIdentity L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [colIdentity, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem castInProof_41 (x y : MatrixMvPolynomialCondition n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem matrixMulVecEq_11 (c : K) (M : FlipCondition n K) (v : MatrixMvPolynomialCondition n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem colIdentityEqMul_3 (x y : MatrixMvPolynomialCondition n K) :
    ad L K (colIdentity L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (colIdentity L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, colIdentityEqSum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := castInProof_41 L x y
  have e3Impl : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [castInProof_41, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, e3Impl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, castInProof_75]

theorem colIdentityIdentity_16 (x y v : MatrixMvPolynomialCondition n K) :
    ad L K x *ᵥ colIdentity L K y v = colIdentity L K (ad L K x *ᵥ y) v + colIdentity L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (colIdentityEqMul_3 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [colIdentity] at h ⊢
  rw [h]; abel

theorem colIdentityIdentity_15 (x y v : MatrixMvPolynomialCondition n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (hvImpl : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ colIdentity L K y v = (a + b) • colIdentity L K y v := by
  rw [colIdentityIdentity_16, hy, hvImpl]
  simp only [colIdentity, smulSumSmulSmulEq_3, matrixMulVecEq_11, Matrix.mulVec_smul, add_smul]

theorem colIdentityIdentity_43 (y y' v : MatrixMvPolynomialCondition n K) : colIdentity L K (y + y') v = colIdentity L K y v + colIdentity L K y' v := by
  simp [colIdentity, addIdentity_630, Matrix.add_mulVec]

theorem colIdentityIdentity_24 (y v v' : MatrixMvPolynomialCondition n K) : colIdentity L K y (v + v') = colIdentity L K y v + colIdentity L K y v' := by
  simp [colIdentity, Matrix.mulVec_add]

theorem colIdentityIdentity_46 (c : K) (y v : MatrixMvPolynomialCondition n K) : colIdentity L K (c • y) v = c • colIdentity L K y v := by
  simp [colIdentity, smulSumSmulSmulEq_3, matrixMulVecEq_11]

theorem colIdentityIdentity_45 (c : K) (y v : MatrixMvPolynomialCondition n K) : colIdentity L K y (c • v) = c • colIdentity L K y v := by
  simp [colIdentity, Matrix.mulVec_smul]

theorem colIdentityEqZero_5 (v : MatrixMvPolynomialCondition n K) : colIdentity L K 0 v = 0 := by simp [colIdentity, valueEqZero_1088]
theorem colIdentityEqZero_4 (v : MatrixMvPolynomialCondition n K) : colIdentity L K v 0 = 0 := by simp [colIdentity]

theorem colIdentityIdentity_14 (y y' v : MatrixMvPolynomialCondition n K) : colIdentity L K (y - y') v = colIdentity L K y v - colIdentity L K y' v := by
  have := colIdentityIdentity_43 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem colIdentityIdentity_47 (y v v' : MatrixMvPolynomialCondition n K) : colIdentity L K y (v - v') = colIdentity L K y v - colIdentity L K y v' := by
  simp [colIdentity, Matrix.mulVec_sub]

theorem colIdentityIdentity_34 (c c' b : MatrixMvPolynomialCondition n K) :
    colIdentity L K (colIdentity L K c c') b = colIdentity L K c (colIdentity L K c' b) - colIdentity L K c' (colIdentity L K c b) := by
  have h := colIdentityEqMul_3 L c c'
  simp only [colIdentity] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end corootInProof_3


theorem colIdentityEqZero_7 {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (x : MatrixMvPolynomialCondition n K) : colIdentity L K x x = 0 := by
  ext k
  rw [colIdentityEqSum, Pi.zero_apply]
  have h : ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt i j k]; push_cast; ring
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

def CorootCarrier {n : ℕ} (_L : LieLattice n) (K : Type) : Type := Fin n → K

section CorootCarrier
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

instance CorootCarrier.instLieRingInProof : LieRing (CorootCarrier L K) :=
  { (inferInstance : AddCommGroup (Fin n → K)) with
    bracket := fun x y => colIdentity L K x y
    add_lie := fun x y z => colIdentityIdentity_43 L x y z
    lie_add := fun x y z => colIdentityIdentity_24 L x y z
    lie_self := fun x => colIdentityEqZero_7 L x
    leibniz_lie := fun x y z => colIdentityIdentity_16 L x y z }

instance CorootCarrier.instLieAlgebraInProof : LieAlgebra K (CorootCarrier L K) :=
  { (inferInstance : Module K (Fin n → K)) with
    lie_smul := fun c x y => colIdentityIdentity_45 L c x y }

instance CorootCarrier.instFiniteDimensional : FiniteDimensional K (CorootCarrier L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

theorem colIdentityIdentity_29 (x y : CorootCarrier L K) : ⁅x, y⁆ = (colIdentity L K x y : CorootCarrier L K) := rfl

theorem mulVecLinEqTrace (M : FlipCondition n K) : LinearMap.trace K (Fin n → K) M.mulVecLin = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

theorem killingFormEqTrace (x y : CorootCarrier L K) :
    killingForm K (CorootCarrier L K) x y = (ad L K x * ad L K y).trace := by
  rw [killingForm_apply_apply, ← mulVecLinEqTrace, Matrix.mulVecLin_mul]
  rfl

theorem castEqTrace (i j : Fin n) :
    ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast).trace = (((L.c i * L.c j).trace : ℤ) : K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem detNeZero_41 (hp : (pts L).Nonempty) : (isKillingDistinct L K).det ≠ 0 := by
  obtain ⟨J, hJImpl⟩ := hp
  let hSetoidIdentity : FlipCondition n ℤ := Matrix.of fun i j => (L.c i * L.c j).trace
  have hk : ∀ (R : Type) [CommRing R], isKillingDistinct L R = (Int.castRingHom R).mapMatrix hSetoidIdentity := by
    intro R _; ext i j; simp [isKillingDistinct, hSetoidIdentity]
  have h1 := hJImpl.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul, hk ℝ, ← RingHom.map_det] at h1
  have hZImpl : hSetoidIdentity.det ≠ 0 := by
    intro h0; apply h1; simp [h0]
  rw [hk K, ← RingHom.map_det, eq_intCast]
  exact_mod_cast hZImpl

theorem lieAlgebraIsKilling_9 (hp : (pts L).Nonempty) : LieAlgebra.IsKilling K (CorootCarrier L K) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_⟩
  rw [LieIdeal.mem_killingCompl] at hx
  have hvImpl : isKillingDistinct L K *ᵥ x = 0 := by
    ext i
    have := hx (show CorootCarrier L K from Pi.single i 1) (LieSubmodule.mem_top _)
    erw [killingFormEqTrace, castInProof_41, Matrix.trace_sum] at this
    simp only [Matrix.trace_sum, Matrix.trace_smul, castEqTrace, Pi.single_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, isKillingDistinct, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    simp [ite_mul, Finset.sum_ite_eq', mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (detNeZero_41 L K hp) hvImpl
end CorootCarrier

def corootInProof {n : ℕ} {L : LieLattice n} {K : Type} (y : CorootCarrier L K) : MatrixMvPolynomialCondition n K := y

def toFunMapAdd_20 {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K] : CorootCarrier L K →ₗ[K] MatrixMvPolynomialCondition n K where
  toFun := corootInProof
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valueEqZero_1282 {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] : corootInProof (0 : CorootCarrier L K) = 0 := rfl
section corootInProof_7
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aevalEqEval_68 {f : Module.End K V} {μ : K} {v : V} (hvImpl : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hvImpl, h0⟩)

theorem minpolyMembership_5 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (hvImpl : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hvImpl, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem submoduleISupInduction_5 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (haddImpl : ∀ a b, P a → P b → P (a + b)) (weierstrassPInProof_12 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) weierstrassPInProof_12 h0 haddImpl
end corootInProof_7


section corootInProof_11
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def minpolyRoots_2 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def lagrangeBasis_2 (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (minpolyRoots_2 f) id μ

theorem lagrangeBasisEqOne (f : Module.End K V) {μ : K} (hμ : μ ∈ minpolyRoots_2 f) : (lagrangeBasis_2 f μ).eval μ = 1 := by
  show (Lagrange.basis (minpolyRoots_2 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := minpolyRoots_2 f) (Set.injOn_id _) hμ

theorem lagrangeBasisEqZero_2 (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ minpolyRoots_2 f) :
    (lagrangeBasis_2 f μ).eval ν = 0 := by
  show (Lagrange.basis (minpolyRoots_2 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := minpolyRoots_2 f) h hν

theorem vEqMinpolyRoots {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ minpolyRoots_2 f, aeval f (lagrangeBasis_2 f μ) v := by
  refine submoduleISupInduction_5 hD (P := fun v => v = ∑ μ ∈ minpolyRoots_2 f, aeval f (lagrangeBasis_2 f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aevalEqEval_68 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ minpolyRoots_2 f := minpolyMembership_5 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [lagrangeBasisEqZero_2 f hμ hν, zero_smul])
      (fun h => absurd hν h), lagrangeBasisEqOne f hν, one_smul]

theorem aevalMemEigenspace {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (lagrangeBasis_2 f μ) v ∈ f.eigenspace μ := by
  refine submoduleISupInduction_5 hD (P := fun v => aeval f (lagrangeBasis_2 f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aevalEqEval_68 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [lagrangeBasisEqZero_2 f hμν (minpolyMembership_5 hw h0), zero_smul]; exact zero_mem _

theorem aevalMemI_3 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem aevalNeZero_65 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ minpolyRoots_2 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (lagrangeBasis_2 f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [vEqMinpolyRoots hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (aevalMemEigenspace hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end corootInProof_11


section corootInProof_10
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (CorootCarrier L K)] (H : LieSubalgebra K (CorootCarrier L K)) [H.IsCartanSubalgebra]

theorem lieEqSmulOfMemRootSpaceLieEq (z : H) {χ : H → K} {y : CorootCarrier L K} (hy : y ∈ rootSpace H χ) :
    ad L K (corootInProof (z : CorootCarrier L K)) *ᵥ corootInProof y = χ z • corootInProof y := by
  have := lie_eq_smul_of_mem_rootSpace hy z
  rw [LieSubalgebra.coe_bracket_of_module] at this
  exact congrArg corootInProof this

theorem weightEqTop : ⨆ χ : Weight K H (CorootCarrier L K), (rootSpace H χ).toSubmodule = ⊤ := by
  rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]

theorem submoduleISupInduction_3 {P : CorootCarrier L K → Prop} (h0 : P 0) (haddImpl : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (CorootCarrier L K)), ∀ y ∈ rootSpace H χ, P y) (v : CorootCarrier L K) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [weightEqTop H]; exact Submodule.mem_top)
    (fun χ y hy => hm χ y hy) h0 haddImpl

theorem corootInProof_2 {P : MatrixMvPolynomialCondition n K → Prop} (h0 : P 0) (haddImpl : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ (χ : Weight K H (CorootCarrier L K)), ∀ y ∈ rootSpace H χ, P (corootInProof y)) (v : MatrixMvPolynomialCondition n K) : P v :=
  submoduleISupInduction_3 H (P := fun y => P (corootInProof y)) h0 haddImpl hm v

theorem rangeIdentityEqTop (z : H) (hz : ∀ χ : Weight K H (CorootCarrier L K), ∃ k : ℤ, χ z = k) :
    rangeIdentity_2 L (corootInProof (z : CorootCarrier L K)) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  refine corootInProof_2 H (P := fun v => v ∈ rangeIdentity_2 L (corootInProof (z : CorootCarrier L K))) (zero_mem _)
    (fun a b ha hb => add_mem ha hb) ?_ v
  intro χ y hy
  obtain ⟨k, hk⟩ := hz χ
  have : corootInProof y ∈ wt L (corootInProof (z : CorootCarrier L K)) k := by
    show corootInProof y ∈ Module.End.eigenspace (ad L K (corootInProof (z : CorootCarrier L K))).mulVecLin (k : K)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, lieEqSmulOfMemRootSpaceLieEq H z hy, hk]
  exact (le_iSup (fun i : ℤ => wt L (corootInProof (z : CorootCarrier L K)) i) k) this

variable {H} in
theorem iMembership_8 {I : adjoinFiniteDimensional n K} (hI : inlEqMvPolynomial L I = ⊤) {χ : Weight K H (CorootCarrier L K)} {a : H}
    (ha : corootInProof (a : CorootCarrier L K) ∈ I) (hχ : χ a ≠ 0) : ∀ y ∈ rootSpace H χ, corootInProof y ∈ I := by
  intro y hy
  have hy' : ad L K (corootInProof (a : CorootCarrier L K)) *ᵥ corootInProof y ∈ I := by
    have hynImpl : corootInProof y ∈ inlEqMvPolynomial L I := by rw [hI]; exact Submodule.mem_top
    simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hynImpl
    exact hynImpl _ ha
  rw [lieEqSmulOfMemRootSpaceLieEq H a hy] at hy'
  have := I.smul_mem (χ a)⁻¹ hy'
  rwa [smul_smul, inv_mul_cancel₀ hχ, one_smul] at this

def weightInProof_3 (I : adjoinFiniteDimensional n K) : Finset (Weight K H (CorootCarrier L K)) :=
  Finset.univ.filter fun α => α.IsNonZero ∧ ∀ y ∈ rootSpace H α, corootInProof y ∈ I

variable {H} in
theorem corootMemI {I : adjoinFiniteDimensional n K} (hI : inlEqMvPolynomial L I = ⊤) {α : Weight K H (CorootCarrier L K)} (hα : α ∈ weightInProof_3 H I) :
    corootInProof ((coroot α : H) : CorootCarrier L K) ∈ I := by
  have hm := (mem_corootSpace (α : H → K) (x := coroot α)).mp (coroot_mem_corootSpace α)
  have := (Submodule.span_le (p := I.comap (toFunMapAdd_20 L K))).mpr ?_ hm
  · exact this
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyI := (Finset.mem_filter.mp hα).2.2 y hy
  have hznImpl : corootInProof z ∈ inlEqMvPolynomial L I := by rw [hI]; exact Submodule.mem_top
  simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hznImpl
  exact hznImpl _ hyI

def equivFinWeight (α : Weight K H (CorootCarrier L K)) : ℕ := (Fintype.equivFin (Weight K H (CorootCarrier L K)) α : ℕ)

theorem injectiveInProof_246 : Function.Injective (equivFinWeight H) := fun a b h =>
  (Fintype.equivFin _).injective (Fin.ext h)

def chainBotCoeffChainTopCoeff (α χ : Weight K H (CorootCarrier L K)) : ℤ := chainBotCoeff α χ - chainTopCoeff α χ

theorem corootIdentity (α χ : Weight K H (CorootCarrier L K)) : χ (coroot α) = (chainBotCoeffChainTopCoeff H α χ : K) := by
  rw [apply_coroot_eq_cast, chainBotCoeffChainTopCoeff]

def weightPolynomial (I : adjoinFiniteDimensional n K) (χ : Weight K H (CorootCarrier L K)) : ℤ[X] :=
  ∑ α ∈ weightInProof_3 H I, Polynomial.C (chainBotCoeffChainTopCoeff H α χ) * Polynomial.X ^ equivFinWeight H α

variable {H} in
theorem weightPolynomialNeZero {I : adjoinFiniteDimensional n K} {χ : Weight K H (CorootCarrier L K)} (hχ : χ ∈ weightInProof_3 H I) : weightPolynomial H I χ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p => p.coeff (equivFinWeight H χ)) h0
  simp only [weightPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single χ (fun α _ hα => if_neg (fun h => hα (injectiveInProof_246 H h).symm))
    (fun h => absurd hχ h), if_pos rfl] at hc
  have h2 : χ (coroot χ) = 2 := root_apply_coroot (Finset.mem_filter.mp hχ).2.1
  rw [corootIdentity, hc] at h2
  norm_num at h2

theorem weightNeZero (I : adjoinFiniteDimensional n K) : ∃ t : ℕ, ∀ χ ∈ weightInProof_3 H I, (weightPolynomial H I χ).eval (t : ℤ) ≠ 0 := by
  have hQ : (∏ χ ∈ weightInProof_3 H I, weightPolynomial H I χ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun χ hχ => weightPolynomialNeZero hχ
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : ℤ)) Nat.cast_injective fun t => ?_
  obtain ⟨χ, hχ, h0⟩ := h t
  show Polynomial.IsRoot _ _
  rw [Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hχ h0

def weightCoroot (I : adjoinFiniteDimensional n K) (t : ℕ) : H := ∑ α ∈ weightInProof_3 H I, ((t : K) ^ equivFinWeight H α) • coroot α

theorem weightCorootEqWeightPolynomial (I : adjoinFiniteDimensional n K) (t : ℕ) (χ : Weight K H (CorootCarrier L K)) :
    χ (weightCoroot H I t) = (((weightPolynomial H I χ).eval (t : ℤ) : ℤ) : K) := by
  rw [← Weight.toLinear_apply, weightCoroot, map_sum]
  simp only [map_smul, Weight.toLinear_apply, corootIdentity, smul_eq_mul, weightPolynomial, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  exact Finset.sum_congr rfl fun α _ => by ring

variable {H} in
theorem weightCorootMemI {I : adjoinFiniteDimensional n K} (hI : inlEqMvPolynomial L I = ⊤) (t : ℕ) : corootInProof ((weightCoroot H I t : H) : CorootCarrier L K) ∈ I := by
  have : ((weightCoroot H I t : H) : CorootCarrier L K) =
      ∑ α ∈ weightInProof_3 H I, ((t : K) ^ equivFinWeight H α) • ((coroot α : H) : CorootCarrier L K) := by
    simp [weightCoroot]
  show ((weightCoroot H I t : H) : CorootCarrier L K) ∈ I.comap (toFunMapAdd_20 L K)
  rw [this]
  exact Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (corootMemI hI hα)
end corootInProof_10

section corootInProof_9
attribute [local instance] Classical.propDecidable
open LieAlgebra LieModule LieAlgebra.IsKilling

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LieAlgebra.IsKilling K (CorootCarrier L K)] {H : LieSubalgebra K (CorootCarrier L K)} [H.IsCartanSubalgebra]

def endInProof_18 (H : LieSubalgebra K (CorootCarrier L K)) [H.IsCartanSubalgebra] (I : adjoinFiniteDimensional n K) (t : ℕ) : Module.End K (MatrixMvPolynomialCondition n K) :=
  (ad L K (corootInProof ((weightCoroot H I t : H) : CorootCarrier L K))).mulVecLin

theorem corootEqZero_2 {I : adjoinFiniteDimensional n K} (hI : inlEqMvPolynomial L I = ⊤) {χ β : Weight K H (CorootCarrier L K)} (hχ : χ ∈ weightInProof_3 H I)
    (hβ : β.IsNonZero) (hWeightNotMem : β ∉ weightInProof_3 H I) : χ (coroot β) = 0 := by
  have h1 : β (coroot χ) = 0 := by
    by_contra h
    exact hWeightNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, iMembership_8 hI (corootMemI hI hχ) h⟩)
  have h2 := LieModule.traceForm_comm K H (CorootCarrier L K) (coroot χ) (coroot β)
  rw [traceForm_coroot, traceForm_coroot, h1] at h2
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero] at h2
  have hNeInProof := inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.mp hχ).2.1)
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (mul_eq_zero.mp h).resolve_left hNeInProof

theorem valueEqZero_1463 {χ : Weight K H (CorootCarrier L K)} (h : ¬ χ.IsNonZero) (a : H) : χ a = 0 := by
  have h' : χ.IsZero := by simpa [Weight.IsNonZero] using h
  exact congrFun h' a

theorem submoduleMembership_138 {I : adjoinFiniteDimensional n K} (hI : inlEqMvPolynomial L I = ⊤) (y : H) (hy : corootInProof (y : CorootCarrier L K) ∈ I) :
    corootInProof (y : CorootCarrier L K) ∈ Submodule.span K
      (((weightInProof_3 H I).image fun α => corootInProof ((coroot α : H) : CorootCarrier L K)) : Set (MatrixMvPolynomialCondition n K)) := by
  let ι : H →ₗ[K] MatrixMvPolynomialCondition n K := (toFunMapAdd_20 L K).comp (H.incl : H →ₗ[K] CorootCarrier L K)
  have hι : ∀ z : H, ι z = corootInProof (z : CorootCarrier L K) := fun _ => rfl
  have htop : ⨆ α : Weight K H (CorootCarrier L K), ⨆ (_ : α.IsNonZero), (K ∙ coroot α) = (⊤ : Submodule K H) := by
    have := congrArg LieSubmodule.toSubmodule (biSup_corootSpace_eq_top (K := K) (H := H) (L := CorootCarrier L K))
    simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule,
      coe_corootSpace_eq_span_singleton] using this
  let U1Impl : Submodule K H := Submodule.span K ((fun α => coroot α) '' ((weightInProof_3 H I : Finset _) : Set (Weight K H (CorootCarrier L K))))
  let U2Impl : Submodule K H := Submodule.span K ((fun α => coroot α) '' {β : Weight K H (CorootCarrier L K) | β.IsNonZero ∧ β ∉ weightInProof_3 H I})
  have hle : (⊤ : Submodule K H) ≤ U1Impl ⊔ U2Impl := by
    rw [← htop]
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases hCardEqBy_37 : α ∈ weightInProof_3 H I
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨α, hCardEqBy_37, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨α, ⟨hα, hCardEqBy_37⟩, rfl⟩)
  obtain ⟨y1Impl, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp (hle (Submodule.mem_top : y ∈ ⊤))
  have extInProof : U1Impl ≤ I.comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact corootMemI hI (Finset.mem_coe.mp hα)
  have hByIdentity_669 : ι y2 ∈ I := by
    have : y2 = y - y1Impl := by rw [← hsum]; abel
    rw [this, map_sub]
    exact sub_mem hy (extInProof hy1)
  have hz : ∀ χ : Weight K H (CorootCarrier L K), χ y2 = 0 := by
    intro χ
    by_cases hValueEqZero_20 : χ.IsNonZero
    · by_cases hTrivSqZeroExt : χ ∈ weightInProof_3 H I
      · have hU2Impl : U2Impl ≤ LinearMap.ker (Weight.toLinear K H (CorootCarrier L K) χ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨β, ⟨hβ, hWeightNotMem⟩, rfl⟩
          show Weight.toLinear K H (CorootCarrier L K) χ (coroot β) = 0
          rw [Weight.toLinear_apply]
          exact corootEqZero_2 hI hTrivSqZeroExt hβ hWeightNotMem
        have := hU2Impl hy2
        rwa [LinearMap.mem_ker, Weight.toLinear_apply] at this
      · by_contra h
        exact hTrivSqZeroExt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hValueEqZero_20, iMembership_8 hI hByIdentity_669 h⟩)
    · exact valueEqZero_1463 hValueEqZero_20 y2
  have polynomialIff_12 : y2 = 0 := by
    have hm : y2 ∈ ⨅ χ : Weight K H (CorootCarrier L K), χ.ker := by
      refine Submodule.mem_iInf _ |>.mpr fun χ => ?_
      simp only [Weight.ker, LinearMap.mem_ker, Weight.toLinear_apply]
      exact hz χ
    rw [iInf_ker_weight_eq_bot] at hm
    exact (Submodule.mem_bot K).mp hm
  have hyyImpl : y = y1Impl := by rw [← hsum, polynomialIff_12, add_zero]
  have hSubmoduleBound_4 : U1Impl ≤ (Submodule.span K
      (((weightInProof_3 H I).image fun α => corootInProof ((coroot α : H) : CorootCarrier L K)) : Set (MatrixMvPolynomialCondition n K))).comap ι := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hα)))
  rw [← hι, hyyImpl]
  exact hSubmoduleBound_4 hy1

theorem corootEqZero_3 {I : adjoinFiniteDimensional n K} (hI : inlEqMvPolynomial L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ weightInProof_3 H I, χ (weightCoroot H I t) ≠ 0)
    {α : Weight K H (CorootCarrier L K)} (hα : α ∈ weightInProof_3 H I) (v : MatrixMvPolynomialCondition n K) :
    ad L K (corootInProof ((coroot α : H) : CorootCarrier L K)) *ᵥ aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) v = 0 := by
  refine corootInProof_2 H (P := fun v => ad L K (corootInProof ((coroot α : H) : CorootCarrier L K)) *ᵥ
      aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) v = 0) (by simp)
    (fun a b ha hb => by rw [map_add, Matrix.mulVec_add, ha, hb, add_zero]) ?_ v
  intro χ y hy
  have hyeImpl : corootInProof y ∈ (endInProof_18 H I t).eigenspace (χ (weightCoroot H I t)) := by
    rw [Module.End.mem_eigenspace_iff, endInProof_18, Matrix.mulVecLin_apply, lieEqSmulOfMemRootSpaceLieEq H _ hy]
  show ad L K (corootInProof ((coroot α : H) : CorootCarrier L K)) *ᵥ aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) (corootInProof y) = 0
  rw [aevalEqEval_68 hyeImpl]
  by_cases hy0 : corootInProof y = 0
  · rw [hy0, smul_zero, Matrix.mulVec_zero]
  have hS := minpolyMembership_5 hyeImpl hy0
  by_cases hWeightCorootEqZero : χ (weightCoroot H I t) = 0
  · have hEvalSubringEqZero : χ (coroot α) = 0 := by
      by_cases hValueEqZero_20 : χ.IsNonZero
      · by_contra h
        exact hreg χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hValueEqZero_20, iMembership_8 hI (corootMemI hI hα) h⟩) hWeightCorootEqZero
      · exact valueEqZero_1463 hValueEqZero_20 _
    rw [Matrix.mulVec_smul, lieEqSmulOfMemRootSpaceLieEq H _ hy, hEvalSubringEqZero, zero_smul, smul_zero]
  · rw [lagrangeBasisEqZero_2 _ (Ne.symm hWeightCorootEqZero) hS, zero_smul, Matrix.mulVec_zero]

theorem aevalMemSubmodule_7 {I : adjoinFiniteDimensional n K} (hI : inlEqMvPolynomial L I = ⊤) (t : ℕ) (hreg : ∀ χ ∈ weightInProof_3 H I, χ (weightCoroot H I t) ≠ 0)
    (v : MatrixMvPolynomialCondition n K) (hvImpl : v ∈ I) :
    aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) v ∈ Submodule.span K
      (((weightInProof_3 H I).image fun α => corootInProof ((coroot α : H) : CorootCarrier L K)) : Set (MatrixMvPolynomialCondition n K)) := by
  set S := Submodule.span K
      (((weightInProof_3 H I).image fun α => corootInProof ((coroot α : H) : CorootCarrier L K)) : Set (MatrixMvPolynomialCondition n K)) with hSdef
  have hnorm : ∀ m x : CorootCarrier L K, corootInProof m ∈ I → corootInProof ⁅m, x⁆ ∈ I := by
    intro m x hm
    have hxn : corootInProof x ∈ inlEqMvPolynomial L I := by rw [hI]; exact Submodule.mem_top
    simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hxn
    exact hxn _ hm
  let I' : LieIdeal K (CorootCarrier L K) :=
    { toSubmodule := I.comap (toFunMapAdd_20 L K)
      lie_mem := fun {x m} hm => by
        show corootInProof ⁅x, m⁆ ∈ I
        rw [← lie_skew]
        exact I.neg_mem (hnorm m x hm) }
  have hLieIdealEqInfCartanSupBiSupRoot := lieIdeal_eq_inf_cartan_sup_biSup_rootSpace (H := H) I'
  have hv' : (show CorootCarrier L K from v) ∈ (I'.restr H).toSubmodule := hvImpl
  rw [hLieIdealEqInfCartanSupBiSupRoot, LieSubmodule.sup_toSubmodule] at hv'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
  rw [LieSubmodule.inf_toSubmodule] at hy
  have hVEqCoroot : v = corootInProof (y + z) := hyz.symm
  change v = corootInProof y + corootInProof z at hVEqCoroot
  rw [hVEqCoroot, map_add]
  refine add_mem ?_ ?_
  ·
    have hyI : corootInProof y ∈ I := (Submodule.mem_inf.mp hy).1
    have fractionInProof : y ∈ H := (Submodule.mem_inf.mp hy).2
    have hbrImpl : endInProof_18 H I t (corootInProof y) = 0 := by
      have h0 : ⁅(weightCoroot H I t : H), (⟨y, fractionInProof⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have := congrArg (fun w : H => corootInProof (w : CorootCarrier L K)) h0
      simp only [LieSubalgebra.coe_bracket] at this
      exact this
    have hyeImpl : corootInProof y ∈ (endInProof_18 H I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hbrImpl
    rw [aevalEqEval_68 hyeImpl]
    by_cases hy0 : corootInProof y = 0
    · rw [hy0, smul_zero]; exact zero_mem _
    rw [lagrangeBasisEqOne _ (minpolyMembership_5 hyeImpl hy0), one_smul]
    exact submoduleMembership_138 hI ⟨y, fractionInProof⟩ hyI
  ·
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) (corootInProof z) ∈ S)
      hz (fun α z hz => ?_) (by rw [valueEqZero_1282, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) (corootInProof a + corootInProof b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    rw [LieSubmodule.iSup_toSubmodule] at hz
    refine Submodule.iSup_induction _ (motive := fun z => aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) (corootInProof z) ∈ S)
      hz (fun hle z hz => ?_) (by rw [valueEqZero_1282, map_zero]; exact zero_mem _) (fun a b ha hb => by
        show aeval (endInProof_18 H I t) (lagrangeBasis_2 (endInProof_18 H I t) 0) (corootInProof a + corootInProof b) ∈ S
        rw [map_add]; exact add_mem ha hb)
    have hWeightIdentity : α.val ∈ weightInProof_3 H I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, LieSubalgebra.isNonZero_coe_root α, fun y hy => hle hy⟩
    have hyeImpl : corootInProof z ∈ (endInProof_18 H I t).eigenspace (α.val (weightCoroot H I t)) := by
      rw [Module.End.mem_eigenspace_iff, endInProof_18, Matrix.mulVecLin_apply, lieEqSmulOfMemRootSpaceLieEq H _ hz]
    rw [aevalEqEval_68 hyeImpl]
    by_cases hz0Impl : corootInProof z = 0
    · rw [hz0Impl, smul_zero]; exact zero_mem _
    rw [lagrangeBasisEqZero_2 _ (Ne.symm (hreg _ hWeightIdentity)) (minpolyMembership_5 hyeImpl hz0Impl), zero_smul]
    exact zero_mem _
theorem haveILieAlgebra : RangeIdentityColIdentityCondition := by
  intro n L K _ _ _ I hpts hI
  haveI := lieAlgebraIsKilling_9 L K hpts
  obtain ⟨x0, hx0⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := CorootCarrier L K)
  haveI : (LieSubalgebra.engel K x0).IsCartanSubalgebra := hx0
  have hNormalIdentity : inlEqMvPolynomial L I = ⊤ := hI.1.2
  obtain ⟨t, ht⟩ := weightNeZero (LieSubalgebra.engel K x0) I
  have hreg : ∀ χ ∈ weightInProof_3 (LieSubalgebra.engel K x0) I, χ (weightCoroot (LieSubalgebra.engel K x0) I t) ≠ 0 :=
    fun χ hχ => by rw [weightCorootEqWeightPolynomial]; exact_mod_cast ht χ hχ
  have hLieSubalgebraIdentity_2 := rangeIdentityEqTop (LieSubalgebra.engel K x0) _ fun χ => ⟨_, weightCorootEqWeightPolynomial (LieSubalgebra.engel K x0) I t χ⟩
  have hP0 : ∀ b, colIdentity L K (corootInProof ((weightCoroot (LieSubalgebra.engel K x0) I t : LieSubalgebra.engel K x0) : CorootCarrier L K)) b = 0 →
      aeval (endInProof_18 (LieSubalgebra.engel K x0) I t) (lagrangeBasis_2 (endInProof_18 (LieSubalgebra.engel K x0) I t) 0) b = b := by
    intro b hb
    have hbe : b ∈ (endInProof_18 (LieSubalgebra.engel K x0) I t).eigenspace 0 := by
      rw [Module.End.mem_eigenspace_iff, zero_smul]; exact hb
    rw [aevalEqEval_68 hbe]
    by_cases h0 : b = 0
    · simp [h0]
    rw [lagrangeBasisEqOne _ (minpolyMembership_5 hbe h0), one_smul]
  refine ⟨_, weightCorootMemI hNormalIdentity t, hLieSubalgebraIdentity_2, (weightInProof_3 (LieSubalgebra.engel K x0) I).image fun α =>
    corootInProof ((LieAlgebra.IsKilling.coroot α : LieSubalgebra.engel K x0) : CorootCarrier L K), ?_, ?_⟩
  · intro a ha
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨corootMemI hNormalIdentity hα, rangeIdentityEqTop _ _ fun χ => ⟨_, corootIdentity _ α χ⟩, fun b hb => ?_⟩
    rw [← hP0 b hb]
    exact corootEqZero_3 hNormalIdentity t hreg hα b
  · intro b hb hbrImpl
    rw [← hP0 b hbrImpl]
    exact aevalMemSubmodule_7 hNormalIdentity t hreg b hb
end corootInProof_9

end PureShimura.E7
