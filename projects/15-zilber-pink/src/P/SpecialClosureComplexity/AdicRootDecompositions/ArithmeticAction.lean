import P.SpecialClosureComplexity.AdicRootDecompositions.Erase
import P.SpecialClosureComplexity.AdicRootDecompositions.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)

section
variable {R S φ : Type} [CommRing R] [CommRing S] [FunLike φ R S] [RingHomClass φ R S] (f : φ) {n : ℕ} {L : LieLattice n} {a b c : Type}
theorem valuationStrictBound [Fintype b] (A : Matrix a b R) (x : b → R) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem ofRealIdentity_4 [Fintype b] (A : Matrix a b R) (B : Matrix b c R) : (A * B).map f = A.map f * B.map f := Matrix.map_mul
theorem subIff_2 (x : MatrixMvPolynomialCondition n R) : (ad L R x).map f = ad L S (f ∘ x) := by ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem aevalMatrixEq : (isKillingDistinct L R).map f = isKillingDistinct L S := by ext i j; simp [isKillingDistinct]
theorem aevalInProof (A B : Matrix a b R) : (A - B).map f = A.map f - B.map f := by ext i j; simp
theorem matrixEqZero_4 : (0 : Matrix a b R).map f = 0 := by ext i j; simp
theorem matrixEqOne_4 : (1 : FlipCondition n R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem valuationSubringInProof_28 (x y : a → R) : f ∘ (x - y) = f ∘ x - f ∘ y := by ext i; simp
theorem addIdentity_269 (x y : a → R) : f ∘ (x + y) = f ∘ x + f ∘ y := by ext i; simp
theorem mapsEq (t : R) (x : a → R) : f ∘ (t • x) = f t • f ∘ x := by ext i; simp
theorem valueEqZero_36 : f ∘ (0 : a → R) = 0 := by ext i; simp
theorem singleIdentity_59 (i : Fin n) : f ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n R) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]
theorem natDegreeNeEval (P : MatrixMvPolynomialCondition n R → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y)) (s : ∀ i (t : R), P (t • Pi.single i 1)) (x : MatrixMvPolynomialCondition n R) :
    P x := by
  rw [pi_eq_sum_univ' x]; exact Finset.sum_induction _ P ad z fun i _ => s i _
theorem mapMatrixInProof {g : FlipCondition n R} (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (g.map f) := natDegreeNeEval _ (by simp [PureShimura.L.valueEqZero]) (fun x y p q => by
    rw [mulVec_add, PureShimura.L.addIdentity_2, PureShimura.L.addIdentity_2, mul_add, add_mul, p, q]) fun i t => by
  rw [mulVec_smul, PureShimura.L.matrixMapSmulEq, PureShimura.L.matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, ← singleIdentity_59 f, ← valuationStrictBound, ← subIff_2, ← subIff_2, ← ofRealIdentity_4, ← ofRealIdentity_4, h]
theorem mapDomainEqDegree {𝕜 : Type} [CommRing 𝕜] [Algebra 𝕜 R] {m : ℕ} {A : Matrix (Fin m) (Fin n) R} {M : FlipCondition n R} {N : FlipCondition m R}
    (h : A * M = N * A) (p : 𝕜[X]) : A * aeval M p = aeval N p * A := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  · rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h,
      Matrix.mul_assoc]
theorem arithmeticActionImpl {A : FlipCondition n R} {μ : R} {y : MatrixMvPolynomialCondition n R} (hy : A *ᵥ y = μ • y) (p : R[X]) : aeval A p *ᵥ y = p.eval μ • y := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  · rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, hy, mulVec_smul, ih, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem aEqB_2 [Fintype b] [DecidableEq b] {A B : Matrix a b R} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B := by
  ext i j; simpa using congrFun (h (Pi.single j 1)) i
end

section
variable {n : ℕ} {L : LieLattice n} {K K' φ : Type} [Field K] [Field K'] [FunLike φ K K'] [RingHomClass φ K K'] (f : φ) {v : Val K}
  {g : GL (Fin n) K} {a b : Type}
theorem subMemSubmodule_2 {x y : a → K} (h : f ∘ x = f ∘ y) : x = y := funext fun i => (f : K →+* K').injective (congrFun h i)
theorem aEqB_10 {A B : Matrix a b K} (h : A.map f = B.map f) : A = B :=
  Matrix.ext fun i j => (f : K →+* K').injective (congrFun (congrFun h i) j)
theorem mulIff_2 {S : Set (FlipCondition n K)} : g ∈ comapIffValuation_2 S ↔ ∀ z ∈ S, z * g.1 = g.1 * z := (Submonoid.mem_units_iff _ _).trans
  ⟨fun h => Submonoid.mem_centralizer_iff.1 h.1, fun h => ⟨Submonoid.mem_centralizer_iff.2 h,
    Submonoid.mem_centralizer_iff.2 fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem mulIff_3 {z : FlipCondition n K} : g ∈ comapIffValuation_2 {z} ↔ z * g.1 = g.1 * z := by simp [mulIff_2]
theorem aIdentity_7 {x : MatrixMvPolynomialCondition n K} : g ∈ rangeIdentity_2 x ↔ g.1 *ᵥ x = x := (Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, by
  change g⁻¹.1 *ᵥ x = x
  conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem iffSubmoduleMemIInf : g ∈ G L K ↔ MvPolynomialIsHomogeneousCondition L g.1 ∧ ∀ z ∈ cenImpl L K, z * g.1 = g.1 * z := Subgroup.mem_inf.trans (and_congr
  ((Submonoid.mem_units_iff _ _).trans ⟨fun h => h.1, fun h => ⟨h, h.fderivIdentity g.mul_inv⟩⟩) mulIff_2)
theorem aevalGtEval {z : FlipCondition n K} (h : z ∈ cenImpl L K) : z.map f ∈ cenImpl L K' := natDegreeNeEval _ (by simp [PureShimura.L.valueEqZero]) (fun x y p q => by
    rw [PureShimura.L.addIdentity_2, mul_add, add_mul, p, q]) fun i t => by
  rw [PureShimura.L.matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, ← singleIdentity_59 f, ← subIff_2, ← ofRealIdentity_4, ← ofRealIdentity_4, h]
theorem mulIdentity_1002 (f : K →+* K') {A : FlipCondition n K} (h : ∀ z ∈ cenImpl L K, z * A = A * z) : ∀ z ∈ cenImpl L K', z * A.map f = A.map f * z := by
  intro z m
  letI := f.toAlgebra
  have p (μ : K' →ₗ[K] K) (B : FlipCondition n K) : (z * B.map f).map μ = z.map μ * B ∧ (B.map f * z).map μ = B * z.map μ := by
    have e (s : K) (t : K') : μ (f s * t) = s * μ t := μ.map_smul s t
    constructor <;> ext i j <;> simp only [map_apply, Matrix.mul_apply, map_sum]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, e, mul_comm]
    · exact Finset.sum_congr rfl fun k _ => e _ _
  ext i j
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => ?_)
  have := h (z.map μ) fun x => by rw [← (p μ _).1, ← (p μ _).2, subIff_2, m]
  rw [← (p μ _).1, ← (p μ _).2] at this
  rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
theorem generalLinearGroupMembership (f : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map f g ∈ G L K' :=
  iffSubmoduleMemIInf.2 ⟨mapMatrixInProof f (iffSubmoduleMemIInf.1 h).1, mulIdentity_1002 f (iffSubmoduleMemIInf.1 h).2⟩
theorem depIdentity_8 {z : FlipCondition n K} (hz : z ∈ cenImpl L K) (a : MatrixMvPolynomialCondition n K) : ad L K (z *ᵥ a) = z * ad L K a := aEqB_2 fun y => by
  rw [PureShimura.L.mulVecDotProductEq, mulVec_mulVec, ← hz y, ← mulVec_mulVec, PureShimura.L.mulVecDotProductEq y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem mulIdentity_236 {z : FlipCondition n K} (hz : z ∈ cenImpl L K) : zᵀ * isKillingDistinct L K = isKillingDistinct L K * z := PureShimura.L.mvPolynomialIdentity_4 fun x y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, PureShimura.L.traceIdentity, PureShimura.L.traceIdentity, depIdentity_8 hz, depIdentity_8 hz, hz x, mul_assoc]
theorem iffEndMemEigenspaceIff {h y : MatrixMvPolynomialCondition n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]
theorem yMembership_2 {h y : MatrixMvPolynomialCondition n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy
theorem submoduleISupInduction_2 {h : MatrixMvPolynomialCondition n K} {I : ℤ → Prop} (P : MatrixMvPolynomialCondition n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j, I j → ∀ y ∈ wt L h j, P y) {y : MatrixMvPolynomialCondition n K} (m : y ∈ ⨆ j, ⨆ _ : I j, wt L h j) : P y :=
  Submodule.iSup_induction _ (motive := P) m (fun j x m => Submodule.iSup_induction _ (motive := P) m (w j) z ad) z ad
theorem iccISupSubtypeEq {c : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) (P : MatrixMvPolynomialCondition n K → Prop) (z : P 0) (ad : ∀ x y, P x → P y → P (x + y))
    (w : ∀ j ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h j, P y) (y : MatrixMvPolynomialCondition n K) : P y := submoduleISupInduction_2 P z ad w (hz.ge Submodule.mem_top)
theorem mulEqSubring {c : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) {A B : Matrix a (Fin n) K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B :=
  aEqB_2 (iccISupSubtypeEq hz _ (by simp) (fun x y p q => by rw [mulVec_add, mulVec_add, p, q]) e)
theorem topUniqueBiSupMono {c c' : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) (hc : c ≤ c') : Zd L c' h :=
  top_unique (hz.ge.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))
theorem mulVecMulVecMulVecSmulMem_4 {h y : MatrixMvPolynomialCondition n K} {i : ℤ} : f ∘ y ∈ wt L (f ∘ h) i ↔ y ∈ wt L h i := by
  rw [iffEndMemEigenspaceIff, iffEndMemEigenspaceIff, ← subIff_2, ← valuationStrictBound, ← map_intCast f, ← mapsEq]; exact ⟨subMemSubmodule_2 f, congrArg _⟩
theorem comapBound_2 {h y : MatrixMvPolynomialCondition n K} {i : ℤ} (m : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i :=
  submoduleISupInduction_2 (f ∘ · ∈ lo L (f ∘ h) i) (by simp [valueEqZero_36]) (fun x y p q => by simpa only [addIdentity_269] using add_mem p q)
    (fun _ p _ q => yMembership_2 p ((mulVecMulVecMulVecSmulMem_4 f).2 q)) m
theorem mulVecMulVecMulVecSmulMem_3 {m : ℕ} {L' : LieLattice m} {A : Matrix (Fin m) (Fin n) K} {h y : MatrixMvPolynomialCondition n K} {h' : MatrixMvPolynomialCondition m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ wt L h i) : A *ᵥ y ∈ wt L' h' i := by
  rw [iffEndMemEigenspaceIff] at *; rw [mulVec_mulVec, ← e, ← mulVec_mulVec, p, mulVec_smul]
theorem mulVecAddAddMemMem {m : ℕ} {L' : LieLattice m} {A : Matrix (Fin m) (Fin n) K} {h y : MatrixMvPolynomialCondition n K} {h' : MatrixMvPolynomialCondition m K} (e : A * ad L K h = ad L' K h' * A)
    {i : ℤ} (p : y ∈ lo L h i) : A *ᵥ y ∈ lo L' h' i :=
  submoduleISupInduction_2 (A *ᵥ · ∈ lo L' h' i) (by simp) (fun x y p q => by simpa only [mulVec_add] using add_mem p q)
    (fun _ p _ q => yMembership_2 p (mulVecMulVecMulVecSmulMem_3 e q)) p
theorem submoduleMembership_16 {h x y : MatrixMvPolynomialCondition n K} {i j : ℤ} (p : x ∈ wt L h i) (q : y ∈ wt L h j) : ad L K x *ᵥ y ∈ wt L h (i + j) := by
  rw [iffEndMemEigenspaceIff] at *
  rw [mulVec_mulVec, eq_add_of_sub_eq (PureShimura.L.mulIdentity_3 h x).symm, p, PureShimura.L.matrixMapSmulEq, add_mulVec, ← mulVec_mulVec, q, mulVec_smul, smul_mulVec,
    Int.cast_add, add_smul]
theorem natAbsIsNonarchimedean {z : K} (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  by_contra c
  rw [not_le] at c
  have c0 := one_pos.trans c
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have := logBound_12 (v := v) (r := v.ν z ^ p.natDegree / v.ν z) (f := fun i => algebraMap ℤ K (p.coeff i) * z ^ i)
    (Finset.range p.natDegree) (by positivity) fun i hi => by
      rw [map_mul, map_pow, le_div_iff₀ c0, mul_assoc, ← pow_succ]
      exact (mul_le_of_le_one_left (by positivity) (oneBound_126 v _)).trans (pow_le_pow_right₀ c.le (Finset.mem_range.1 hi))
  rw [e, AbsoluteValue.map_neg, map_pow] at this
  exact this.not_gt (div_lt_self (by positivity) c)

variable [CharZero K] [CharZero K']
def primrecGtEncode (s : Finset ℤ) : ℚ[X] := ∏ i ∈ s, (X - C (i : ℚ))
theorem aevalEqProd_11 (s : Finset ℤ) (μ : K) : aeval μ (primrecGtEncode s) = ∏ i ∈ s, (μ - i) := by simp [primrecGtEncode, map_prod]
theorem yMembership_27 (h : MatrixMvPolynomialCondition n K) (s : Finset ℤ) : ∀ y, aeval (ad L K h) (primrecGtEncode s) *ᵥ y = 0 → y ∈ ⨆ i ∈ s, wt L h i := by
  induction s using Finset.induction_on with
  | empty => intro y e; simpa [primrecGtEncode] using e
  | insert a s ha ih =>
    intro y e
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (a : ℚ)) (p := primrecGtEncode s)
    have n0 : (primrecGtEncode s).eval (a : ℚ) ≠ 0 := by
      rw [← coe_aeval_eq_eval, aevalEqProd_11]
      exact Finset.prod_ne_zero_iff.2 fun i m z => ha (Int.cast_injective (sub_eq_zero.1 z) ▸ m)
    rw [show primrecGtEncode (insert a s) = (X - C (a : ℚ)) * primrecGtEncode s from Finset.prod_insert ha] at e
    rw [Finset.iSup_insert, ← Submodule.smul_mem_iff _ (Rat.cast_ne_zero.2 n0 : (_ : K) ≠ 0), Rat.cast_smul_eq_qsmul, show (primrecGtEncode s).eval (a : ℚ) • y = aeval (ad L K h) (primrecGtEncode s) *ᵥ y +
      -(aeval (ad L K h) ((X - C (a : ℚ)) * Q) *ᵥ y) by
        rw [← hQ, map_sub, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; abel]
    refine Submodule.add_mem_sup (iffEndMemEigenspaceIff.2 (sub_eq_zero.1 ?_)) (neg_mem (ih _ ?_))
    · rw [← e, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    · rw [mulVec_mulVec, ← map_mul, show primrecGtEncode s * ((X - C (a : ℚ)) * Q) = Q * ((X - C (a : ℚ)) * primrecGtEncode s) by ring, map_mul,
        ← mulVec_mulVec, e, mulVec_zero]
theorem aevalIff_49 {c : ℕ} {h : MatrixMvPolynomialCondition n K} : Zd L c h ↔ aeval (ad L K h) (primrecGtEncode (Finset.Icc (-c) c)) = 0 :=
  ⟨fun z => mulEqSubring z fun i m y p => by
    rw [aevalIdentity_219 (iffEndMemEigenspaceIff.1 p), aevalEqProd_11, Finset.prod_eq_zero (f := fun j : ℤ => (i : K) - j) (Finset.mem_Icc.2 m) (sub_self _), zero_smul, zero_mulVec],
  fun e => top_unique fun y _ => by simpa only [Finset.mem_Icc, Set.mem_Icc] using yMembership_27 h _ y ((congrArg (· *ᵥ y) e).trans (zero_mulVec y))⟩
theorem aevalIdentity_47 (A : FlipCondition n K) (p : ℚ[X]) : (aeval A p).map f = aeval (A.map f) p :=
  (aeval_algHom_apply ((f : K →+* K').mapMatrix : FlipCondition n K →+* FlipCondition n K').toRatAlgHom A p).symm
theorem iffAevalIffSubIff {c : ℕ} {h : MatrixMvPolynomialCondition n K} : Zd L c (f ∘ h) ↔ Zd L c h := by
  rw [aevalIff_49, aevalIff_49, ← subIff_2, ← aevalIdentity_47, ← matrixEqZero_4 f]; exact ⟨aEqB_10 f, congrArg (Matrix.map · f)⟩
theorem topUniqueLeBiSup (c : ℕ) : Zd L c (0 : MatrixMvPolynomialCondition n K) := top_unique fun y _ =>
  le_biSup (s := Set.Icc (-c : ℤ) c) (wt L (0 : MatrixMvPolynomialCondition n K)) (i := 0) (by simp) (iffEndMemEigenspaceIff.2 (by simp [PureShimura.L.valueEqZero]))
theorem univGtPow {c : ℕ} {h : MatrixMvPolynomialCondition n K} (z : Zd L c h) {M : FlipCondition n K} {μ : ℤ → K} (e : ∀ i, ∀ y ∈ wt L h i, M *ᵥ y = μ i • y)
    (j : Set.InjOn μ (Set.Icc (-c) c)) (r : ℤ → K) : ∃ p : K[X], ∀ i, ∀ y ∈ wt L h i, aeval M p *ᵥ y = r i • y := by
  classical
  refine ⟨Lagrange.interpolate (Finset.Icc (-c : ℤ) c) μ r, fun i y m => ?_⟩
  by_cases hi : i ∈ Set.Icc (-c : ℤ) c
  · rw [arithmeticActionImpl (e i y m), Lagrange.eval_interpolate_at_node _ (by rwa [Finset.coe_Icc]) (Finset.mem_Icc.2 hi)]
  · simp [yEqZero_9 L z hi m]
theorem tor {c : ℕ} {x : MatrixMvPolynomialCondition n K} (z : Zd L c x) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ i, ∀ y ∈ wt L x i, t.1 *ᵥ y = u ^ i • y) ∧
    ∀ M, M * ad L K x = ad L K x * M → M * t.1 = t.1 * M := by
  obtain ⟨p, hp⟩ := univGtPow z (fun _ _ => iffEndMemEigenspaceIff.1) Int.cast_injective.injOn (u ^ ·)
  obtain ⟨q, hq⟩ := univGtPow z (fun _ _ => iffEndMemEigenspaceIff.1) Int.cast_injective.injOn fun i => (u ^ i)⁻¹
  have e : aeval (ad L K x) p * aeval (ad L K x) q = 1 := mulEqSubring z fun i _ y m => by
    rw [← mulVec_mulVec, hq i y m, mulVec_smul, hp i y m, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ u0), one_smul, one_mulVec]
  refine ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, iffSubmoduleMemIInf.2 ⟨show MvPolynomialIsHomogeneousCondition L (aeval (ad L K x) p) from iccISupSubtypeEq z _ (by simp [PureShimura.L.valueEqZero]) (fun x y p q => by
    rw [mulVec_add, PureShimura.L.addIdentity_2, PureShimura.L.addIdentity_2, mul_add, add_mul, p, q]) fun i _ a m => mulEqSubring z fun j _ y m' => ?_,
    fun M m => mapDomainEqDegree (m x) p⟩, hp, fun M m => mapDomainEqDegree m p⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hp _ _ (submoduleMembership_16 m m'), hp i a m, hp j y m', PureShimura.L.matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
theorem containsSpecialLinearLeTrans {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) {c c' : ℕ} {b : ℝ} (ok : SubringLamCondition L v c b) (hπ : ∀ i, matrixInProof_25 v b (R.π i)) {a : MatrixMvPolynomialCondition n K}
    (m : a ∈ T) (z : Zd L c' a) : subringInProof v (b * b) a := by
  have b0Impl := one_pos.le.trans (oneLeMul_3 v L ok).1
  have e : ad L K a = ∑ i, R.α i a • R.π i := aEqB_2 fun y => by
    have := (R.mulEqDiagonal_2 a m).1 _ (R.dec y).1
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this, sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [smul_mulVec, ← ht, mulVec_smul, ((R.mulEqDiagonal_2 a m).2 i).1, smul_comm]
  have p : matrixInProof_25 v b (ad L K a) := fun j k => by
    rw [e, Matrix.sum_apply]
    refine logBound_12 _ b0Impl fun i _ => ?_
    have := aevalIdentity_219 ((R.mulEqDiagonal_2 a m).2 i).1 (primrecGtEncode (Finset.Icc (-c') c'))
    rw [aevalIff_49.1 z, zero_mulVec, aevalEqProd_11, eq_comm, smul_eq_zero_iff_left (R.continuousLinearMapProj i).1, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    rw [sub_eq_zero.1 ht, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (v.ν.nonneg _) (oneBound_126 v t)).trans (hπ i j k)
  have q : subringInProof v (1 * b) (isKillingDistinct L K *ᵥ a) := fun j => by
    rw [← single_one_dotProduct j (isKillingDistinct L K *ᵥ a), PureShimura.L.traceIdentity]
    exact logBound_12 _ (by positivity) fun i _ => (matrixInProof_487 v L one_pos.le (x := Pi.single j 1) fun k => by
      by_cases h : k = j <;> simp [h]).mul p one_pos.le b0Impl i i
  have r : matrixInProof_25 v 1 (isKillingDistinct L K).adjugate := fun i j => by
    rw [← aevalMatrixEq (Int.castRingHom K), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact oneBound_126 v _
  intro i
  have s := r.inlIdentity q one_pos.le (by positivity) i
  have o := ok.2
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, one_mul, one_mul] at s
  rw [map_mul] at o
  have o' := o.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.ν.nonneg _) (oneBound_184 v _)) b0Impl)
  exact (le_mul_of_one_le_left (v.ν.nonneg _) o').trans (mul_assoc b _ _ ▸ mul_le_mul_of_nonneg_left s b0Impl)
end

section
variable {l : ℕ} [Fact l.Prime]
theorem instValuationSubringMax {q : ℕ} (h : 0 < q) : ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ q.factorization l := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ Fact.out,
    _root_.zpow_neg, inv_inv, zpow_natCast]
theorem factorizationIdentity_2 (v : valuationSubringInProof l) {q : ℕ} (h : 0 < q) : (v.ν q)⁻¹ = (l : ℝ) ^ q.factorization l := by rw [← map_natCast v.κ, v.nm, instValuationSubringMax h]
theorem matrixToVal (v : valuationSubringInProof l) {a b : Type} {q : ℕ} (h : 0 < q) {A : Matrix a b ℂ} (z : MatrixCastCondition q A) (σ : ℂ ≃+* ℂ) :
    matrixInProof_25 v.toVal (l ^ q.factorization l) (A.map σ) := fun i j => by
  have := natAbsIsNonarchimedean (v := v.toVal) ((z i j).map (σ : ℂ →+* ℂ).toIntAlgHom)
  have p : 0 < v.ν q := v.ν.pos (Nat.cast_ne_zero.2 h.ne')
  rw [← factorizationIdentity_2 v h, ← mul_one (v.ν q)⁻¹, le_inv_mul_iff₀ p]
  simpa using this
end
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
