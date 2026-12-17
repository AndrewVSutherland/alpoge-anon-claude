import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SinCommute
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ScalarEvalCharpoly
import P.PureShimuraVarieties.HermitianSymmetricDomains.CardGtPts
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.sourceInProof
open Matrix Finset TraceFormEmbeddings PureShimura.L PureShimura.Top.U
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition Pair)
open InvariantKernel (instValuationSubringMax)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2)
variable {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {b c d m : ℕ}
theorem valuationBound_5 {κ : Type} [Fintype κ] {W : Submodule R (κ → R)} {x : κ → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, (fun i => (φ (x i) : R)) ∈ W) : x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ R
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : R) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem xMemW_3 (W : Submodule R (Matrix (Fin b) (Fin c) R)) {X : Matrix (Fin b) (Fin c) R} (h : ∀ φ : R →ₗ[ℚ] ℚ, mvPolynomialInProof_5 R (X.map φ) ∈ W) : X ∈ W :=
  valuationBound_5 (W := W.comap (LinearEquiv.curry R R _ _).toLinearMap) (x := fun i : Fin b × Fin c => X i.1 i.2) h
theorem pm (φ : R →ₗ[ℚ] ℚ) (x : R) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem mvPolynomialEqMul_4 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin c) (Fin d) ℚ) : (X * mvPolynomialInProof_5 R A).map φ = X.map φ * A :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, mvPolynomialInProof_5, map_sum, mul_comm (X i _), pm, mul_comm (φ _)]
theorem mvPolynomialEqMul_3 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin d) (Fin b) ℚ) : (mvPolynomialInProof_5 R A * X).map φ = A * X.map φ :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, mvPolynomialInProof_5, map_sum, pm]
theorem mvPolynomialIdentity_274 (φ : R →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition b R) (A : Matrix (Fin d) (Fin b) ℚ) : φ ∘ (mvPolynomialInProof_5 R A *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_apply, mvPolynomialInProof_5, map_sum, pm]
theorem arithmeticGeneratorsConditionEq (φ : R →ₗ[ℚ] ℚ) {X : FlipCondition m R} {A : FlipCondition m ℚ} (h : X * mvPolynomialInProof_5 R A = mvPolynomialInProof_5 R A * X) : X.map φ * A = A * X.map φ := by
  rw [← mvPolynomialEqMul_4, h, mvPolynomialEqMul_3]
variable (R) in
def subringMonomial : FlipCondition m ℚ →ₐ[ℚ] FlipCondition m R := (Algebra.ofId ℚ R).mapMatrix
theorem mvPolynomialEqSubringMonomial (A : FlipCondition m ℚ) : mvPolynomialInProof_5 R A = subringMonomial R A := rfl
theorem mvPolynomialIdentity_76 (τ : R →+* R') (A : Matrix (Fin b) (Fin c) ℚ) : (mvPolynomialInProof_5 R A).map τ = mvPolynomialInProof_5 R' A := Matrix.ext fun _ _ => map_ratCast τ _
theorem mvPolynomialMemAdjoin {a x : FlipCondition m ℚ} (h : x ∈ Algebra.adjoin ℚ {a}) : mvPolynomialInProof_5 R x ∈ Algebra.adjoin R {mvPolynomialInProof_5 R a} :=
  Algebra.adjoin_le (S := ((Algebra.adjoin R {mvPolynomialInProof_5 R a}).restrictScalars ℚ).comap (subringMonomial R)) (Set.singleton_subset_iff.2
    (Algebra.self_mem_adjoin_singleton R _)) h
theorem adjoinMembership_10 (φ : R →ₗ[ℚ] ℚ) {a : FlipCondition m ℚ} {x : FlipCondition m R} (h : x ∈ Algebra.adjoin R {mvPolynomialInProof_5 R a}) : x.map φ ∈ Algebra.adjoin ℚ {a} := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [Polynomial.aeval_eq_sum_range, show ∀ x : FlipCondition m R, x.map φ = φ.mapMatrix x from fun _ => rfl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [mvPolynomialEqSubringMonomial, ← map_pow, show φ.mapMatrix (P.coeff i • subringMonomial R (a ^ i)) = φ (P.coeff i) • a ^ i from Matrix.ext fun _ _ =>
    (congrArg φ (mul_comm _ _)).trans ((pm φ _ _).trans (mul_comm _ _))]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) _) _
theorem adjugateEqA {S A : Type} [CommRing S] [Ring A] [Algebra S A] {a x : A} (h : x ∈ Algebra.adjoin S {a * a}) : x ∈ Algebra.adjoin S {a} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton S a) (Algebra.self_mem_adjoin_singleton S a))) h
theorem mulIdentity_573 {S : Type} [CommRing S] {ψ a x : FlipCondition m S} (s : aᵀ * ψ = -(ψ * a)) (h : x ∈ Algebra.adjoin S {a * a}) : xᵀ * ψ = ψ * x := by
  induction h using Algebra.adjoin_induction with
  | mem x h => rw [h, transpose_mul, mul_assoc, s, mul_neg, ← mul_assoc, s, neg_mul, neg_neg, mul_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ u v => rw [transpose_add, add_mul, mul_add, u, v]
  | mul x y p q u v => rw [transpose_mul, mul_assoc, u, ← mul_assoc, v, mul_assoc, mulIdentity_34 (mulIdentity_34 rfl p).symm q]
variable (R) in
def matrixZModEqEval_2 (ρ : Fin b → FlipCondition m ℚ) : MatrixMvPolynomialCondition b R →ₗ[R] FlipCondition m R := Fintype.linearCombination R fun k => mvPolynomialInProof_5 R (ρ k)
section
variable (ρ : Fin b → FlipCondition m ℚ)
theorem mvPolynomialIdentity_143 (u : MatrixMvPolynomialCondition b R) : matrixZModEqEval_2 R ρ u = ∑ k, u k • mvPolynomialInProof_5 R (ρ k) := rfl
theorem mvPolynomialIdentity_228 (x : MatrixMvPolynomialCondition b ℚ) : mvPolynomialInProof_5 R (∑ k, x k • ρ k) = matrixZModEqEval_2 R ρ (subIffIdeal R x) := Matrix.ext fun i j => by simp [mvPolynomialIdentity_143, mvPolynomialInProof_5, subIffIdeal, Matrix.sum_apply]
theorem sumIdentity_226 (φ : R →ₗ[ℚ] ℚ) (u : MatrixMvPolynomialCondition b R) : (matrixZModEqEval_2 R ρ u).map φ = ∑ k, φ (u k) • ρ k := Matrix.ext fun i j => by
  simp [mvPolynomialIdentity_143, mvPolynomialInProof_5, Matrix.sum_apply, mul_comm (u _), pm, mul_comm (φ _)]
theorem matrixMvPolynomialEq (τ : R →+* R') (u : MatrixMvPolynomialCondition b R) : (matrixZModEqEval_2 R ρ u).map τ = matrixZModEqEval_2 R' ρ (τ ∘ u) := Matrix.ext fun i j => by simp [mvPolynomialIdentity_143, mvPolynomialInProof_5, Matrix.sum_apply]
theorem singleEqMvPolynomial (k) : matrixZModEqEval_2 R ρ (Pi.single k 1) = mvPolynomialInProof_5 R (ρ k) := by simp [matrixZModEqEval_2]
theorem sumIdentity_126 (S : Matrix (Fin b) (Fin c) R) (x : MatrixMvPolynomialCondition c R) : matrixZModEqEval_2 R ρ (S *ᵥ x) = ∑ k, x k • matrixZModEqEval_2 R ρ (Sᵀ k) := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [mulVec, dotProduct, mul_comm]
variable {ρ} in
theorem natDegreeNeEval {ρ' : Fin c → FlipCondition d ℚ} {W : Matrix (Fin m) (Fin d) R} {S : Matrix (Fin b) (Fin c) R}
    (h : ∀ k, W * mvPolynomialInProof_5 R (ρ' k) = matrixZModEqEval_2 R ρ (Sᵀ k) * W) (x : MatrixMvPolynomialCondition c R) : W * matrixZModEqEval_2 R ρ' x = matrixZModEqEval_2 R ρ (S *ᵥ x) * W := by
  simp only [sumIdentity_126, mvPolynomialIdentity_143 ρ', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
variable (R) in
def mvPowerSeriesDvdDiagonal : Subalgebra R (FlipCondition b R × FlipCondition m R) where
  carrier := {x | ∀ u, matrixZModEqEval_2 R ρ (x.1 *ᵥ u) = x.2 * matrixZModEqEval_2 R ρ u}
  mul_mem' {x y} p q u := by rw [Prod.fst_mul, Prod.snd_mul, ← mulVec_mulVec, p, q, mul_assoc]
  add_mem' {x y} p q u := by rw [Prod.fst_add, Prod.snd_add, add_mulVec, map_add, p, q, add_mul]
  algebraMap_mem' r u := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {ρ} in
theorem sumIdentityMulSumMem (τ : R →+* R') {X Y} (h : (X, Y) ∈ mvPowerSeriesDvdDiagonal R ρ) : (X.map τ, Y.map τ) ∈ mvPowerSeriesDvdDiagonal R' ρ := fun u => by
  rw [sumIdentity_126, mvPolynomialIdentity_143, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← mvPolynomialIdentity_76 τ, ← Matrix.map_mul, ← singleEqMvPolynomial, ← h, matrixMvPolynomialEq, mulVec_single_one]; rfl
variable {ρ} in
theorem completeSpaceCoeMemConnected {B : Fin b → FlipCondition m ℚ} (h : ∑ k, ρ k * B k = 1) {x y : FlipCondition m R} (e : ∀ u, x * matrixZModEqEval_2 R ρ u = y * matrixZModEqEval_2 R ρ u) : x = y := by
  rw [← mul_one x, ← mul_one y, ← mvPolynomialEqOne, ← h]
  simp only [mvPolynomialIdentity_51, mvPolynomialIdentity_15, mul_sum, ← mul_assoc, ← singleEqMvPolynomial, e]
end
variable {D : Dt} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ} {y v : MatrixMvPolynomialCondition D.n ℝ}
theorem traceIdentityMulVecNegMem (φ : R →ₗ[ℚ] ℚ) {X : FlipCondition D.n R} (h : X ∈ prodGt D.L R) : X.map φ ∈ TrdegOverCondition_2 D := fun x => arithmeticGeneratorsConditionEq φ (mvPolynomialIdentity_24 (R := R) x ▸ mvPolynomialIff_2.1 h _)
theorem traceIdentityMulVecNegEq (h : PpImpl D.L y v) (u) : u ⬝ᵥ D.summableGtExp y *ᵥ v = u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v := by rw [TorCondition.traceIdentity_2, h, mulVec_neg, dotProduct_neg, neg_neg]
theorem iffMulVecNegNegEqIffEqNeg (h : y ∈ D.X) : v ∈ D.pp y ↔ PpImpl D.L y v := ⟨fun k => iffMatrixAddMulVec.2 (mulVecLinApplyMulVecMulVecEq h k), fun k => ⟨-_, (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (iffMatrixAddMulVec.1 k))⟩⟩
theorem traceEqQ_2 {T : FlipCondition D.n ℝ} {r : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] FlipCondition m ℝ} (colIdentity : ∀ x y, r (ad D.L ℝ x *ᵥ y) = r x * r y - r y * r x) {E ζ : FlipCondition m ℝ} (l : ℝ)
    (eeImpl : E * E = E) (subalgebraMatrixOfReal : ∀ x, T *ᵥ x = x → Commute (r x) E) (commuteInProof_59 : ∀ x, Commute (r x) ζ) (commuteInProof_58 : Commute E ζ) {𝔭 : Set (MatrixMvPolynomialCondition D.n ℝ)}
    (j : ((l • r y + ζ) * E) ^ 3 = -((l • r y + ζ) * E)) {y'} (m : y' ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) 𝔭 𝔭))
    (f : T *ᵥ y = y) (f' : T *ᵥ y' = y') (h : ∀ v ∈ 𝔭, T *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0) :
    ∃ q : ℚ, l ^ 2 * (r y' * r y * E).trace = q := by
  have k : ∀ X, (∀ v ∈ 𝔭, Commute (r v) X) → Commute (r y') X ∧ (r y' * X).trace = 0 := fun X c => by
    clear f' h
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, p, w, q, rfl⟩ := m
      rw [colIdentity, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, ← (c v p).eq, mul_assoc, sub_self]
      exact ⟨((c v p).mul_left (c w q)).sub_left ((c w q).mul_left (c v p)), rfl⟩
    | zero => simp
    | add x y _ _ u v => rw [map_add, add_mul, trace_add, u.2, v.2]; exact ⟨u.1.add_left v.1, add_zero _⟩
    | smul c x _ u => rw [map_smul, smul_mul_assoc, trace_smul, u.2]; exact ⟨u.1.smul_left c, smul_zero _⟩
  have c1 : ∀ v ∈ 𝔭, Commute (r v) ((l • r (y - y') + ζ) * E) := fun v p => (((show Commute (r v) (r (y - y')) from sub_eq_zero.1 (by
    rw [← colIdentity, (h v p).2, map_zero])).smul_right l).add_right (commuteInProof_59 v)).mul_right (subalgebraMatrixOfReal v (h v p).1)
  have c2 : Commute E ((l • r (y - y') + ζ) * E) :=
    (((subalgebraMatrixOfReal _ (by rw [mulVec_sub, f, f'])).symm.smul_right l).add_right commuteInProof_58).mul_right (.refl E)
  have e1 : (l • r y + ζ) * E - (l • r (y - y') + ζ) * E = l • (r y' * E) := by
    rw [← sub_mul, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_cancel, smul_mul_assoc]
  refine (traceEqQ (eq_add_of_sub_eq e1 ▸ (((k _ c1).1.mul_left c2).smul_left l).add_left (.refl _)) j fun i => by
    rw [e1, smul_mul_assoc, mul_assoc, trace_smul, (k _ fun v p => (subalgebraMatrixOfReal v (h v p).1).mul_right ((c1 v p).pow_right i)).2, smul_zero]).imp
    fun q e => ?_
  rw [← e, e1, smul_mul_assoc, mul_assoc _ E, ← mul_assoc E, (((subalgebraMatrixOfReal y f).symm.smul_right l).add_right commuteInProof_58).eq, mul_assoc _ E, eeImpl, add_mul, mul_add,
    trace_smul, trace_add, (k _ fun v p => (commuteInProof_59 v).mul_right (subalgebraMatrixOfReal v (h v p).1)).2, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_smul, pow_two, mul_assoc (r y'), smul_eq_mul]
variable (p : Pair D m ρ ψ a z t e)
include p
theorem mulIdentity_849 (x y : MatrixMvPolynomialCondition D.n R) : matrixZModEqEval_2 R ρ (ad D.L R x *ᵥ y) = matrixZModEqEval_2 R ρ x * matrixZModEqEval_2 R ρ y - matrixZModEqEval_2 R ρ y * matrixZModEqEval_2 R ρ x := sumIdentity_20 _ (fun i j => by
  simpa only [mvPolynomialEqSubringMonomial, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (subringMonomial R) (p.lie i j).1) x y
omit p in
theorem mvPolynomialIdentity_67 {x : FlipCondition m ℚ} (h : xᵀ * ψ + ψ * x = 0) : (mvPolynomialInProof_5 R x)ᵀ * mvPolynomialInProof_5 R ψ = -(mvPolynomialInProof_5 R ψ * mvPolynomialInProof_5 R x) := eq_neg_of_add_eq_zero_left (by
  have := congrArg (subringMonomial R) h
  rwa [map_add, map_mul, map_mul, map_zero] at this)
theorem mvPolynomialIdentity_292 (x : MatrixMvPolynomialCondition D.n R) : (matrixZModEqEval_2 R ρ x)ᵀ * mvPolynomialInProof_5 R ψ = -(mvPolynomialInProof_5 R ψ * matrixZModEqEval_2 R ρ x) := by
  simp only [mvPolynomialIdentity_143, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg,
    fun k => mvPolynomialIdentity_67 (R := R) (p.lie k k).2.1]
theorem commuteMvPolynomial (x : MatrixMvPolynomialCondition D.n R) : Commute (matrixZModEqEval_2 R ρ x) (mvPolynomialInProof_5 R a) := mvPolynomialIdentity_143 ρ x ▸ Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm (subringMonomial R)) _
theorem hat : ∃ ω ∈ TrdegOverCondition_2 D, (mvPolynomialInProof_5 R ω, mvPolynomialInProof_5 R a * mvPolynomialInProof_5 R a) ∈ mvPowerSeriesDvdDiagonal R ρ ∧ ∀ X ∈ prodGt D.L R, ∃ Y ∈ Algebra.adjoin R {mvPolynomialInProof_5 R a * mvPolynomialInProof_5 R a}, (X, Y) ∈ mvPowerSeriesDvdDiagonal R ρ := by
  obtain ⟨ω, c, h, k⟩ := p.cm.2.2.2.2.2.2
  have : (mvPolynomialInProof_5 R ω, mvPolynomialInProof_5 R a * mvPolynomialInProof_5 R a) ∈ mvPowerSeriesDvdDiagonal R ρ := fun u => by
    rw [sumIdentity_126, mvPolynomialIdentity_143, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, ← mvPolynomialIdentity_15, ← mvPolynomialIdentity_15, ← h, mvPolynomialIdentity_228]; rfl
  refine ⟨ω, c, this, fun X m => ?_⟩
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (xMemW_3 (Algebra.adjoin R {mvPolynomialInProof_5 R ω}).toSubmodule fun φ => mvPolynomialMemAdjoin (k (traceIdentityMulVecNegMem φ m)))
  exact ⟨_, Polynomial.aeval_mem_adjoin_singleton _ _, aevalMemS this P⟩
theorem mvPolynomialIffCommute (i) (u : MatrixMvPolynomialCondition D.n R) : mvPolynomialInProof_5 R (t i) *ᵥ u = u ↔ Commute (matrixZModEqEval_2 R ρ u) (mvPolynomialInProof_5 R (e i)) :=
  have k := (p.inv i).2.2.2.2.2.2
  ⟨fun h => valuationBound_5 (W := LinearMap.eqLocus (LinearMap.mulRight R (mvPolynomialInProof_5 R (e i)) ∘ₗ matrixZModEqEval_2 R ρ) (LinearMap.mulLeft R (mvPolynomialInProof_5 R (e i)) ∘ₗ matrixZModEqEval_2 R ρ)) fun φ =>
    (mvPolynomialIdentity_228 (R := R) ρ (φ ∘ u) ▸ Commute.map ((k (φ ∘ u)).1 (by rw [← mvPolynomialIdentity_274, h])) (subringMonomial R) : Commute (matrixZModEqEval_2 R ρ _) _),
  fun h => valuationBound_5 (W := LinearMap.eqLocus (mvPolynomialInProof_5 R (t i)).mulVecLin .id) fun φ => (mvPolynomialIdentity_22 _ _).trans (congrArg (subIffIdeal R) ((k (φ ∘ u)).2
    (sumIdentity_226 ρ φ u ▸ arithmeticGeneratorsConditionEq φ h)))⟩
theorem aevalIffEqElimCard (hy : y ∈ D.X) (f : ∀ i, aevalIff_2 (t i) y = y) : ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v →
    (elimCard_3 ρ v ^ 2 * matrixInProof_6 (e i)).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := by
  by_cases o : ∀ i, ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v → v = 0
  · exact ⟨1, one_pos, fun i v a b => by simp [o i v a b, elimCard_3]⟩
  push Not at o
  obtain ⟨i, v₀, a0, b0Impl, c0⟩ := o
  obtain ⟨q, q0, h⟩ := p.prop
  suffices ∃ q' : ℚ, q = q' by obtain ⟨q, rfl⟩ := this; exact ⟨q, Rat.cast_pos.1 q0, fun i => h i y hy (f i)⟩
  replace h : ∀ v ∈ D.pp y, matrixInProof_6 (t i) *ᵥ v = v → (matrixZModEqEval_2 ℝ ρ v ^ 2 * matrixInProof_6 (e i)).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := h i y hy (f i)
  let 𝔭 := D.pp y ⊓ LinearMap.eqLocus (matrixInProof_6 (t i)).mulVecLin .id
  have hT : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_6 (t i)) := matrixIdentity_14 (p.inv i).1.2.2
  have hθ := matrixInProof_71 (yMemPts hy).1
  have xEqZero : matrixInProof_6 (t i) *ᵥ y = y := f i
  have s : ∀ c, matrixInProof_21 D.L y *ᵥ c = c → matrixInProof_6 (t i) *ᵥ c = c → ∀ v ∈ 𝔭, ad D.L ℝ v *ᵥ c ∈ 𝔭 := fun c a b v m =>
    ⟨(iffMulVecNegNegEqIffEqNeg hy).2 ((hθ.colIdentity _ _).trans (by rw [a, (iffMulVecNegNegEqIffEqNeg hy).1 m.1, matrixMapNegEq, neg_mulVec])), (hT.colIdentity _ _).trans (by rw [b, show _ *ᵥ v = v from m.2]; rfl)⟩
  have subalgebraMatrixOfReal := fun x => (mvPolynomialIffCommute (R := ℝ) p i x).1
  have k : ∀ x ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭), matrixInProof_21 D.L y *ᵥ x = x ∧ matrixInProof_6 (t i) *ᵥ x = x ∧
      (matrixZModEqEval_2 ℝ ρ x * matrixZModEqEval_2 ℝ ρ y * matrixInProof_6 (e i)).trace = q * (x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ y) := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, a, w, b, rfl⟩ := m
      refine ⟨(hθ.colIdentity _ _).trans (by rw [(iffMulVecNegNegEqIffEqNeg hy).1 a.1, (iffMulVecNegNegEqIffEqNeg hy).1 b.1, matrixMapNegEq, neg_mulVec, mulVec_neg, neg_neg]),
        (hT.colIdentity _ _).trans (by rw [show _ *ᵥ v = v from a.2, show _ *ᵥ w = w from b.2]), ?_⟩
      have c := s y matrixEqY xEqZero v a
      have subIsSymm : ∀ X, (matrixZModEqEval_2 ℝ ρ v * X * matrixInProof_6 (e i)).trace = (X * matrixZModEqEval_2 ℝ ρ v * matrixInProof_6 (e i)).trace := fun X => by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (X * Y).trace) (subalgebraMatrixOfReal v a.2).symm
      have s2 : (matrixZModEqEval_2 ℝ ρ (ad D.L ℝ v *ᵥ y) * matrixZModEqEval_2 ℝ ρ w * matrixInProof_6 (e i)).trace = (matrixZModEqEval_2 ℝ ρ w * matrixZModEqEval_2 ℝ ρ (ad D.L ℝ v *ᵥ y) * matrixInProof_6 (e i)).trace := by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (matrixZModEqEval_2 ℝ ρ w * Y).trace) (subalgebraMatrixOfReal _ c.2).symm
      have h1 := h _ (add_mem b c).1 (add_mem b c).2
      have h2 := h _ b.1 b.2
      have h3 := h _ c.1 c.2
      have h4 := congrArg (fun Y => (matrixZModEqEval_2 ℝ ρ w * Y * matrixInProof_6 (e i)).trace) (mulIdentity_849 p v y)
      have := subIsSymm (matrixZModEqEval_2 ℝ ρ w * matrixZModEqEval_2 ℝ ρ y)
      simp only [map_add, pow_two, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, dotProduct_add, s2, traceIdentityTraceMulCommEq _ w, mul_sub,
        sub_mul, trace_sub, ← mul_assoc] at h1 h2 h3 h4 this
      rw [vecMulTransposeDotProductMulVecEq, mulIdentity_849 p, sub_mul, sub_mul, trace_sub]
      linear_combination this - (h1 - h2 - h3) / 2 + h4
    | zero => simp
    | add x y _ _ u v => simp only [map_add, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, u, v, and_self]
    | smul c x _ u => simp only [map_smul, smul_mul_assoc, trace_smul, mulVec_smul, smul_dotProduct, u, mul_smul_comm, and_self]
  obtain ⟨y', m, o⟩ := proj (TorCondition.posDefInProof hy) (Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭)) y
  replace o : ∀ x ∈ _, (y - y') ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 := fun x m => neg_eq_zero.1 ((k x m).1 ▸ TorCondition.traceIdentity_2 _ x ▸ o x m)
  obtain ⟨k1Impl, k2Impl, k3⟩ := k y' m
  have c : ∀ v ∈ 𝔭, matrixInProof_6 (t i) *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0 := fun v a => ⟨a.2, by_contra fun n => by
    have b := s (y - y') (by rw [mulVec_sub, matrixEqY, k1Impl]) (by rw [mulVec_sub, xEqZero, k2Impl]) v a
    have := (TorCondition.posDefInProof hy).dotProduct_mulVec_pos n
    rw [star_trivial, traceIdentityMulVecNegEq ((iffMulVecNegNegEqIffEqNeg hy).1 b.1), vecMulTransposeDotProductMulVecEq, o _ (Submodule.subset_span ⟨_, a, _, b, rfl⟩), neg_zero] at this
    exact this.false⟩
  have singleIdentity := Commute.map (p.inv i).2.2.2.2.2.1.symm matrixInProof_82
  have eeImpl : matrixInProof_6 (e i) * matrixInProof_6 (e i) = matrixInProof_6 (e i) := (map_mul matrixInProof_82 _ _).symm.trans (congrArg matrixInProof_82 (p.inv i).2.2.2.1)
  obtain ⟨q1Impl, e1⟩ := traceEqQ_2 (mulIdentity_849 p) 2 eeImpl subalgebraMatrixOfReal (fun x => mulIdentity_34 (commuteMvPolynomial p x) p.cm.2.2.2.2.2.1) (mulIdentity_34 singleIdentity p.cm.2.2.2.2.2.1) (by
    have : Commute (Jy ρ z y) (matrixInProof_6 (e i)) := (commuteInProof_7 p singleIdentity (subalgebraMatrixOfReal y xEqZero).symm).symm
    exact (this.mul_pow 3).trans (by
      rw [IsIdempotentElem.pow_succ_eq 2 eeImpl, pow_succ', mul_assoc, show Jy ρ z y ^ 2 * _ = _ from (p.two i y hy (f i)).1, mul_neg]; rfl)) m xEqZero k2Impl c
  obtain ⟨q2Impl, e2⟩ := traceEqQ_2 (r := matrixInProof_14 D.L ℝ) mulIdentity_3 1 (mul_one 1) (fun _ _ => .one_right _) (fun _ => .zero_right _) (.zero_right _)
    (by simpa [← matrixIdentity_13] using (yMemPts hy).1) m xEqZero k2Impl c
  rw [one_pow, one_mul, mul_one, ← matrixIdentity_13, ← matrixIdentity_13, ← traceIdentity] at e2
  refine ⟨q1Impl / 4 / q2Impl, ?_⟩
  push_cast
  rw [← e1, k3, e2, eq_div_iff fun n => c0 ?_]
  · ring
  have : y' = 0 := by_contra fun n' => by
    have := (TorCondition.posDefInProof hy).dotProduct_mulVec_pos n'
    rw [star_trivial, TorCondition.traceIdentity_2, k1Impl, ← sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (o _ m)), traceIdentityTraceMulCommEq, e2, n, neg_zero] at this
    exact this.false
  have b := (c v₀ ⟨a0, b0Impl⟩).2
  rw [this, sub_zero] at b
  exact neg_eq_zero.1 ((mulVecLinApplyMulVecMulVecEq hy a0).symm.trans (by rw [mulVecDotProductEq y v₀, b, neg_zero, mulVec_zero]))
variable (k : ElimInrCondition_2 ρ ψ z y)
include k
theorem existsCharZeroIsAlgClosed (a0 : a ≠ 0) {P : FlipCondition m ℝ} {c : ℝ} (h : matrixInProof_6 a * matrixInProof_6 a * P = c • P) (n : P ≠ 0) : c < 0 := by
  obtain ⟨v, hvImpl⟩ := not_forall.1 (mt ext_iff_mulVec.2 n)
  rw [zero_mulVec] at hvImpl
  have k : (matrixInProof_6 ψ * wyImpl ρ z y).PosDef := k
  have h1 := k.dotProduct_mulVec_pos (x := matrixInProof_6 a *ᵥ P *ᵥ v) fun e => hvImpl (mulVec_injective_of_isUnit
    ((detIdentity_2 p.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) a0).map matrixInProof_82) (e.trans (mulVec_zero _).symm))
  rw [star_trivial, ← vecMul_transpose (matrixInProof_6 a) (P *ᵥ v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ _ᵀ, ← mul_assoc, matrixIdentity_128 p, neg_mul,
    mul_assoc, (commuteInProof_3 p (.refl _) (commuteElimCard p y).symm).eq, neg_mulVec, ← mul_assoc, ← mulVec_mulVec _ _ (matrixInProof_6 a), mulVec_mulVec _ (matrixInProof_6 a),
    mulVec_mulVec v, h, smul_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, neg_pos] at h1
  exact neg_of_mul_neg_left h1 (k.dotProduct_mulVec_pos hvImpl).le
theorem natDegreeEqPolynomial (s : ∀ c : FlipCondition m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}) (y0Impl : D.y₀ ≠ 0) :
    ∃ B : Fin D.n → FlipCondition m ℚ, ∑ k, ρ k * B k = 1 := by
  let Φ : (Fin D.n → MatrixMvPolynomialCondition m ℚ) →ₗ[ℚ] MatrixMvPolynomialCondition m ℚ := ∑ k, (ρ k).mulVecLin ∘ₗ .proj k
  have hΦ : ∀ v, Φ v = ∑ k, ρ k *ᵥ v k := fun v => LinearMap.sum_apply _ _ _
  have h1 : ∀ i v, ρ i *ᵥ v ∈ LinearMap.range Φ := fun i v => ⟨Pi.single i v, by simp [hΦ, Pi.single_apply, apply_ite (mulVec _)]⟩
  rcases wEqBot p k s (LinearMap.range Φ) (by
    rintro _ ⟨v, rfl⟩
    rw [hΦ, mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_mulVec, (p.lie i i).2.2, ← mulVec_mulVec]; exact h1 _ _) fun i v _ => h1 i v with h | h
  · have r : ∀ i, ρ i = 0 := fun i => ext_iff_mulVec.2 fun v => (h.le (h1 i v)).trans (zero_mulVec _).symm
    have f : ∀ u, aevalIff_2 (t 0) u = u := fun u => (mvPolynomialIffCommute p 0 u).2 (by simp [mvPolynomialIdentity_143, r, mvPolynomialEqZero_4])
    obtain ⟨q, q0, h⟩ := p.prop
    refine (y0Impl (xEqZero_2 D.mem (ext_iff_mulVec.2 fun w => (zero_mulVec w).symm ▸ by_contra fun n => ?_))).elim
    have := h 0 _ GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.memConnectedComponentInMemMem (f _) _ ⟨w, rfl⟩ (f _)
    exact (mul_pos q0 ((TorCondition.posDefInProof GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.memConnectedComponentInMemMem).dotProduct_mulVec_pos n)).ne' ((congrArg _ (traceIdentityMulVecNegEq (mulVecMulVecNegMulVec D.mem w) _)).trans
      (this.symm.trans (by simp [r, matrixInProof_6])))
  choose v hvImpl using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨fun k => of fun i j => v j k i, Matrix.ext fun i j => by
    simpa [hΦ, Matrix.sum_apply, one_apply, Pi.single_apply, mul_apply, mulVec, dotProduct] using congrFun (hvImpl j) i⟩

end PureShimura.FixedLocusForms.sourceInProof
