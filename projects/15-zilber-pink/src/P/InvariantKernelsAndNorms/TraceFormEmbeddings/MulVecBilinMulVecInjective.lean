import P.InvariantKernelsAndNorms.TraceFormEmbeddings.StarMulCommute
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SinCommute
import P.InvariantKernelsAndNorms.WeightFiltrations.ReprMulVecInjective
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.RangeIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulLeftRightNsmulMemTheory
open Matrix Finset NormedSpace PureShimura.L
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition MatrixRankEvalDistinctSpanData matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition submonoidInProof_5)
open InvariantKernel.A FixedLocusForms FixedLocusForms.Bc
open FixedLocusForms.TraceFormEmbeddings hiding M
variable {D H H' H₁ : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a f : FlipCondition m ℚ} {z G : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c : MatrixMvPolynomialCondition D.n ℝ} {c' : MatrixMvPolynomialCondition H.n ℝ} {l : FlipCondition D.n ℚ}
theorem valuationStrictBound {R : Type} [CommRing R] {i j k k' : ℕ} {A : Matrix (Fin i) (Fin k) R} {B : Matrix (Fin k) (Fin j) R}
    {A' : Matrix (Fin i) (Fin k') R} {B' : Matrix (Fin k') (Fin j) R} (h : A * B = A' * B') (v : MatrixMvPolynomialCondition j R) :
    A *ᵥ B *ᵥ v = A' *ᵥ B' *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem vMemW_5 {n : ℕ} {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} (h : ∀ x, isAdicCompleteIdeal x ∈ W) (v : MatrixMvPolynomialCondition n ℝ) : v ∈ W := submoduleIff.2 (fun x _ => h x) yMemSubmodule
theorem vEqZero_49 {n : ℕ} {v : MatrixMvPolynomialCondition n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = 0) : v = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => congrFun (h f) i
variable (ρ) in
def powIdentity_18 : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] FlipCondition m ℚ := Fintype.linearCombination ℚ ρ
theorem mvPolynomialInProof_176 (x : MatrixMvPolynomialCondition D.n ℚ) : up ℝ (powIdentity_18 ρ x) = continuousLinearMapProj_2 ρ (isAdicCompleteIdeal x) := matrixEqElimCard x
theorem algebraMapEqMul_3 (f : ℝ →ₗ[ℚ] ℚ) (v : MatrixMvPolynomialCondition D.n ℝ) : (continuousLinearMapProj_2 ρ v).map f = powIdentity_18 ρ (f ∘ v) := Matrix.ext fun i j => by
  simp [continuousLinearMapProj_2, powIdentity_18, Fintype.linearCombination_apply, Matrix.sum_apply, matrixInProof_6, mul_comm (v _), ← Rat.smul_def, mul_comm (ρ _ _ _)]
variable (ρ a φ) in
def subgroupInProof_8 : Set (FlipCondition m ℚ) := insert a (Set.range fun i => powIdentity_18 ρ (φ *ᵥ Pi.single i 1))
theorem algebraMapEqSingle {Z : Type} [CommRing Z] [Algebra ℚ Z] (x : MatrixMvPolynomialCondition H.n Z) :
    ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) = ∑ i, x i • up Z (powIdentity_18 ρ (φ *ᵥ Pi.single i 1)) := by
  simp only [powIdentity_18, Fintype.linearCombination_apply, mulVec_single_one, map_sum, map_smul, smul_sum, mulVec, dotProduct, sum_smul,
    mul_comm _ (x _), mul_smul, map_apply, algebraMap_smul]
  exact sum_comm
theorem algebraMapMemW {Z : Type} [CommRing Z] [Algebra ℚ Z] {W : Submodule Z (FlipCondition m Z)} (h : ∀ x, up Z (powIdentity_18 ρ (φ *ᵥ Pi.single x 1)) ∈ W)
    (x : MatrixMvPolynomialCondition H.n Z) : ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) ∈ W := algebraMapEqSingle x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
structure MatrixMulApplyCondition (H D : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : MatrixMvPolynomialCondition D.n ℝ) : Prop where
  s : IsStarProjectionCondition H
  inj : Function.Injective (matrixInProof_4 φ).mulVec
  hom : ∀ x v, ad D.L ℝ (matrixInProof_4 φ *ᵥ x) *ᵥ matrixInProof_4 φ *ᵥ v = matrixInProof_4 φ *ᵥ ad H.L ℝ x *ᵥ v
  zeroLocusGt : ∀ v, ad D.L ℝ c *ᵥ matrixInProof_4 φ *ᵥ v = 0
  cenImpl : (∀ ω ∈ TrdegOverCondition_2 D, ∃ ω' ∈ TrdegOverCondition_2 H, ω * φ = φ * ω') ∧ ∀ ω' ∈ TrdegOverCondition_2 H, ∃ ω ∈ TrdegOverCondition_2 D, ω * φ = φ * ω'
theorem evalIdentity (s : MatrixRankEvalDistinctSpanData D l H φ c) : MatrixMulApplyCondition H D φ c := ⟨s.hom.1, (injective_iff_map_eq_zero (matrixInProof_4 φ).mulVecLin).2 fun v k => vEqZero_49 fun f =>
    (LinearMap.ker_eq_bot'.1 (show LinearMap.ker φ.mulVecLin = ⊥ from Submodule.finrank_eq_zero.1 (by
      have := φ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = H.n from s.hom.2.1] at this
      omega))) _ ((matrixIdentity_24 f φ v).symm.trans ((congrArg (f ∘ ·) k).trans (funext fun _ => map_zero f))),
  fun x v => vMemW_5 (W := LinearMap.eqLocus ((mulVecBilin ℝ ℝ).flip (matrixInProof_4 φ *ᵥ v) ∘ₗ matrixInProof_14 D.L ℝ ∘ₗ (matrixInProof_4 φ).mulVecLin)
    ((matrixInProof_4 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v ∘ₗ matrixInProof_14 H.L ℝ)) (fun x => valuationStrictBound (show ad D.L ℝ (matrixInProof_4 φ *ᵥ isAdicCompleteIdeal x) * matrixInProof_4 φ = matrixInProof_4 φ * ad H.L ℝ (isAdicCompleteIdeal x) by
      rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← (s.hom.2.2 x).1, mulIdentity_4]) v) x,
  vMemW_5 (W := LinearMap.ker ((ad D.L ℝ c).mulVecLin ∘ₗ (matrixInProof_4 φ).mulVecLin)) fun x => (congrArg _ (matrixIdentity_8 φ x)).trans (s.hom.2.2 x).2, s.cenImpl⟩
theorem matrixInj (s : IsStarProjectionCondition D) : MatrixMulApplyCondition D D 1 0 := ⟨s, fun _ _ => by simp [matrixEqOne], by simp [matrixEqOne], by simp [valueEqZero],
  fun ω k => ⟨ω, k, by simp⟩, fun ω k => ⟨ω, k, by simp⟩⟩
theorem MatrixMulApplyCondition.comp (u : MatrixMulApplyCondition H D φ c) (v : MatrixMulApplyCondition H' H φ' c') : MatrixMulApplyCondition H' D (φ * φ') (matrixInProof_4 φ *ᵥ c' + c) :=
  ⟨v.s, fun _ _ k => v.inj (u.inj (by simpa only [mulIdentity_4, mulVec_mulVec] using k)),
    fun _ _ => by simp only [mulIdentity_4, ← mulVec_mulVec, u.hom, v.hom],
    fun _ => by simp only [mulIdentity_4, ← mulVec_mulVec, addIdentity_2, add_mulVec, u.hom, u.zeroLocusGt, v.zeroLocusGt, mulVec_zero, add_zero],
    fun ω k => (u.cenImpl.1 ω k).elim fun ω' k => (v.cenImpl.1 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, k.2, Matrix.mul_assoc, r.2, Matrix.mul_assoc]⟩,
    fun ω k => (v.cenImpl.2 ω k).elim fun ω' k => (u.cenImpl.2 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, r.2, Matrix.mul_assoc, k.2, Matrix.mul_assoc]⟩⟩
open scoped Matrix.Norms.Operator in
theorem MatrixMulApplyCondition.exp (u : MatrixMulApplyCondition H D φ c) (x : MatrixMvPolynomialCondition H.n ℝ) : exp (ad D.L ℝ (matrixInProof_4 φ *ᵥ x)) * matrixInProof_4 φ = matrixInProof_4 φ * exp (ad H.L ℝ x) := by
  have k : ∀ i, ad D.L ℝ (matrixInProof_4 φ *ᵥ x) ^ i * matrixInProof_4 φ = matrixInProof_4 φ * ad H.L ℝ x ^ i := fun i => mulVec_injective (funext fun v => by
    induction i with
    | zero => simp
    | succ i k => simp only [pow_succ', ← mulVec_mulVec] at k ⊢; rw [k, u.hom])
  refine mulVec_injective (funext fun v => ?_)
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad D.L ℝ (matrixInProof_4 φ *ᵥ x))).mapL (LinearMap.toContinuousLinearMap ((mulVecBilin ℝ ℝ).flip (matrixInProof_4 φ *ᵥ v)))
  have s' := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad H.L ℝ x)).mapL (LinearMap.toContinuousLinearMap ((matrixInProof_4 φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v))
  simp only [map_smul] at s s'
  simpa only [← mulVec_mulVec] using! s.unique (s'.congr_fun fun i => congrArg _ (valuationStrictBound (k i) v))
theorem valueEqZero_1157 (s : IsStarProjectionCondition H) {W : Set (MatrixMvPolynomialCondition H.n ℝ)} (i : ∀ x, ∀ v ∈ W, ad H.L ℝ x *ᵥ v ∈ W) {N : Type} [AddCommGroup N] [Module ℚ N]
    (δ : MatrixMvPolynomialCondition H.n ℚ →ₗ[ℚ] N) (h : ∀ v ∈ W, ∀ f : ℝ →ₗ[ℚ] ℚ, δ (f ∘ v) = 0) : (∀ v ∈ W, v = 0) ∨ ∀ x, δ x = 0 := by
  refine (s.2 (Submodule.span ℚ {x | ∃ v ∈ W, ∃ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = x}) fun x y r => Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
    (ad H.L ℚ x).mulVecLin _)).2 ?_ r)).imp (fun k v p => vEqZero_49 fun f => k.le (Submodule.subset_span ⟨v, p, f, rfl⟩))
    fun k x => (Submodule.span_le (p := LinearMap.ker δ)).2 ?_ (k.ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨v, p, f, rfl⟩
    exact Submodule.subset_span ⟨_, i (isAdicCompleteIdeal x) v p, f, by rw [matrixIdentity_12, matrixIdentity_24]; rfl⟩
  rintro _ ⟨v, p, f, rfl⟩
  exact h v p f
theorem mulIdentity_467 (s : MatrixRankEvalDistinctSpanData D l H φ c) : l * φ = φ := by
  have k : ∀ x, ∀ v ∈ GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIdentity_8 H, matrixInProof_4 (l * φ - φ) *ᵥ ad H.L ℝ x *ᵥ v = 0 := fun x => (Submodule.span_le (p := LinearMap.ker
    ((matrixInProof_4 (l * φ - φ)).mulVecLin ∘ₗ (ad H.L ℝ x).mulVecLin))).2 fun y p => (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.derivationRatFunc_2 _ y (matrixInProof_4 (l * φ - φ)).mulVecLin).unique
      ((hasDerivAt_const _ (c - matrixInProof_4 l *ᵥ c)).congr_of_eventuallyEq (.of_forall fun r => by
        have : matrixInProof_4 l *ᵥ (matrixInProof_4 φ *ᵥ _ + c) = matrixInProof_4 φ *ᵥ _ + c := (s.evalDistinct.subset ⟨_, (connectedComponentInSubsetIsClosed (expMemSubgroup (r • x))).2 y p, rfl⟩).2
        rw [matrixMapSmulEq, mulVec_add] at this
        simp only [mulVecLin_apply, show matrixInProof_4 (l * φ - φ) = matrixInProof_4 l * matrixInProof_4 φ - matrixInProof_4 φ from mulIdentity_4 l φ ▸ Matrix.ext fun _ _ => Rat.cast_sub _ _,
          sub_mulVec, ← mulVec_mulVec]
        linear_combination this))
  refine (valueEqZero_1157 s.hom.1 (W := {v ∈ GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIdentity_8 H | matrixInProof_4 (l * φ - φ) *ᵥ v = 0}) (fun x v p => ⟨GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.idealIdentity_3 x p.1, k x v p.1⟩)
    (l * φ - φ).mulVecLin fun v p f => (matrixIdentity_24 f _ v).symm.trans ((congrArg (f ∘ ·) p.2).trans (funext fun _ => map_zero f))).elim
    (fun h => (s.hom.1.1 (xEqZero_2 H.mem (mulVec_injective (funext fun x => ?_)))).elim) fun h =>
      sub_eq_zero.1 (mulVec_injective (funext fun x => (h x).trans (zero_mulVec x).symm))
  have := Submodule.subset_span (R := ℝ) (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.memConnectedComponentInMemMem (D := H))
  rw [mulVecDotProductEq, h _ ⟨GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.idealIdentity_3 x this, k x _ this⟩, neg_zero, zero_mulVec]
theorem vMemW_3 {v : MatrixMvPolynomialCondition D.n ℝ} {S : Set (FlipCondition m ℚ)} (h : ∀ s ∈ S, Commute (up ℝ s) (continuousLinearMapProj_2 ρ v)) {W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)}
    (k : ∀ x, (∀ s ∈ S, Commute s (powIdentity_18 ρ x)) → isAdicCompleteIdeal x ∈ W) : v ∈ W :=
  (submoduleIff (U := (Subalgebra.centralizer ℚ S).toSubmodule.comap (powIdentity_18 ρ))).2 k (toRMemSubmodule.2 fun f s p => algebraMapEqMul_3 f v ▸
    (matrixIdentity_203 f s _).1.symm.trans ((congrArg (Matrix.map · f) (h s p)).trans (matrixIdentity_203 f s _).2))

variable (p : Pair D m ρ ψ a z t e)
include p
theorem atTopMemSubMembership : adjoinFiniteDimensional ψ := ⟨p.cm.1, p.cm.2.1⟩
theorem iffEqNegOfAddEqZeroLeftEq : ringHomEqSupport ψ a = -a := (atTopMemSubMembership p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.1).trans (mul_neg _ _).symm)
theorem iffMulNegEq (v : MatrixMvPolynomialCondition D.n ℝ) : ringHomEqSupport ψ (continuousLinearMapProj_2 ρ v) = -continuousLinearMapProj_2 ρ v := (atTopMemSubMembership p).iff.2 ((diagonalEqZero_2 p v).trans (mul_neg _ _).symm)
theorem powIdentityIdentity_3 (v : MatrixMvPolynomialCondition D.n ℚ) : ringHomEqSupport ψ (powIdentity_18 ρ v) = -powIdentity_18 ρ v := injectiveInProof_40 (K := ℝ) (by rw [← algebraMapDetEq, map_neg, mvPolynomialInProof_176, iffMulNegEq p])
theorem colIdentity (x y : MatrixMvPolynomialCondition D.n ℝ) : continuousLinearMapProj_2 ρ (ad D.L ℝ x *ᵥ y) = continuousLinearMapProj_2 ρ x * continuousLinearMapProj_2 ρ y - continuousLinearMapProj_2 ρ y * continuousLinearMapProj_2 ρ x := elimCardIdentity p x y
theorem psImpl {y : MatrixMvPolynomialCondition D.n ℝ} (k : ElimInrCondition_2 ρ ψ z y) : matrixInProof_9 ψ (Jy ρ z y) := fun x u => xIdentity_24 k (by
  have : ringHomEqSupport ψ (Jy ρ z y) = -Jy ρ z y := by
    rw [Jy, map_add, map_smul, castInProof_3, iffMulNegEq p, (atTopMemSubMembership p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.2.2.1).trans (mul_neg _ _).symm),
      neg_add, smul_neg]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((atTopMemSubMembership p).iff.1 rfl)).trans ((mul_assoc _ _ _).trans ((congrArg _
    (((atTopMemSubMembership p).mvPolynomialNeAeval this u).smul_left (Real.pi / 2)).exp_left.symm).trans (mul_assoc _ _ _).symm))))
theorem arrIdentity : ∃ ω ∈ TrdegOverCondition_2 D, (∀ v, continuousLinearMapProj_2 ρ (matrixInProof_4 ω *ᵥ v) = up ℝ a * up ℝ a * continuousLinearMapProj_2 ρ v) ∧ TrdegOverCondition_2 D ⊆ Algebra.adjoin ℚ {ω} :=
  p.cm.2.2.2.2.2.2.imp fun ω k => ⟨k.1, LinearMap.congr_fun (f := continuousLinearMapProj_2 ρ ∘ₗ (matrixInProof_4 ω).mulVecLin) (g := LinearMap.mulLeft ℝ _ ∘ₗ continuousLinearMapProj_2 ρ)
    ((Pi.basisFun ℝ _).ext fun i => by
      have := (matrixEqElimCard fun j => ω j i).symm.trans (congrArg matrixInProof_6 (k.2.1 i))
      simp only [matrixIdentity_81, map_mul] at this
      simpa [← castInProof_3, elimCardEqMatrix, ← mul_assoc] using! this), k.2.2⟩
variable (u : MatrixMulApplyCondition H D φ c)
include u
theorem matrixMemW {ι : Matrix (Fin H.n) (Fin H₁.n) ℚ} {N X : ℕ} (b : PrimeMatrixCondition H₁ H ι N X) {W : Submodule ℝ (FlipCondition m ℝ)}
    (k : ∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) (h : ∀ x, continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ matrixInProof_4 ι *ᵥ isAdicCompleteIdeal x) ∈ W) (v : MatrixMvPolynomialCondition H.n ℝ) : continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ v) ∈ W := by
  obtain ⟨ω₁, -, oneMemPow, powBoundInProof⟩ := arrIdentity p
  have s : ∀ ω ∈ Algebra.adjoin ℚ {ω₁}, ∀ v, continuousLinearMapProj_2 ρ v ∈ W → continuousLinearMapProj_2 ρ (up ℝ ω *ᵥ v) ∈ W := fun ω r => by
    induction r using Algebra.adjoin_induction with
    | mem _ r => exact fun v w => r ▸ (oneMemPow v).symm ▸ k _ w
    | algebraMap r =>
      intro v w
      simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec, Rat.cast_smul_eq_qsmul] using W.smul_mem (r : ℝ) w
    | add _ _ _ _ r s => exact fun v w => by simpa only [map_add, add_mulVec] using add_mem (r v w) (s v w)
    | mul _ _ _ _ r s => exact fun v w => by simpa only [map_mul, mulVec_mulVec] using r _ (s v w)
  refine vMemW_5 (W := W.comap (continuousLinearMapProj_2 ρ ∘ₗ (matrixInProof_4 φ).mulVecLin)) (fun x => show continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ isAdicCompleteIdeal x) ∈ W from matrixIdentity_8 φ x ▸ mvPolynomialInProof_176 (ρ := ρ) _ ▸
    gen b (P := (W.restrictScalars ℚ).comap ((up ℝ).toLinearMap ∘ₗ powIdentity_18 ρ ∘ₗ φ.mulVecLin)) (fun ω r y => ?_) x) v
  obtain ⟨ω', r', w⟩ := u.cenImpl.2 ω r
  show up ℝ (powIdentity_18 ρ (φ *ᵥ _)) ∈ W
  rw [← valuationStrictBound w, mvPolynomialInProof_176, ← matrixIdentity_8, ← matrixIdentity_8, ← matrixIdentity_8]
  exact s _ (powBoundInProof r') _ (h y)
theorem mulMemLinearMap : ∀ y ∈ LinearMap.range (continuousLinearMapProj_2 ρ ∘ₗ (matrixInProof_4 φ).mulVecLin), up ℝ a * up ℝ a * y ∈ LinearMap.range (continuousLinearMapProj_2 ρ ∘ₗ (matrixInProof_4 φ).mulVecLin) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨ω, o, oneMemPow, -⟩ := arrIdentity p
  obtain ⟨ω', -, w⟩ := u.cenImpl.1 ω o
  exact ⟨matrixInProof_4 ω' *ᵥ v, (congrArg _ (valuationStrictBound (by rw [← mulIdentity_4, ← w, mulIdentity_4]) v)).trans (oneMemPow _)⟩
theorem commuteMatrix_5 (v : MatrixMvPolynomialCondition H.n ℝ) : Commute (continuousLinearMapProj_2 ρ c) (continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ v)) := sub_eq_zero.1 ((colIdentity p _ _).symm.trans (by rw [u.zeroLocusGt, map_zero]))
theorem gMemA (k : ∀ v, Commute (up ℝ f) (continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ v))) {x : MatrixMvPolynomialCondition H.n ℚ} (h : continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ isAdicCompleteIdeal x) * up ℝ f ≠ 0) :
    ∀ v, continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ v) * up ℝ f = 0 → v = 0 :=
  (valueEqZero_1157 u.s (W := {v | continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ v) * up ℝ f = 0}) (fun x v (r : _ = _) => show _ = _ by
    rw [← u.hom, colIdentity p, sub_mul, mul_assoc, r, mul_assoc, ← (k x).eq, ← mul_assoc _ (up ℝ f), r, mul_zero, zero_mul, sub_zero])
    (LinearMap.mulRight ℚ f ∘ₗ powIdentity_18 ρ ∘ₗ φ.mulVecLin) fun v (r : _ = _) g => show powIdentity_18 ρ (φ *ᵥ _) * f = 0 by
      rw [← matrixIdentity_24, ← algebraMapEqMul_3, ← (matrixIdentity_203 g f _).2, r, Matrix.map_zero _ (map_zero g)]).resolve_right fun r => h (by
    rw [matrixIdentity_8, ← mvPolynomialInProof_176, ← map_mul]; exact (congrArg _ (r x)).trans (map_zero _))
theorem finrankEqGenus : ∀ β ∈ subgroupInProof_4 H, ∃ h ∈ subgroupInProof_4 D, ∃ A, Lift ρ ψ a h A ∧ h * matrixInProof_4 φ = matrixInProof_4 φ * β ∧
    ∀ y, (∀ v, Commute y (continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ v))) → Commute y A := by
  suffices k : ∀ P : FlipCondition H.n ℝ → Prop, P 1 → (∀ g x, P g → P (exp (ad H.L ℝ x) * g)) → ∀ β ∈ subgroupInProof_4 H, P β from
    k _ ⟨1, oneMemSubgroup, 1, liftEqOne, by simp, fun _ _ => .one_right _⟩ fun g x ⟨h, r, A, r1, r2, addBound⟩ => ⟨_, mulMemSubgroup (expMemSubgroup _) r, _, liftIdentity_2 (liftExp p (matrixInProof_4 φ *ᵥ x)) r1, by
    rw [Matrix.mul_assoc, r2, ← Matrix.mul_assoc, u.exp, Matrix.mul_assoc], fun y s => (s x).exp_right.mul_right (addBound y s)⟩
  exact fun P o k => vMemW isPreconnected_connectedComponentIn subset_rfl oneMemSubgroup Filter.univ_mem (fun g _ x _ _ => ⟨k g x, fun r => by
    simpa only [← mul_assoc, matrixMapNegEq, mul_eq_one_comm.1 (L.expEqOne_2 (ad H.L ℝ x)), one_mul] using k _ (-x) r⟩) o
theorem adjoinSubgroup {y : MatrixMvPolynomialCondition H.n ℝ} (hy : matrixInProof_4 φ *ᵥ y + c ∈ D.X) (k : ElimInrCondition_2 ρ ψ z (matrixInProof_4 φ *ᵥ y + c)) :
    argInProof_2 (Algebra.adjoin ℚ (subgroupInProof_8 ρ a φ)).toSubmodule := adjoinToSubmodule k (by
  rintro _ (rfl | ⟨i, rfl⟩)
  · refine ⟨_, neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩), (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (matrixIdentity_128 p)).trans ?_)⟩
    simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(matrixInProof_6 ψ * w)) (commuteInProof_3 p (Commute.refl _) (commuteElimCard p _).symm).eq
  refine ⟨-continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ matrixInProof_21 H.L y *ᵥ isAdicCompleteIdeal (Pi.single i 1)), neg_mem (algebraMapMemW (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℝ (up ℝ '' subgroupInProof_8 ρ a φ)).toSubmodule)
    (fun j => Algebra.subset_adjoin ⟨_, .inr ⟨j, rfl⟩, rfl⟩) _), ?_⟩
  have := elimCardIdentity_2 p hy (matrixInProof_4 φ *ᵥ isAdicCompleteIdeal (Pi.single i 1))
  simp only [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, addIdentity_2, u.hom, u.zeroLocusGt, add_zero] at this
  simp only [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, mvPolynomialInProof_176, ← matrixIdentity_8]
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (diagonalEqZero_2 p _)).trans ?_)
  simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(matrixInProof_6 ψ * w)) this)
omit u
variable (inj : Function.Injective (continuousLinearMapProj_2 ρ)) {q : ℕ} (q0 : 0 < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (derivationMvPolynomial : (isKillingDistinct D.L ℤ).det ∣ q)
include inj q0 dq derivationMvPolynomial
theorem powIdentity_103 {x : MatrixMvPolynomialCondition D.n ℝ} (h : continuousLinearMapProj_2 ρ x ∈ Λ m) : ∃ y : MatrixMvPolynomialCondition D.n ℤ, ∀ i, (y i : ℝ) = q ^ 2 * x i := by
  obtain ⟨x, rfl⟩ : ∃ y, isAdicCompleteIdeal y = x := by
    obtain ⟨g, k⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨y, r⟩ := (lam h).2.2.2
    exact ⟨g ∘ x, inj (by rw [← mvPolynomialInProof_176, ← algebraMapEqMul_3, ← r]; exact congrArg _ (Matrix.ext fun _ _ => LinearMap.congr_fun k _))⟩
  let O : Subring (FlipCondition D.n ℝ) := {
    carrier := {T | ∀ v, continuousLinearMapProj_2 ρ v ∈ Λ m → continuousLinearMapProj_2 ρ (T *ᵥ v) ∈ Λ m}
    mul_mem' := fun r s v w => by simpa only [mulVec_mulVec] using r _ (s v w)
    one_mem' := fun v w => (one_mulVec v).symm ▸ w
    add_mem' := fun r s v w => by simpa only [add_mulVec, map_add] using add_mem (r v w) (s v w)
    zero_mem' := fun v w => by simpa only [zero_mulVec, map_zero] using zero_mem _
    neg_mem' := fun r v w => by simpa only [neg_mulVec, map_neg] using neg_mem (r v w) }
  have b : ∀ k, continuousLinearMapProj_2 ρ (q • Pi.single k 1) ∈ Λ m := fun k => by rw [map_nsmul, ← castInProof_3, elimCardEqMatrix]; exact dq k
  have hColIdentityIdentity : ∀ v, continuousLinearMapProj_2 ρ v ∈ Λ m → ad D.L ℝ v ∈ O := fun v w y r => colIdentity p v y ▸ sub_mem (mul_mem w r) (mul_mem r w)
  have fg : (subalgebraOfSubring O).toSubmodule.FG := Submodule.fg_of_fg_map_injective (LinearMap.pi fun k =>
    (continuousLinearMapProj_2 ρ ∘ₗ (mulVecBilin ℝ ℝ).flip (q • Pi.single k 1)).restrictScalars ℤ) (fun T T' r => Matrix.ext fun i k => by
      simpa using congrFun (xEqY_4 q0 ((mulVec_smul T q _).symm.trans ((inj (congrFun r k)).trans (mulVec_smul T' q (Pi.single k 1))))) i) ((Submodule.fg_pi fun _ => Submodule.fg_range
        (Algebra.ofId ℤ ℝ).mapMatrix.toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun T r k _ => r _ (b k)))
  choose w hw using fun k => AdicIndexBounds.NormNatCastEqOneIffPadicTheory.traceIdentity_4 (A := ad D.L ℚ (q • Pi.single k 1) * ad D.L ℚ x) ((isIntegral_algHom_iff
    ((up ℝ).restrictScalars ℤ) injectiveInProof_40).1 (IsIntegral.of_mem_of_fg _ fg _ (by
      have := mul_mem (hColIdentityIdentity _ (b k)) (hColIdentityIdentity _ h)
      rwa [show q • Pi.single k 1 = isAdicCompleteIdeal (q • Pi.single k 1) from funext fun l => by by_cases r : l = k <;> simp [isAdicCompleteIdeal, r], matrixIdentity_12, matrixIdentity_12,
        ← mulIdentity_4] at this)))
  obtain ⟨s, hs⟩ := derivationMvPolynomial
  refine ⟨s • (isKillingDistinct D.L ℤ).adjugate *ᵥ w, fun i => ?_⟩
  have e1 : (Int.castRingHom ℚ) ∘ w = isKillingDistinct D.L ℚ *ᵥ (q • x) := funext fun k => (hw k).trans (by
    rw [← traceIdentity, smul_dotProduct, single_one_dotProduct, mulVec_smul]; rfl)
  have e2 := (Int.castRingHom ℚ).map_mulVec (isKillingDistinct D.L ℤ).adjugate w i
  rw [e1, mulVec_mulVec, show isKillingDistinct D.L ℚ = (isKillingDistinct D.L ℤ).map (Int.castRingHom ℚ) from rfl, ← Matrix.map_mul, adjugate_mul] at e2
  have e3Impl : (((isKillingDistinct D.L ℤ).adjugate *ᵥ w) i : ℚ) = (isKillingDistinct D.L ℤ).det * (q * x i) := e2.trans (by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), mulVec_diagonal]; simp)
  have e4 : (q : ℚ) = (isKillingDistinct D.L ℤ).det * s := by exact_mod_cast hs
  exact_mod_cast (show ((s * ((isKillingDistinct D.L ℤ).adjugate *ᵥ w) i : ℤ) : ℝ) = ((q ^ 2 * x i : ℚ) : ℝ) by
    rw [← Rat.cast_intCast]; congr 1; push_cast; rw [e3Impl, sq]; linear_combination -(q * x i) * e4).trans (by simp [isAdicCompleteIdeal])
theorem expSymEqIdealIdentity (morSubalgebraEndGt : ∀ x ∈ Λ m, q • ringHomEqSupport ψ x ∈ Λ m) {N : ℕ} (inlInr_2 : 0 < N) {v : FlipCondition m ℝ} (hvImpl : v ∈ Λ m) (hDLeG : G = 1 + (q ^ 4 * N) • v)
    (g1 : ringHomEqSupport ψ G * G = 1) (h : ∀ x, G * continuousLinearMapProj_2 ρ x * ringHomEqSupport ψ G ∈ LinearMap.range (continuousLinearMapProj_2 ρ)) :
    ∃ γ : memPts D.n, expSym N γ.1 1 ∧ MvPolynomialIsHomogeneousCondition D.L (idealIdentity ℝ γ) ∧ ∀ x, G * continuousLinearMapProj_2 ρ x * ringHomEqSupport ψ G = continuousLinearMapProj_2 ρ (idealIdentity ℝ γ *ᵥ x) := by
  choose x hx using fun k => h (Pi.single k 1)
  have e1 : ringHomEqSupport ψ G = 1 + (q ^ 3 * N) • q • ringHomEqSupport ψ v := by rw [hDLeG, map_add, (atTopMemSubMembership p).ackMembership, map_nsmul]; module
  have n0 : (q ^ 2 * N : ℝ) ≠ 0 := by positivity
  choose y hy using fun k => powIdentity_103 p inj q0 dq derivationMvPolynomial (x := (q ^ 2 * N : ℝ)⁻¹ • (x k - Pi.single k 1)) (by
    convert add_mem (nsmul_mem (mul_mem (mul_mem hvImpl (dq k)) (e1 ▸ add_mem (one_mem _) (nsmul_mem (morSubalgebraEndGt v hvImpl) _) : ringHomEqSupport ψ G ∈ Λ m)) q)
      (mul_mem (dq k) (morSubalgebraEndGt v hvImpl)) using 1
    rw [map_smul, inv_smul_eq_iff₀ n0, map_sub, hx, ← castInProof_3, elimCardEqMatrix, congrArg (· * matrixInProof_6 (ρ k) * ringHomEqSupport ψ G) hDLeG, add_mul, add_mul, one_mul,
      congrArg (matrixInProof_6 (ρ k) * ·) e1]
    simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, show matrixInProof_6 (ρ k) = up ℝ (ρ k) from rfl]
    module)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : FlipCondition D.n ℤ, Γ = 1 + of fun i k => N * y k i := ⟨_, rfl⟩
  have e2 : ∀ x, G * continuousLinearMapProj_2 ρ x * ringHomEqSupport ψ G = continuousLinearMapProj_2 ρ (Γ.map Int.cast *ᵥ x) := LinearMap.congr_fun
    (f := LinearMap.mulLeftRight ℝ (G, ringHomEqSupport ψ G) ∘ₗ continuousLinearMapProj_2 ρ) (g := continuousLinearMapProj_2 ρ ∘ₗ mulVecLin _) ((Pi.basisFun ℝ _).ext fun k => by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, ← hx, mulVecLin_apply, mulVec_single_one]
      refine congrArg _ (funext fun i => ?_)
      simp [hΓ, hy, one_apply, Pi.single_apply]
      field_simp
      ring)
  have hm : MvPolynomialIsHomogeneousCondition D.L (Γ.map (Int.cast : ℤ → ℝ)) := fun x => mulVec_injective (funext fun y => inj (by
    simp only [← mulVec_mulVec, colIdentity p, ← e2, mul_sub, sub_mul, mul_assoc, ← mul_assoc _ G, g1, one_mul]))
  obtain ⟨w, hw⟩ := (mulVec_injective_iff_isUnit.1 fun x y r => inj (by
    simpa only [mul_assoc, ← mul_assoc _ G, g1, one_mul, mul_one] using
      congrArg (ringHomEqSupport ψ G * · * G) ((e2 x).trans ((congrArg _ r).trans (e2 y).symm)))).exists_right_inv
  have d := congrArg det (hm.isKillingDistinct hw)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (detNeZero D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det Γ).2 (.of_mul_eq_one Γ.det (by exact_mod_cast d))
  exact ⟨γ, fun i j => ⟨y j i, by rw [hΓ, add_sub_cancel_left]; rfl⟩, hm, e2⟩

end PureShimura.MulLeftRightNsmulMemTheory
