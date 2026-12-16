import P.PureShimuraVarieties.RootsAndWeights.StarLie
import P.PureShimuraVarieties.RootsAndWeights.ElimRep
import P.PureShimuraVarieties.RootsAndWeights.SpectrumHasDerivAtExpSmulConst

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MinusculeWeights.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 subgroupInProof_4)
open InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition)
open LT.A (valuationSubringArithmeticAction valuationSubringInProof)
open Top.U (subIffIdeal mvPolynomialInProof_5)
variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : dualNumber} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ}
  {z : FlipCondition m ℝ} {n : valuationSubringArithmeticAction → ℤ} {K : SchemeBranchSmoothCurveIntegralData E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : valuationSubringArithmeticAction → PrimrecConstCondition ι} {c : FlipCondition m ℂ}

section
variable (u v : FlipCondition m ℚ) (u' v' : FlipCondition m ℝ)
theorem ofRealIdentity_7 : matrixInProof_8 (u * v) = matrixInProof_8 u * matrixInProof_8 v := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrixIdentity_460 : matrixInProof_8 (u + v) = matrixInProof_8 u + matrixInProof_8 v := Matrix.map_add _ Rat.cast_add _ _
theorem matrixIdentity_331 : matrixInProof_8 (u - v) = matrixInProof_8 u - matrixInProof_8 v := Matrix.map_sub _ Rat.cast_sub _ _
theorem matrixEqZero_113 : matrixInProof_8 (0 : FlipCondition m ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem matrixIdentity_576 : matrixInProof_8 uᵀ = (matrixInProof_8 u)ᵀ := rfl
theorem injectiveMatrix_9 : Function.Injective (matrixInProof_8 : FlipCondition m ℚ → _) := map_injective Rat.cast_injective
def matrixInProof_12 : FlipCondition m ℝ →+* FlipCondition m ℂ := ofRealHom.mapMatrix
theorem injectiveMatrix_5 : Function.Injective (matrixInProof_12 : FlipCondition m ℝ → _) := map_injective ofReal_injective
theorem matrixIdentity_55 : matrixInProof_12 (matrixInProof_6 u) = matrixInProof_8 u := Matrix.ext fun _ _ => ofReal_ratCast _
theorem subalgebraInProof_53 : matrixInProof_12 u'ᵀ = (matrixInProof_12 u')ᵀ := rfl
theorem matrixEqTrace_9 : (matrixInProof_12 u').trace = u'.trace := (ofReal_sum _ _).symm
end
theorem matrixIdentity_420 (x : MatrixMvPolynomialCondition D.n ℚ) : matrixInProof_8 (∑ k, x k • ϱ k) = matrixZModIdentity ϱ (subIffIdeal ℂ x) := by ext; simp [matrixInProof_8, matrixZModIdentity, subIffIdeal, Matrix.sum_apply]
theorem elimGt_2 (x : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_12 (∑ k, x k • matrixInProof_6 (ϱ k)) = matrixZModIdentity ϱ (comapIdentity x) := by ext; simp [matrixInProof_12, matrixInProof_8, matrixInProof_6, matrixZModIdentity, comapIdentity, Matrix.sum_apply]
theorem singleEqMatrix_5 (i) : matrixZModIdentity ϱ (Pi.single i 1) = matrixInProof_8 (ϱ i) := by simp [matrixZModIdentity, Pi.single_apply]
theorem singleIdentity_62 {k : ℕ} (i : Fin k) : subIffIdeal ℂ (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [subIffIdeal, Pi.single_apply, apply_ite]
theorem mapRatCastMatrixEq_3 {k : ℕ} (σ : valuationSubringArithmeticAction) (x : MatrixMvPolynomialCondition k ℚ) : σ ∘ subIffIdeal ℂ x = subIffIdeal ℂ x := funext fun _ => map_ratCast σ _
theorem matrixIdentity_169 {k l : ℕ} (σ : valuationSubringArithmeticAction) (t : Matrix (Fin k) (Fin l) ℚ) (x) : σ ∘ (matrixInProof_8 t *ᵥ x) = matrixInProof_8 t *ᵥ σ ∘ x := Top.U.mvPolynomialPolynomial_3 σ x
theorem matrixIdentity_601 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : matrixInProof_8 t *ᵥ subIffIdeal ℂ x = subIffIdeal ℂ (t *ᵥ x) := Top.U.mvPolynomialIdentity_22 t x
theorem comapIdentityEqMatrix {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : comapIdentity (aevalIff_2 t x) = matrixInProof_8 t *ᵥ comapIdentity x :=
  funext fun i => by simp [comapIdentity, aevalIff_2, matrixInProof_8, mulVec, dotProduct]
def mvPolynomialIdentity_20 (σ : valuationSubringArithmeticAction) : PrimrecConstCondition ι ≃+* PrimrecConstCondition ι := σ.mapMatrix
theorem zeroEqMatrixEq (σ : valuationSubringArithmeticAction) (Y : PrimrecConstCondition ι) : Y.map σ = mvPolynomialIdentity_20 σ Y := rfl
theorem zeroEq (σ : valuationSubringArithmeticAction) (w : ℂ) (Y : PrimrecConstCondition ι) : mvPolynomialIdentity_20 σ (w • Y) = σ w • mvPolynomialIdentity_20 σ Y := Matrix.ext fun _ _ => map_mul σ _ _
theorem yIdentity_28 (σ : valuationSubringArithmeticAction) (Y : PrimrecConstCondition ι) : mvPolynomialIdentity_20 σ (mvPolynomialIdentity_20 σ.symm Y) = Y := (mvPolynomialIdentity_20 σ).apply_symm_apply Y
theorem yIdentity_46 (σ : valuationSubringArithmeticAction) (Y : PrimrecConstCondition ι) : mvPolynomialIdentity_20 σ.symm (mvPolynomialIdentity_20 σ Y) = Y := (mvPolynomialIdentity_20 σ).symm_apply_apply Y
theorem diagonalIdentity_8 (σ : valuationSubringArithmeticAction) (d : ι → ℂ) : mvPolynomialIdentity_20 σ (diagonal d) = diagonal fun p => σ (d p) := diagonal_map (map_zero σ)
theorem diagonalIdentityApplyIteEq (σ : valuationSubringArithmeticAction) (U : Finset ι) : mvPolynomialIdentity_20 σ (inlGtInr U) = inlGtInr U := by simp [inlGtInr, diagonalIdentity_8, apply_ite σ]
theorem diagonalIdentityTraceEq (σ : valuationSubringArithmeticAction) (d : ι → ℤ) : mvPolynomialIdentity_20 σ (ringHomEqSupport d) = ringHomEqSupport d := by simp [ringHomEqSupport, diagonalIdentity_8]
theorem traceIdentity_21 (σ : valuationSubringArithmeticAction) (Y : PrimrecConstCondition ι) : (mvPolynomialIdentity_20 σ Y).trace = σ Y.trace := (map_sum σ _ _).symm
theorem starIdentity_14 (w : ℂ) : (w • (1 : PrimrecConstCondition ι)).map star = star w • 1 := Matrix.ext fun p q => by
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, star_smul, one_apply, apply_ite star, star_one, star_zero]
theorem mulIdentity_484 (U : Finset ι) : inlGtInr U * inlGtInr U = inlGtInr U := by
  rw [inlGtInr, diagonal_mul_diagonal]; congr; funext p; split_ifs <;> simp
theorem mvPolynomialEqDiagonal (U : Finset ι) : fderivEqAdd U = 1 - (inlGtInr U + inlGtInr U) := by
  rw [fderivEqAdd, inlGtInr, ← diagonal_one, diagonal_add, diagonal_sub]; congr; funext p; split_ifs <;> simp
theorem mulEqOne_89 (U : Finset ι) : fderivEqAdd U * fderivEqAdd U = 1 := by
  rw [fderivEqAdd, diagonal_mul_diagonal, ← diagonal_one]; congr; funext p; split_ifs <;> simp
theorem mulIff_17 {U : Finset ι} {Y : PrimrecConstCondition ι} : Y * fderivEqAdd U = fderivEqAdd U * Y ↔ Y * inlGtInr U = inlGtInr U * Y := by
  rw [mvPolynomialEqDiagonal, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ,
    smul_right_inj two_ne_zero]
theorem diagonalApplyExacts (U : Finset ι) : DiagonalMvPolynomialCondition E (inlGtInr U) := fun p q => by
  rw [inlGtInr, diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]
theorem matrixGt_27 {U : Finset ι} {e : FlipCondition m ℚ} (r : subringInProof_35 β (inlGtInr U) e) : Q β (fun _ => inlGtInr U) (matrixInProof_8 e) := (Q.totalDegreeEqAeval r).congr fun σ => diagonalIdentityApplyIteEq σ U
variable (ρ) in
def natDegreeNeEval_2 (σ : valuationSubringArithmeticAction) (x : MatrixMvPolynomialCondition D.n ℂ) : PrimrecConstCondition ι := mvPolynomialIdentity_20 σ (ρ (σ.symm ∘ x))
theorem singleIdentity_55 (σ : valuationSubringArithmeticAction) (x) : natDegreeNeEval_2 ρ σ x = ∑ k, x k • (ρ (Pi.single k 1)).map σ := by
  simp only [natDegreeNeEval_2, ← zeroEqMatrixEq, aevalIdentity_31 ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]
theorem singleIdentitySubringGt (r : ∀ k, subringInProof_35 β (ρ (Pi.single k 1)) (ϱ k)) (x) : Q β (fun σ => natDegreeNeEval_2 ρ σ x) (matrixZModIdentity ϱ x) :=
  (Q.mprInProof (fun k => Q.totalDegreeEqAeval (r k)) x).congr fun σ => (singleIdentity_55 σ x).symm
section
variable (R : subringInProof_27 D J E h ν 𝔪 ρ)
include R
theorem mulIdentity_227 (σ x y) : natDegreeNeEval_2 ρ σ (ad D.L ℂ x *ᵥ y) = natDegreeNeEval_2 ρ σ x * natDegreeNeEval_2 ρ σ y - natDegreeNeEval_2 ρ σ y * natDegreeNeEval_2 ρ σ x := by
  simp only [natDegreeNeEval_2, mulVecDotProductEq_6, R.lie, map_sub, map_mul]
theorem xEqY_61 {x y} (e : ∀ σ, natDegreeNeEval_2 ρ σ x = natDegreeNeEval_2 ρ σ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ => by
  rw [show σ ∘ (x - y) = σ ∘ x - σ ∘ y from funext fun _ => map_sub σ _ _, map_sub]
  exact sub_eq_zero.2 ((mvPolynomialIdentity_20 σ.symm).injective (e σ.symm)))
theorem xEqY_63 {x y} (e : ρ (subIffIdeal ℂ x) = ρ (subIffIdeal ℂ y)) : x = y := funext fun k => Rat.cast_injective (α := ℂ)
  (congrFun (xEqY_61 R (x := subIffIdeal ℂ x) (y := subIffIdeal ℂ y) fun σ => by rw [natDegreeNeEval_2, natDegreeNeEval_2, mapRatCastMatrixEq_3, mapRatCastMatrixEq_3, e]) k)
theorem grpOverEqZero_2 (δ : ℂ) (σ x) : (natDegreeNeEval_2 ρ (grpOver σ) x)ᵀ * (diagonal fun p => σ (δ * h p)) + (diagonal fun p => σ (δ * h p)) * natDegreeNeEval_2 ρ σ x = 0 := by
  ext p q
  have a := fun k => congrArg σ (congrFun₂ (R.equivPerm_3 (Pi.single k 1)) p q)
  simp only [Pi.star_single, star_one, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul,
    (R.mem.2.1.2.2 σ _ (R.existsNeZeroInjective _ _ _)).2, Matrix.zero_apply, map_zero] at a
  simp only [singleIdentity_55, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, show ∀ w, grpOver σ w = star (σ w) from fun _ => rfl]
  exact Finset.sum_eq_zero fun k _ => by linear_combination x k * σ δ * a k
theorem iffSubmoduleMemBot {σ : valuationSubringArithmeticAction} {C : PrimrecConstCondition ι} : subgroupEquiv_3 𝔪 (mvPolynomialIdentity_20 σ.symm C) ↔ ∀ x, C * natDegreeNeEval_2 ρ σ x = natDegreeNeEval_2 ρ σ x * C := by
  refine ⟨fun k x => by simpa only [map_mul, yIdentity_28] using! congrArg (mvPolynomialIdentity_20 σ) (k _ (R.ran _)), fun k Y y => ?_⟩
  obtain ⟨x, rfl, -⟩ := R.lift Y y
  simpa only [natDegreeNeEval_2, xIdentity_34, map_mul, yIdentity_46] using congrArg (mvPolynomialIdentity_20 σ.symm) (k (σ ∘ x))
theorem notIsEmptyIffMem : Nonempty ι := not_isEmpty_iff.1 fun _ => R.mem.2.2.1.ne.elim fun _ k => k.2 fun _ _ => Subsingleton.elim _ _
end

variable (J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) in
structure submoduleSubmonoidEnd : Prop where
  minpolyIdentity : AlgebraicNumbersMatrixIntermediate J E h ν 𝔪 ρ β ϱ ψ a z n
  f : LT.M.frameInProof β γ K
  matrixInProof_10 : Q β (fun σ => σ α • 1) (matrixInProof_8 a)
  psImpl : matrixInProof_8 ψ = subalgebraInProof_3 β (fun σ => diagonal fun p => σ (δ * h p)) K
  al : α ∈ E ∧ star α = -α
  pr : ∀ σ τ : valuationSubringArithmeticAction, σ α = τ α → ∀ x ∈ E, σ x = τ x
  sd : ∀ (σ : valuationSubringArithmeticAction) p, star (σ (δ * h p)) = -σ (δ * h p)
  contDiffAtInProof : ∀ p, δ * h p ∈ E
  sg : ∀ (σ : valuationSubringArithmeticAction) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
theorem subfieldInProof_5 (M : AlgebraicNumbersMatrixIntermediate J E h ν 𝔪 ρ β ϱ ψ a z n) : ∃ (K : SchemeBranchSmoothCurveIntegralData E), ∃ γ α δ, submoduleSubmonoidEnd J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ := by
  obtain ⟨K, γ, α, δ, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof, reindexFromBlocks, c1, c2, c3Impl⟩ := M.fr
  have s := M.algebraMapEqSingle.1.mem.2.1.2.2
  have k := M.algebraMapEqSingle.1.mem.2.2.2
  refine ⟨K, γ, α, δ, M, ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩, (Q.totalDegreeEqAeval phiInProof).congr fun σ => (zeroEq σ _ _).trans (by rw [map_one]),
    pointSubmoduleLePow.trans (Finset.sum_congr rfl fun t _ => ?_), ⟨phiInProof_2, reindexFromBlocks⟩, c2, fun σ p => by
      rw [← (s σ _ (mul_mem aclInProof (k p).1)).2, star_mul', c1, (k p).2.1, neg_mul, map_neg], fun p => mul_mem aclInProof (k p).1, c3Impl⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _),
    show βᴴ.map (K.s t) = (β.map (K.s t))ᴴ from Matrix.ext fun p q => (s _ _ (b1Impl q p)).2]
  rfl
namespace submoduleSubmonoidEnd
variable (k : submoduleSubmonoidEnd J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ)
include k
theorem matrixInProof_4 (x) : Q β (fun σ => natDegreeNeEval_2 ρ σ x) (matrixZModIdentity ϱ x) := singleIdentitySubringGt k.minpolyIdentity.matrixZMod x
theorem qjImpl : Q β (fun σ => I • ringHomEqSupport fun p => 2 * n σ + 1 - 2 * ν σ p) (matrixInProof_12 (padicAlgCl_2 ϱ z J)) := fun σ => (k.minpolyIdentity.pMemZeroLocus σ).2
theorem castIdentity : ∃ w : valuationSubringArithmeticAction → ℝ, Q β (fun σ => (I * w σ) • 1) (matrixInProof_12 z) := by
  choose w e using fun σ => (k.minpolyIdentity.pMemZeroLocus σ).1
  exact ⟨w, fun σ => (e σ).trans (by rw [Matrix.smul_mul, Matrix.one_mul])⟩
theorem aevalEqPolynomial_2 {w : valuationSubringArithmeticAction → ℂ} {b : FlipCondition m ℂ} (u : Q β (fun σ => w σ • 1) b) (v : Q β X c) : b * c = c * b :=
  k.f.ext (u.mul v) (v.mul u) fun σ => by simp
theorem finrankStrictBound (σ : valuationSubringArithmeticAction) (p) : σ (δ * h p) ≠ 0 := fun e => by simpa [e] using k.sg σ p
theorem lieSub (x y) : matrixZModIdentity ϱ (ad D.L ℂ x *ᵥ y) = matrixZModIdentity ϱ x * matrixZModIdentity ϱ y - matrixZModIdentity ϱ y * matrixZModIdentity ϱ x :=
  k.f.ext (k.matrixInProof_4 _) (((k.matrixInProof_4 x).mul (k.matrixInProof_4 y)).intermediateFieldGt ((k.matrixInProof_4 y).mul (k.matrixInProof_4 x))) fun σ => mulIdentity_227 k.minpolyIdentity.algebraMapEqSingle.1 σ x y
theorem equivPerm_3 (x) : (matrixZModIdentity ϱ x)ᵀ * matrixInProof_8 ψ + matrixInProof_8 ψ * matrixZModIdentity ϱ x = 0 := by
  rw [k.psImpl]; exact subalgebraEqZero_3 (k.matrixInProof_4 x) fun σ => grpOverEqZero_2 k.minpolyIdentity.algebraMapEqSingle.1 δ σ x
theorem isAdicCompleteIdeal (e : c * matrixInProof_8 a = matrixInProof_8 a * c) : ∃ X, Q β X c := ⟨_, k.f.mvPolynomialNeAeval k.pr k.matrixInProof_10 e⟩
theorem subringInProof_42 (u : Q β X c) (e : ∀ x, c * matrixZModIdentity ϱ x = matrixZModIdentity ϱ x * c) (σ) : ∃ w : ℂ, X σ = w • 1 := by
  obtain ⟨w, q⟩ := k.minpolyIdentity.algebraMapEqSingle.2 _ ((iffSubmoduleMemBot k.minpolyIdentity.algebraMapEqSingle.1).2 fun x => k.f.inj (u.mul (k.matrixInProof_4 x)) ((k.matrixInProof_4 x).mul u) (e x) σ)
  exact ⟨σ w, by rw [← yIdentity_28 σ (X σ), q, zeroEq, map_one]⟩
theorem mulIdentity_351 {U : Finset ι} {e : FlipCondition m ℚ} (r : subringInProof_35 β (inlGtInr U) e) : e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a := by
  have q := matrixGt_27 r
  refine ⟨injectiveMatrix_9 ((ofRealIdentity_7 _ _).trans (k.f.ext (q.mul q) q fun _ => mulIdentity_484 U)), injectiveMatrix_9 ?_, injectiveMatrix_9 (by
    rw [ofRealIdentity_7, ofRealIdentity_7, k.aevalEqPolynomial_2 k.matrixInProof_10 q])⟩
  rw [ofRealIdentity_7, ofRealIdentity_7, matrixIdentity_576, k.psImpl, ← mul_one (_ * subalgebraInProof_3 _ _ _), subalgebraIdentity_6 .ackMembership q, ← one_mul (subalgebraInProof_3 β (fun σ => diagonal _) K),
    ← transpose_one (n := Fin m), subalgebraIdentity_6 q .ackMembership]
  simp [inlGtInr, mul_comm]
end submoduleSubmonoidEnd
end PureShimura.MinusculeWeights.S
