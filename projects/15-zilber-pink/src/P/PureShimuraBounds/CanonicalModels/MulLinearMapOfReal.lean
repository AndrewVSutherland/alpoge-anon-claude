import P.PureShimuraBounds.CanonicalModels.NeOfMemOfNotMemQuotientGroup
import P.InvariantKernelsAndNorms.FixedLocusForms.RedDvdMulLeft
import P.InvariantKernelsAndNorms.FixedLocusForms.AdjugateCast
import P.PureShimuraBounds.CanonicalModels.EvalNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.MatrixPosDefCondition Function
open W (IsStarProjectionCondition PrimeMatrixCondition existsFderivContDiff aevalIff_2)
open InvariantKernel (isAlgebraicIff mvPowerSeries_2 MatrixZModCondition ModelClosedConditionCondition)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition)
open AutomorphicForms.P (mvPolynomialEqSum arithmeticActionMembership)
variable {D D' : Dt} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {x y : MatrixMvPolynomialCondition D.n ℝ} {M N : ℕ} {γ : memPts D.n} {g : memPts D'.n}

theorem iffSubmoduleMemBot (hy : y ∈ D.X) : D.FiniteDimensionalStarCondition y ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ (ψ ∘ y) = 0 := by
  refine ⟨fun c φ ψ => (Submodule.mem_bot ℚ).1 (c.2.le (Submodule.subset_span
    ⟨_, toRMemSubmodule.1 (subDep_2 hy).2.2 φ, _, toRMemSubmodule.1 (subDep_2 hy).2.2 ψ, rfl⟩)), fun e => ?_⟩
  obtain ⟨U, u, k⟩ : ∃ U : CoeffConstantZeroCondition D.n, y ∈ submoduleInProof_2 U ∧ ∀ a, (∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ a *ᵥ (φ ∘ y) = 0) → ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 :=
    ⟨Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y), toRMemSubmodule.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩, fun a h _ m =>
      (Submodule.span_le (p := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 (Set.range_subset_iff.2 h) m⟩
  have z : ∀ a ∈ U, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 := fun a p => k a fun φ => by rw [mulVecDotProductEq, k _ (e φ) a p, neg_zero]
  have l : D.subDep y ≤ U := sInf_le ⟨fun a p b q => by rw [z a p b q]; exact zero_mem _, u⟩
  exact ⟨hy, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact z a (l p) b (l q))⟩
section
variable (h : D.Hom D' α)
include h
theorem mvPolynomialIsHomogeneous_2 (hy : y ∈ D.X) : matrixInProof_4 α *ᵥ y ∈ D'.X := h.2 y hy
theorem evalIdentity_40 (x) : ad D'.L ℝ (matrixInProof_4 α *ᵥ x) * matrixInProof_4 α = matrixInProof_4 α * ad D.L ℝ x :=
  (submoduleIff (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (matrixInProof_4 α) ∘ₗ matrixInProof_14 D'.L ℝ ∘ₗ (matrixInProof_4 α).mulVecLin) (mulLinearMap ℝ (matrixInProof_4 α) ∘ₗ matrixInProof_14 D.L ℝ))).2
    (fun x _ => show ad D'.L ℝ (matrixInProof_4 α *ᵥ _) * matrixInProof_4 α = matrixInProof_4 α * ad D.L ℝ _ by rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← mulIdentity_4, h.1]) yMemSubmodule
theorem matrixIdentity_56 (y) : D'.ofRealIdentity_2 (matrixInProof_4 α *ᵥ y) * (matrixInProof_4 α).map ofReal = (matrixInProof_4 α).map ofReal * D.ofRealIdentity_2 y := by
  rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, ← ofRealIdentity_7, ← ofRealIdentity_7, evalIdentity_40 h]
theorem hpmImpl (y) : D'.pm (matrixInProof_4 α *ᵥ y) * (matrixInProof_4 α).map ofReal = (matrixInProof_4 α).map ofReal * D.pm y :=
  mulIdentity_90 _ (mulIdentity_153 (mulIdentity_90 I (matrixIdentity_56 h y)) (powIdentity_80 (matrixIdentity_56 h y)))
theorem hplImpl (y) : D'.natDegreeNeEval_2 (matrixInProof_4 α *ᵥ y) * (matrixInProof_4 α).map ofReal = (matrixInProof_4 α).map ofReal * D.natDegreeNeEval_2 y := by
  rw [Dt.natDegreeNeEval_2, Dt.natDegreeNeEval_2, ← neg_smul, ← neg_smul]
  exact mulIdentity_90 _ (addIdentity_74 (mulIdentity_90 I (matrixIdentity_56 h y)) (powIdentity_80 (matrixIdentity_56 h y)))
theorem he2Impl (Z) : D'.e2 ((matrixInProof_4 α).map ofReal *ᵥ Z) * (matrixInProof_4 α).map ofReal = (matrixInProof_4 α).map ofReal * D.e2 Z := by
  have c : ad D'.L ℂ ((matrixInProof_4 α).map ofReal *ᵥ Z) * (matrixInProof_4 α).map ofReal = (matrixInProof_4 α).map ofReal * ad D.L ℂ Z := by
    obtain ⟨u, v, rfl⟩ := oneLtLog Z
    rw [mulVec_add, mulVec_smul, addIdentity_2, addIdentity_2, matrixMapSmulEq, matrixMapSmulEq, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal]
    exact addIdentity_74 (matrixIdentity_56 h u) (mulIdentity_90 I (matrixIdentity_56 h v))
  exact addIdentity_74 (addIdentity_74 mulIdentity_156 c) (mulIdentity_90 _ (powIdentity_80 c))
theorem hcoImpl (hy : y ∈ D.X) (hx : x ∈ D.X) : D'.co (matrixInProof_4 α *ᵥ y) (matrixInProof_4 α *ᵥ x) = (matrixInProof_4 α).map ofReal *ᵥ D.co y x := by
  have k := subalgebraInProof_49 (addIdentity_74 (subalgebraInProof_34 (hpmImpl h x) (hpmImpl h y)) (subalgebraInProof_34 (mulIdentity_153 mulIdentity_156 (hpmImpl h x)) (mulIdentity_153 mulIdentity_156 (hpmImpl h y))))
    (((continuousContinuous D').1 _ (mvPolynomialIsHomogeneous_2 h hy)).2 _ (mvPolynomialIsHomogeneous_2 h hx)).2.2.1.isUnit (((continuousContinuous D).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [Dt.co, Dt.co, comapIdentityEqOfReal, mulVecMulVecCharZeroEq (hpmImpl h x), mulVecMulVecCharZeroEq k, mulVec_smul]
theorem matrixMembership_12 (b : D'.y₀ = matrixInProof_4 α *ᵥ D.y₀) {f : MatrixMvPolynomialCondition D'.n ℝ → ℂ} (a : f ∈ D'.castGtDet) : (fun y => f (matrixInProof_4 α *ᵥ y)) ∈ D.castGtDet := by
  obtain ⟨⟨F, p, r⟩, C, c, t⟩ := a
  have e : ∀ x ∈ D.X, D'.co D'.y₀ (matrixInProof_4 α *ᵥ x) = (matrixInProof_4 α).map ofReal *ᵥ D.co D.y₀ x := fun x m => by rw [b]; exact hcoImpl h mvPolynomialEqSum m
  refine ⟨⟨fun ξ => F ((matrixInProof_4 α).map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap ((matrixInProof_4 α).map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, mvPolynomialIsHomogeneous_2 h hx, e x hx⟩), fun x hx => (r _ (mvPolynomialIsHomogeneous_2 h hx)).trans (congrArg F (e x hx))⟩,
    |C| * (1 + ‖LinearMap.toContinuousLinearMap (matrixInProof_4 α).mulVecLin‖) ^ c, c, fun y hy => (t _ (mvPolynomialIsHomogeneous_2 h hy)).trans ?_⟩
  have t : ‖matrixInProof_4 α *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap (matrixInProof_4 α).mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_nonneg y, norm_nonneg (LinearMap.toContinuousLinearMap (matrixInProof_4 α).mulVecLin)]
theorem hcmImpl (c : D.FiniteDimensionalStarCondition y) : D'.FiniteDimensionalStarCondition (matrixInProof_4 α *ᵥ y) := (iffSubmoduleMemBot (mvPolynomialIsHomogeneous_2 h c.1)).2 fun φ ψ => by
  rw [matrixIdentity_24, matrixIdentity_24, mulVecMulVecCharZeroEq (h.1 _).symm, (iffSubmoduleMemBot c.1).1 c, mulVec_zero]
end
theorem idealEqTop {n : ℕ} (γ δ : memPts n) : isAlgebraicIff (γ * δ) = isAlgebraicIff γ * isAlgebraicIff δ := idealIdentityIdentity_2 γ δ
theorem z1Impl {n : ℕ} : isAlgebraicIff (1 : memPts n) = 1 := idealIdentityEqOne
theorem toSubmoduleInProof {n : ℕ} (γ : memPts n) : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 ∧ isAlgebraicIff γ⁻¹ * isAlgebraicIff γ = 1 := idealIdentityIdentity γ
def subgroupInProof {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : Subgroup (memPts b × memPts a) where
  carrier := {p | isAlgebraicIff p.2 * α = α * isAlgebraicIff p.1}
  mul_mem' {p q} h k := show isAlgebraicIff (p.2 * q.2) * α = α * isAlgebraicIff (p.1 * q.1) by rw [idealEqTop, idealEqTop]; exact subalgebraInProof_34 h k
  one_mem' := show isAlgebraicIff 1 * α = α * isAlgebraicIff 1 by rw [z1Impl, z1Impl, mulIdentity_156]
  inv_mem' {p} h := show isAlgebraicIff p.2⁻¹ * α = α * isAlgebraicIff p.1⁻¹ by
    rw [← Matrix.mul_one (isAlgebraicIff _ * α), ← (toSubmoduleInProof p.1).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ α, ← show isAlgebraicIff p.2 * α = _ from h,
      ← Matrix.mul_assoc, (toSubmoduleInProof _).2, Matrix.one_mul]
theorem idealIdentityEqMatrix (h : isAlgebraicIff g * α = α * isAlgebraicIff γ) : idealIdentity ℝ g * matrixInProof_4 α = matrixInProof_4 α * idealIdentity ℝ γ := by rw [← castIdentity, ← castIdentity, ← mulIdentity_4, ← mulIdentity_4, h]
theorem arithmeticActionEqMatrix (h : isAlgebraicIff g * α = α * isAlgebraicIff γ) (y) : arithmeticAction g (matrixInProof_4 α *ᵥ y) = matrixInProof_4 α *ᵥ arithmeticAction γ y := mulVecMulVecCharZeroEq (idealIdentityEqMatrix h) y
theorem algebraMapIdentity_104 (h : isAlgebraicIff g * α = α * isAlgebraicIff γ) : adjoinEqA D' g * (matrixInProof_4 α).map ofReal = (matrixInProof_4 α).map ofReal * adjoinEqA D γ := by
  rw [idealIdentityIdentity_7, idealIdentityIdentity_7, ← ofRealIdentity_7, ← ofRealIdentity_7, idealIdentityEqMatrix h]
theorem la (m : γ ∈ D.subMembership M) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((canonicalHeights D M).1 γ).1 m).1
theorem zModEqOne (m : γ ∈ D.subMembership M) (i j) : ∃ k : ℤ, (isAlgebraicIff γ - 1) i j = M * k := by
  obtain ⟨k, e⟩ := (((canonicalHeights D M).1 γ).1 m).2 i j
  exact ⟨k, by rw [show (isAlgebraicIff γ - 1) i j = ((γ.1 - 1) i j : ℤ) by simp [isAlgebraicIff, one_apply], e]; push_cast; rfl⟩
theorem subMembershipLePow (d : M ∣ N) : D.subMembership N ≤ D.subMembership M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem maxIdentitySubgroup {Γ : Subgroup (memPts D.n)} {Y : ℕ} (l : Γ ≤ D.subMembership N) (a : Γ.relIndex (D.subMembership N) ≠ 0 ∧ Γ.relIndex (D.subMembership N) ≤ Y)
    (p : 0 < N) (d : 3 ∣ N) : MatrixZModCondition D Γ (Y * N ^ D.n ^ 2) :=
  have t := FixedLocusForms.ModCastBetaReduceTheory.maxIdentity (D := D) p d
  ⟨l.trans t.1, by
    rw [← Subgroup.relIndex_mul_relIndex Γ _ _ l t.1]
    exact ⟨mul_pos (Nat.pos_of_ne_zero a.1) t.2.1, Nat.mul_le_mul a.2 t.2.2⟩⟩
theorem mvPowerSeries_19 {ψ : Matrix (Fin D.n) (Fin D'.n) ℚ} {d d' : ℕ} (i : ψ * α = 1) (a : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (hd : ∀ i j, (d : ℚ) * ψ i j ∈ (⊥ : Subring ℚ)) (hd' : ∀ i j, (d' : ℚ) * α i j ∈ (⊥ : Subring ℚ))
    (b : ∀ (g : memPts D'.n) A, ArithmeticActionCondition_2 D'.L D'.y₀ g → isAlgebraicIff g * α = α * A → A * ψ = ψ * isAlgebraicIff g → ∀ x ∈ D.X, matrixInProof_4 A *ᵥ x ∈ D.X)
    (m : g ∈ D'.subMembership (N * (d * d'))) (c : isAlgebraicIff g * (α * ψ) = α * ψ * isAlgebraicIff g) :
    ∃ γ ∈ D.subMembership N, isAlgebraicIff g * α = α * isAlgebraicIff γ ∧ isAlgebraicIff γ * ψ = ψ * isAlgebraicIff g := by
  have n : ∀ A B : FlipCondition D.n ℚ, α * A = α * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ g ∈ D'.subMembership (N * (d * d')), isAlgebraicIff g * (α * ψ) = α * ψ * isAlgebraicIff g → ∃ A, (isAlgebraicIff g * α = α * A ∧ A * ψ = ψ * isAlgebraicIff g) ∧
      D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g m c => by
    have w : isAlgebraicIff g * α = α * (ψ * (isAlgebraicIff g * α)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
    have w' : ψ * (isAlgebraicIff g * α) * ψ = ψ * isAlgebraicIff g := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, c, Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
    refine ⟨_, ⟨w, w'⟩, ⟨fun x => n _ _ ?_, b g _ (la m) w w'⟩, ?_⟩
    · rw [← subalgebraInProof_34 w (a x).symm, ← subalgebraInProof_34 (a _).symm w, ← mulVecMulVecCharZeroEq w]
      exact congrArg (· * α) (idealIdentityIdentity_3 (la m) _)
    rw [show ψ * (isAlgebraicIff g * α) - 1 = ψ * ((isAlgebraicIff g - 1) * α) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, i]]
    exact mulIdentity_405 hd hd' (zModEqOne m)
  obtain ⟨A, p1, p2, p3Impl⟩ := k g m c
  obtain ⟨A', r1, r2, addBound⟩ := k g⁻¹ (inv_mem m) ((subgroupInProof (α * ψ)).inv_mem (x := (g, g)) c)
  obtain ⟨γ, u, rfl⟩ := aIdentity_55 (n _ _ (by rw [← subalgebraInProof_34 p1.1 r1.1, (toSubmoduleInProof g).1, mulIdentity_156])) p2 r2 p3Impl addBound
  exact ⟨γ, u, p1⟩
theorem k3 {R : Type} [Field R] {π : Matrix (Fin D.n) (Fin D'.n) R} {ι : Matrix (Fin D'.n) (Fin D.n) R}
    (h : ∀ x, ad D'.L R x * ι = ι * ad D.L R (π *ᵥ x)) (v) : ad D'.L R (ι *ᵥ v) = ι * (ad D.L R v * π) :=
  mulVec_injective (funext fun x => by
    rw [mulVecDotProductEq, mulVecMulVecCharZeroEq (h x), mulVecDotProductEq, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
variable (D) in
def submoduleInProof_158 (Γ : Subgroup (memPts D.n)) (k : ℕ) : Submodule ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ) where
  carrier := {f | f ∈ D.castGtDet ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y}
  add_mem' a b := ⟨(AutomorphicForms.P.subalgebraInProof_6 D).add_mem a.1 b.1, fun γ m y t => by rw [Pi.add_apply, Pi.add_apply, a.2 γ m y t, b.2 γ m y t, mul_add]⟩
  zero_mem' := ⟨(AutomorphicForms.P.subalgebraInProof_6 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := ⟨(AutomorphicForms.P.subalgebraInProof_6 D).smul_mem a.1 c, fun γ m y t => by rw [Pi.smul_apply, Pi.smul_apply, a.2 γ m y t, mul_smul_comm]⟩
theorem equivPerm {Γ k f} : mvPowerSeries_2 D Γ 1 k f ↔ f ∈ submoduleInProof_158 D Γ k := FixedLocusForms.ModCastBetaReduceTheory.arithmeticActionIff

end PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
