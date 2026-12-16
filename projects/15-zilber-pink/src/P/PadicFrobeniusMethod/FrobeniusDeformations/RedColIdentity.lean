import P.PadicFrobeniusMethod.FrobeniusDeformations.K1MemSetOf
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p N M : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : FlipCondition n A} {Z : MatrixMvPolynomialCondition n A} {φ : A →+* A}
namespace TwoFamGenSymData
variable (E : TwoFamGenSymData H μ A)
include E
end TwoFamGenSymData
theorem idealMemSpanSingletonSelf (psImpl : PrimeLiftCondition) : MvPolynomialTopCondition_42 := PureShimura.PadicFrobenius.SubalgebraPrimeCondition.up ( mvPolynomialTop_8 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pairInProof_2 a, fun k _ h => ⟨aIdentityAddMem h (isRegularDet P.1 a.up), (mulEqSubmodule · h)⟩, ?_⟩
  rintro m ψ _ hScIdentity _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, e3Impl, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, oneMemPow⟩, ⟨a2, powBoundInProof⟩, ⟨a3, oneBound⟩, a4Impl, mulBoundInProof_4⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := gIdentity_3 P.1 e
  have o : ∀ M : FlipCondition n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : SubmoduleSystemMatrixCondition m A →+* A) = M := fun M => rfl
  have e4 := mvPolynomialInProof_41 a.mvPolynomialNeAeval MvPowerSeries.C (RingHom.ext w.2.2.2)
  have e5 := congrArg (·.map ψ) e2
  have e6 := congrArg (·.map MvPowerSeries.constantCoeff) e3Impl
  simp only [CommuteIsHomogeneousCondition, Matrix.map_mul, derivationSubmoduleIdentity, o, powBoundInProof, mulBoundInProof_4, mul_one] at e3Impl e4 e5 e6
  refine ⟨⟨⟨⟨_, addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (isAlgebraicValuation (aevalIdentity_7 a3 ψ)) (aevalIdentity_7 b _)) a1, rfl⟩, _, addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (aevalIdentity_7 b' MvPowerSeries.C) a2) (isAlgebraicValuation a4Impl), ?_⟩,
    by simpa using valuationIdentity_14 (mvPolynomialInProof_100 (p := p) a4Impl) (mvPolynomialInProof_73 a.up _), ?_⟩, ?_, e6, by rw [Matrix.map_mul, mulBoundInProof_4, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← e3Impl, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet a4Impl)]
  · rw [CommuteIsHomogeneousCondition, ← mul_assoc, e3Impl, mul_assoc, e1, ← mul_assoc, e4, Matrix.map_mul, ← mul_assoc _ (derivationSubmodule p H μ _) (_ * α), mul_assoc (β'.map ψ),
      e5, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← oneBound]
      exact Matrix.ext fun i j => DFunLike.congr_fun (mvPowerSeriesIdentity_2 psImpl hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, derivationSubmoduleIdentity, evalIff_3 (analyticAtGtDet (aevalIdentity_7 a3 ψ)), this, inv_one, one_mul, o, oneMemPow, mul_one])
theorem redColIdentity : MvPolynomialTopCondition_82 := PureShimura.PadicFrobenius.SubalgebraPrimeCondition.up ( mvPolynomialTop_8 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, k1Impl, k2Impl, g1, g2, c⟩ := E.expLen P φ a.wn.1 u
  obtain ⟨k', g', k1', matrixIdentity_41, subalgebraCoreCondition, hMulLeMulOfNonnegRightIdentity_2, c'⟩ := E.expLen P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', subalgebraCoreCondition, rfl⟩, mvPolynomialInProof_115 k1' a.up (isAlgebraicValuation k1Impl),
    coeffMemW (continuousAtGtOfReal c (analyticAtGtDet k1Impl)) (coeffMemW a.mvPolynomialNeAeval c')⟩
  have e0 : constInProof φ (derivationSubmodule p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * constInProof φ G Γ N := by
    rw [constInProof, constInProof, mul_assoc, mulEqPow_6 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet k1Impl),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, SubmoduleCondition H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.submoduleZeroMem_2 P.1 b.up (E.finitePlaceLeInfinitePlace P subalgebraCoreCondition g2 hMulLeMulOfNonnegRightIdentity_2 b.mvPolynomialNeAeval (analyticAtGtDet g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.polynomialIdentity_2 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.polynomialIdentity_2 P.1 subalgebraCoreCondition hMulLeMulOfNonnegRightIdentity_2
  have e := congrArg (· *ᵥ E.h) b.mvPolynomialNeAeval
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.injDiagonalMapEq φ E, ringHomMapMulVecEq, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => polynomialIdentity l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, SubmoduleCondition H μ Λ X ∧ submonoidCharZero φ (derivationSubmodule p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [submonoidCharZero, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, y1Impl, y⟩ := E.polynomialIdentity_2 P.1 (aevalIdentity_7 subalgebraCoreCondition (φ ^ j)) (kerRange hMulLeMulOfNonnegRightIdentity_2 _)
      refine ⟨_, submoduleInProof_32.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y1Impl ((p : B) ^ d)) (E.memSetOfAddDotProduct (aevalIdentity_7 subalgebraCoreCondition (φ ^ j)) (kerRange hMulLeMulOfNonnegRightIdentity_2 _) x), ?_⟩
      rw [addEqPow_3, ← mulVec_mulVec, e, Matrix.map_mul, derivationSubmoduleIdentity, y _ _ (submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := submoduleInProof_32.existsCharZeroIsAlgClosed (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := submoduleInProof_32.smul x' (p : B)
  rw [mulVec_mulVec, mulEqPow_6 b.mvPolynomialNeAeval, ← constInProof] at e
  have U := (valuationIdentity_14 (mvPolynomialInProof_100 (E.submoduleIsUnitIffIsUnitDet x'')) (E.pairInProof_2 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.addIdentity_65 x'', E.mulEqComap x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.matrixMapSmulEq, smul_mul_assoc, E.submoduleMvPolynomialEq] at U
  refine E.left P.1 (arithmeticEqMvPolynomial P) (aevalIdentity_7 k1' (φ ^ N)) (kerRange matrixIdentity_41 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine mulEqSubmodule (fun i j h => ?_) k2Impl
  have := congrFun₂ (gIdentity_2 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, a4Impl⟩ := abs_le.1 (E.w j)
  rw [arithmeticInProof_3, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * constInProof φ _ Δ N : FlipCondition n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.starIdentity
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2)
end PureShimura.PadicFrobenius.FrobeniusMatrices
