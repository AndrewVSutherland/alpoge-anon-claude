import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RootSetOne
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopCanonicalHeightsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv subringInProof natDegreeBound)
open MulFinTwoEtaFinTwoTheory (ValuationCondition subringInProof_5)
open ToMonoidHomUnderTheory (affineHeightIdeal)
open Top (dualNumber)
open PadicFrobenius (DetTopCondition_2 DetTopCondition)

variable (D : Dt)
def SubmoduleLiftCondition (𝔱 : CoeffConstantZeroCondition D.n) (δ₀ : FlipCondition D.n ℚ) : Prop := DetTopCondition D 𝔱 δ₀ ∧ (∀ a, δ₀ *ᵥ a = a → a ∈ 𝔱) ∧ (minpoly ℚ δ₀).Separable ∧
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
variable {D}
def PolynomialNatDegreeCondition : Prop := ∀ (D : Dt) 𝔱 x, DetTopCondition_2 D 𝔱 x → ∃ δ₀, SubmoduleLiftCondition D 𝔱 δ₀ ∧ (∀ δ, DetTopCondition D 𝔱 δ → ∃ P : ℚ[X], δ = aeval δ₀ P) ∧
  ∃ P : ℂ[X], D.ofRealIdentity_2 x = aeval (matrixInProof_3.idealEqFinrank δ₀) P
def DetMatrixCondition_2 : Prop := ∀ (D : Dt), ∀ x ∈ D.X, ∀ δ, (∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) → δ.det ≠ 0 → matrixInProof_4 δ *ᵥ x = x →
  D.subsemiringDep D δ ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ rtImpl δ, ‖b‖ = 1) ∧ ∀ P, AevalCondition_10 (rtImpl δ) P → D.subsemiringDep D (aeval δ P) ∧
    ∀ a, δ *ᵥ a = a → aeval δ P *ᵥ a = a
def MvPolynomialEvalCondition_4 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) k y, C.subalgebraInProof k y → ∀ M, 0 < M → (∀ σ u u', C.SrcTgtCoreConditionToRData σ y y u → C.SrcTgtCoreConditionToRData σ y y u' →
  expSym M (u M) (u' M)) ∧ ∃ E : dualNumber, FiniteDimensional ℚ E ∧ ∀ σ u, submoduleMatrix_2 E σ → C.SrcTgtCoreConditionToRData σ y y u → expSym M (u M) 1
def SubMembershipValuationCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), (∀ k y, C.subalgebraInProof k y → ∃ N, 0 < N ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p), ¬ p ∣ N → One v k → ValuationCondition C v y) ∧
  ∀ x, D.FiniteDimensionalStarCondition x → ∃ k, C.subalgebraInProof k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.SrcTgtCoreConditionToRData τ x x u → submoduleMatrix_2 k τ
def AevalPolynomialCondition : Prop := ∀ (n l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) (F : Type) [Field F] (σ : F →+* F) (G c : FlipCondition n F)
  (s : ℤ → Finset F), (∀ i, ∀ a ∈ s i, σ a = a ∧ ∀ j, a ∈ s j → j = i) → PadicFrobenius.AddSubgroupMonoEqZeroOfNegEqZeroOf H μ c → PadicFrobenius.CommuteIsHomogeneousCondition σ G G c →
  (∀ i j, H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ → aeval c (∏ a ∈ s (H.wt i ⬝ᵥ μ), (Polynomial.X - Polynomial.C a)) i j = 0) → PadicFrobenius.AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G
section
variable {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : PadicFrobenius.padicAlgCl D C p)
def CoeffEvalCondition (x : MatrixMvPolynomialCondition D.n ℝ) (δ₀ : FlipCondition D.n ℚ) : Prop := matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 e.w C x ∧ (∃ d, d.Coprime p ∧ matrixInProof_3.DenEqvCondition D D d δ₀) ∧ matrixInProof_3.algebraicIndependentEqZero δ₀ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, matrixInProof_3.idealEqFinrank δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • comapIdentity x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ rtImpl δ₀, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (b - q) < ε) ∧ ∀ b' ∈ rtImpl δ₀, e.v.ν (b - b') < 1 → wt b = wt b'
def ValuationValuationSubringCondition (x : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ x' u, C.SrcTgtCoreConditionToRData e.v.σ x x' u → ∃ α, (∃ j, matrixInProof_3.DenEqvCondition D D (p ^ j) α) ∧ matrixInProof_3.algebraicIndependentEqZero α x = x' ∧
  (∀ M, 0 < M → M.Coprime p → Eqv p M α (isAlgebraicIff (u M))) ∧ ∀ d β, Nat.Coprime d p → matrixInProof_3.DenEqvCondition D D d β → matrixInProof_3.algebraicIndependentEqZero β x' = x →
    ∀ (z : MatrixMvPolynomialCondition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 → ad D.L ℂ (Complex.I • comapIdentity x) *ᵥ z = (k : ℂ) • z → matrixInProof_3.idealEqFinrank (β * α) *ᵥ z = a • z →
      e.v.ν a = e.v.ν p ^ k
end
def IsUnitMatrixCondition : Prop := PadicFrobenius.SubgroupTopCondition_2 fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def CanonicalHeightsSubgroupZMod : Prop := PadicFrobenius.SubgroupTopCondition_2 fun e _ => ∀ x δ₀, CoeffEvalCondition e x δ₀ → ValuationValuationSubringCondition e x
def CanonicalHeightsSubgroupZMod_6 : Prop := PadicFrobenius.MatrixLiftCondition_2 → PadicFrobenius.SubringCountableCondition → IsUnitMatrixCondition
def CanonicalHeightsSubgroupZMod_7 : Prop := F.CanonicalHeightsImpl → F.C2Impl → AdelicGaloisAction.modelInProof_2 → DetMatrixCondition_2 → AevalPolynomialCondition → PadicFrobenius.MatrixLiftCondition_2 → PadicFrobenius.SubringCountableCondition → PadicFrobenius.PointsUniformCondition → PadicFrobenius.MatrixConditionMatrixCondition → PadicFrobenius.MvPolynomialSubringCondition_2 → PadicFrobenius.ValuationConditionInlCondition → IsUnitMatrixCondition → CanonicalHeightsSubgroupZMod
def BasisIntermediateFieldCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∃ k : dualNumber, FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, DetTopCondition_2 D 𝔱 x → SubmoduleLiftCondition D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : MatrixSubmoduleArithmeticAction q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀)) → (S.C D).SrcTgtCoreConditionToRData w.σ x x u → ∃ ψ, DetTopCondition D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (isAlgebraicIff (u M))) ∧ ∀ (z : MatrixMvPolynomialCondition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • comapIdentity x) *ᵥ z = (k : ℂ) • z → matrixInProof_3.idealEqFinrank ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def SubringConditionCondition_2 : Prop := CoreConditionSpanInsertCondition → PolynomialNatDegreeCondition → DetMatrixCondition_2 → SubMembershipValuationCondition → CanonicalHeightsSubgroupZMod → ∀ S, PadicFrobenius.TopSubgroupCondition S → BasisIntermediateFieldCondition S
def MatrixSubgroupZModCondition : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ArithmeticActionSpanBoundCondition → CoreConditionSpanInsertCondition → PolynomialNatDegreeCondition → DetMatrixCondition_2 → MvPolynomialEvalCondition_4 → SubMembershipValuationCondition → MinpolySeparableCondition → ∀ S, BasisIntermediateFieldCondition S → PadicFrobenius.MeasurableSpaceMeasureCondition_2 S
def SubalgebraSubgroupZModCondition : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ArithmeticActionSpanBoundCondition → PolynomialNatDegreeCondition → DetMatrixCondition_2 → MvPolynomialEvalCondition_4 → SubMembershipValuationCondition → ElimMatrixCondition → BinaryPolynomialIsAlgClosedCondition → ∀ S, BasisIntermediateFieldCondition S → PadicFrobenius.TopCanonicalHeightsCondition S
def SubalgebraCondition_11 : Prop := DetMatrixCondition_2 → MinpolySeparableCondition_4 → DistBoundSubmoduleCondition → PadicFrobenius.PolynomialDifferentiableCondition

variable (C : D.BaseBaseIsAlgebraicYData) (l : ℕ) [Fact l.Prime]
def PrimeMatrixLimTopData (y : MatrixMvPolynomialCondition D.n ℝ) (σ : valuationSubringArithmeticAction) (a : FlipCondition D.n ℤ_[l]) : Prop := ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧
  ∀ (j : ℕ) i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i'
variable {l} in
def AevalNormCondition {n : ℕ} {F : Type} [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin n × Fin n) F) (a : FlipCondition n ℤ_[l]) : Prop :=
  MvPolynomial.eval (fun i => algebraMap ℚ_[l] F (a i.1 i.2)) Q = 0
def CutOutInWeightEncardCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y → ∃ c, 0 < c ∧
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin D.n × Fin D.n) F) (E : dualNumber) (r : ℕ),
    FiniteDimensional ℚ E → 0 < r → (∀ p (v : MatrixSubmoduleArithmeticAction p) a, ¬ p ∣ r → One v E → PrimeMatrixLimTopData (S.C D) l y v.σ a → AevalNormCondition Q a) →
    ∀ σ a, submoduleMatrix_2 k σ → PrimeMatrixLimTopData (S.C D) l y σ a → AevalNormCondition Q (a ^ c)
def SubgroupZModModelCondition_10 : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ArithmeticActionSpanBoundCondition → FiniteDimensionalSubmoduleMatrix → DetMatrixCondition_2 → MvPolynomialEvalCondition_4 → SubMembershipValuationCondition → FiniteDimensionalSubmonoidCondition → ValuationSubringIdealCondition_7 → ∀ S, ToMonoidHomUnderTheory.PrimeTopCondition S → CutOutInWeightEncardCondition S

end PureShimura.SpecialPointFrobenius
