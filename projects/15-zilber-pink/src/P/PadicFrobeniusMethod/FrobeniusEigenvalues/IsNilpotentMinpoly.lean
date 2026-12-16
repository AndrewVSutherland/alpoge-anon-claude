import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GeneralPosition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowerSeriesLaurentSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 natDegreeBound)
open MulFinTwoEtaFinTwoTheory (SubmoduleParSubalgebraMatrixBindData subringInProof_5 CoeffEvalCondition)

variable {D : Dt} {p : ℕ} [Fact p.Prime]
def AlgebraMapAlgebraicClosureCondition {n : ℕ} (L : LieLattice n) {F : Type} [Field F] [CharZero F] (g : FlipCondition n F) : Prop :=
  g.map (algebraMap F (AlgebraicClosure F)) ∈ Submonoid.closure
    {u | ∃ x, IsNilpotent (ad L (AlgebraicClosure F) x) ∧ u = IsNilpotent.exp (ad L (AlgebraicClosure F) x)}
def SubsemiringDepCoprimeCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e c => (∀ g ∈ e.subfieldOneMem, ∀ q, AlgebraMapAlgebraicClosureCondition D.L (g.map (· q))) ∧
  ∀ g ∈ subgroupZMod D p, Lie.IsUnitCondition D.L g ∧ g ^ c ∈ e.subfieldOneMem
def CharZeroCastCondition : Prop := ∀ (D : Dt) 𝔱 x, DetTopCondition_2 D 𝔱 x → (∀ δ, DetTopCondition D 𝔱 δ → (∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) →
  ∀ (F : Type) [Field F] [CharZero F] (g : FlipCondition D.n F), AlgebraMapAlgebraicClosureCondition D.L g → g * δ.map Rat.cast = δ.map Rat.cast * g →
    ∀ a ∈ 𝔱, (g *ᵥ fun i => (a i : F)) = fun i => (a i : F)) ∧
  ∃ t, zeroLocusGt t ∈ 𝔱 ∧ D.n ≤ (minpoly ℚ (ad D.L ℚ (zeroLocusGt t))).natDegree - 1 + Module.finrank ℚ 𝔱
def subalgebraExpSym (a : FlipCondition D.n (expAevalIdentity p)) (𝔱 : CoeffConstantZeroCondition D.n) (g : FlipCondition D.n (expAevalIdentity p)) : Prop := ∀ x ∈ 𝔱, (a * g) *ᵥ a⁻¹ *ᵥ isAdicCompleteIdeal_2 p x = isAdicCompleteIdeal_2 p x
def submoduleInProof_49 {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) (γ : FlipCondition D.n (expAevalIdentity p)) (θ : FlipCondition D.n ℚ) (a : FlipCondition D.n (expAevalIdentity p)) (𝔱 : CoeffConstantZeroCondition D.n) : Prop :=
  a ∈ existsSingle D p 3 ∧ (∃ x, DetTopCondition_2 D 𝔱 x) ∧ ∀ g ∈ e.subfieldOneMem, (g * γ = γ * g ∧ g * matrixInProof_10 p θ = matrixInProof_10 p θ * g ↔ subalgebraExpSym a 𝔱 g) ∧
    ∀ g' ∈ e.subfieldOneMem, subalgebraExpSym a 𝔱 g → subalgebraExpSym a 𝔱 g' → g * g' = g' * g
def submoduleInProof_120 (p : ℕ) (U : CoeffConstantZeroCondition D.n) : Submodule (expAevalIdentity p) (MatrixMvPolynomialCondition D.n (expAevalIdentity p)) := Submodule.span (expAevalIdentity p) (isAdicCompleteIdeal_2 p '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))
def leRflLtPowSelf : Prop := SubgroupTopCondition_2 fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → GeneralPositionImpl D U t y →
  C.SrcTgtCoreConditionToRData e.v.σ y y u → subfieldInProof_3 u γ → expSym r₀ (u r₀) 1 → CoeffEvalCondition r₀ u t → intermediateFieldInProof D t θ N → a ∈ existsSingle D p 3 → DetTopCondition_2 D 𝔱 x → subalgebraExpSym a 𝔱 γ → 0 < f →
  DetTopCondition D 𝔱 δ → matrixInProof_10 p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : FlipCondition D.n ℚ), 0 < m ∧ DetTopCondition D 𝔱 θ' ∧ matrixInProof_10 p θ' * a = a * matrixInProof_10 p θ ^ m) →
  submoduleInProof_49 e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ isAdicCompleteIdeal_2 p z ∈ submoduleInProof_120 p U) ∧ ∀ g ∈ e.subfieldOneMem, subalgebraExpSym a 𝔱 g → g *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) ∧
    ∀ z ∈ U, g *ᵥ isAdicCompleteIdeal_2 p z ∈ submoduleInProof_120 p U
def CoprimeMatrixCondition_5 : Prop := NumberFieldDifferentiableOnCondition → SubgroupTopCondition_2 fun {D _ p _} e c => ∀ (P : Pt e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), BsImpl P b γ → Nat.Coprime N p →
  matrixInProof_3.DenEqvCondition D D N θ → matrixInProof_3.algebraicIndependentEqZero θ P.y = P.y → matrixInProof_10 p θ * γ = γ * matrixInProof_10 p θ → submoduleInProof_49 e γ θ a 𝔱 → DetTopCondition D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → MvPolynomialIsHomogeneousCondition_2 (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, PpImpl P γ η j' ∧ subalgebraExpSym a 𝔱 η ∧ IsUnitMvPolynomialCondition N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ FlipConditionCondition_3 D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def MvPolynomialSubgroupCondition_10 : Prop := SubgroupTopCondition_2 fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, ∀ (E : subringInProof_4 e) (δ : FlipCondition D.n ℚ) x (N : ℕ),
  e.DimFinrankCondition Λ ϱ → e.DetTopCondition ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * matrixInProof_3.idealEqFinrank δ →
  x ∈ D.X → matrixInProof_3.DenEqvCondition D D N δ → matrixInProof_3.algebraicIndependentEqZero δ x = x → ∃ realInProof_38, ∃ B : ℕ, e.DimFinrankCondition Λ realInProof_38 ∧ (∀ g, e.DetTopCondition ϱ g → e.DetTopCondition realInProof_38 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (realInProof_38 i i') ≤ p ^ B
def AtTopSubmonoidCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e c => ∀ (P : Pt e) b γ (S : Submonoid (FlipCondition D.n (expAevalIdentity p))) (N : ℕ), BsImpl P b γ →
  (∀ η ∈ S, η ∈ e.subfieldOneMem ∧ KillingFormToSubmoduleCondition P (P.existsDetNatAbs η) ∧ η * γ = γ * η ∧ IsUnitMvPolynomialCondition N η) → (S : Set (FlipCondition D.n (expAevalIdentity p))).encard ≤ p ^ c
def SubringRelativeInequalityAtCondition : Prop := SubgroupTopCondition_2 fun {D C p _} e c => ∀ (P : Pt e) b γ u t θ N (w : ℕ → memPts D.n) w' 𝔱 U x, BsImpl P b γ →
  C.SrcTgtCoreConditionToRData e.v.σ P.y P.y u → subfieldInProof_3 u γ → Nat.Coprime N p → intermediateFieldInProof D t θ N → ad D.L ℝ P.y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 →
  subfieldInProof_3 (fun M => (w M).1) w' → submoduleInProof_49 e γ θ w'⁻¹ 𝔱 → x ∈ D.submoduleSubmodule U P.y → (∀ z ∈ 𝔱, w' *ᵥ isAdicCompleteIdeal_2 p z ∈ submoduleInProof_120 p U) →
  (∀ M, subringInProof p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, isAlgebraicIff (w M).1 *ᵥ a ∈ U) → SubgroupZModCondition.Sub p ((N * p) ^ c) U t P.y x u w 𝔱
def SubringRelativeInequalityAtCondition_2 : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → SubgroupTopCondition_2 fun {_ C p _} e c => ∀ (P : Pt e) b γ u E f x w 𝔱 δ₀ δ, BsImpl P b γ →
  C.SrcTgtCoreConditionToRData e.v.σ P.y P.y u → subfieldInProof_3 u γ → SubmoduleParSubalgebraMatrixBindData C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → SubgroupZModCondition.TrdegOverCondition_2 p (p ^ c) u w δ
def IsAlgClosedMvPolynomialCondition_2 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ 𝔱 x δ₀ δ (N N' : ℕ), DetTopCondition_2 D 𝔱 x → DetTopCondition D 𝔱 δ₀ → DetTopCondition D 𝔱 δ → MvPolynomialIsHomogeneousCondition_2 N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, MvPolynomialIsHomogeneousCondition_2 (d * N') δ)

def BoxSubmoduleCondition (S : EvenAevalIdentityValuationData) : Prop := NumberFieldDifferentiableOnCondition → ∀ D, Top.CastAddCondition D → Lie.SubmoduleColIdentityCondition D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → GeneralPositionImpl D U t y → D.MatrixSubmoduleCondition U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p) γ, ToMonoidHomUnderTheory.affineHeightIdeal v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → expSym r₀ (γ r₀) 1 → CoeffEvalCondition r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ natDegreeBound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        SubgroupZModCondition.Sub p E U t y x γ w 𝔱
def Core (S : EvenAevalIdentityValuationData) : Prop := TopSubgroupCondition S ∧ MeasurableSpaceMeasureCondition_2 S ∧ PolynomialDifferentiableCondition ∧ SubmoduleCondition_22 ∧ AddSubgroupMatrixCondition ∧ SubmoduleIsHomogeneousCondition ∧ SubsemiringDepCoprimeCondition ∧ SubringBaseCondition ∧ MvPolynomialAnalyticOnNhdCondition ∧ IntermediateFieldMatrixCondition_2 ∧ OfFunCondition_2 ∧ TorsionPointsIsOfFinAddOrder ∧ PolynomialMonotoneCondition ∧ SubringCharZeroCondition_3 ∧ IntermediateFieldPrimesCondition ∧
  CharZeroCastCondition ∧ IsAlgClosedMvPolynomialCondition_2 ∧ BasisIntermediateFieldCondition ∧ SubringFinrankIdentityCondition ∧ CoreConditionSpanInsertCondition
def CoreSubgroupConditionCondition : Prop := ∀ S, Core S → ValuationSubringIsHomogeneous_4 → SubringRelativeInequalityAtCondition_2 → ToMonoidHomUnderTheory.PrimeTopCondition S
def ExtMatrixConditionCondition_2 : Prop := ∀ S, Core S → SubgroupCondition_2 S → AffineHeightSubfieldCondition S → GeneralPositionSubmoduleCondition → leRflLtPowSelf → CoprimeMatrixCondition_5 → MvPolynomialSubgroupCondition_10 → SubringRelativeInequalityAtCondition → BoxSubmoduleCondition S

end PureShimura.PadicFrobenius
