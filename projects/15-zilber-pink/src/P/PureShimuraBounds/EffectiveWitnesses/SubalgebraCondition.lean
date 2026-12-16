import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc
import P.SpecialClosureComplexity.HilbertFunctionBounds.TrueMinimal
import P.MumfordTateHeights.SymplecticBlockEmbeddings.SubmoduleCompletionSubmodule
import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.Eqn
import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleCompletionCondition
import P.PureShimuraBounds.EffectiveWitnesses.PolynomialNatDegreeCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.X
open PureShimura ValInvImpTheory Matrix NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction MvPolynomialIsHomogeneousCondition_2)
open MulFinTwoEtaFinTwoTheory (SubmoduleParSubalgebraMatrixBindData subringInProof_5 ValuationCondition CoeffEvalCondition)
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def MatrixCondition_15 (P : ℕ → ℕ → Prop) : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → ∃ c ≤ F R, P n c
def DerivationSubringCondition (P : Dt → ℕ → Prop) : Prop := ∀ D R, mvPowerSeries_3 D R → ∃ c ≤ F R, P D c
def UniformBoundsGeneralPosition_2 (P : Dt → ℕ → Prop) : Prop := ∀ D R, ComplexityBounds.PlaceValuationIdentityCondition R D → ∃ c ≤ F R, P D c

def SubringPderivGtCondition : Prop := ∀ R, ContainsSpecialLinearImpl R → ValInvImpTheory.SubmoduleSubmoduleCondition R
def ValuationSubringOverCondition_3 := MatrixCondition_15 F fun n => valuationLePow fun h : InvariantKernel.ValuationSubringOverCondition_3 => h n
def PrimrecPrimrecRelCondition_2 := MatrixCondition_15 F fun n => valuationLePow fun h : InvariantKernel.PrimrecPrimrecRelCondition_2 => h n
def matrixCondition_8 := MatrixCondition_15 F fun n => valuationLePow fun h : InvariantKernel.matrixCondition_8 => h n
def topInProof_5 := DerivationSubringCondition F fun D => valuationLePow fun h : SpecialClosureComplexity.topInProof_5 => h D

def PtsTailGtCondition : Prop := ∀ (D : Dt) R k, mvPowerSeries_3 D R → (∀ i, D.subringInProof_4 3 k fun y => (S.C D).θ 3 y i) →
  ∃ ζ, IsAlgebraicSubringCondition (F R) ζ ∧ valuationLePow (fun h : H.PtsTailGtCondition ∧ ∀ i, D.subringInProof_4 3 k fun y => (S.C D).θ 3 y i => h.1 D (S.C D) k h.2) ζ
def TopCondition_7 : Prop := ∀ D n R, ComplexityBounds.PlaceValuationIdentityCondition R D → n ≤ R → ReplaceNormAddLeOfLeTheory.TrueConditionCondition S D n (F R)
def TopCondition_6 : Prop := ∀ D n R, ComplexityBounds.PlaceValuationIdentityCondition R D → n ≤ R → ReplaceNormAddLeOfLeTheory.TrueConditionCondition_2 S D n (F R)
def CharZeroCardCondition : Prop := M.CharZeroCardCondition F S fun b 𝒢 => ∀ g ∈ 𝒢, C.MatrixAttributeFromColsData b g
def NumberFieldPrimeCondition : Prop := ∀ D R, mvPowerSeries_3 D R → Top.CastAddCondition D → ∃ c ≤ F R, ∃ n ≤ F R, evalGtSubgroupZMod S D c n

def TrdegOverCondition_2 {D : Dt} (p E : ℕ) (γ : ℕ → FlipCondition D.n ℤ) (w : ℕ → memPts D.n) (δ : FlipCondition D.n ℚ) : Prop :=
  (∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, MvPolynomialIsHomogeneousCondition_2 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ ∃ E', SubgroupZModCondition.TrdegOverCondition_2 p E' γ w δ
section
variable (D : Dt) (r₀ : ℕ) [Fact r₀.Prime]
def IsAlgebraicSubringCondition_3 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, ToMonoidHomUnderTheory.affineHeightIdeal v → subringInProof_5 D r₀ y → expSym r₀ (γ r₀) 1 → c' < p →
  v.σ ζ = ζ → ValuationCondition (S.C D) v y → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ SubgroupZModCondition.natDegreeBound c p ∧ TrdegOverCondition_2 p (p ^ c') γ w δ
def SubringSubalgebraCondition_8 (c c' : ℕ) : Prop := 0 < c ∧ ∀ y k η U (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), subringInProof_5 D r₀ y → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  PadicFrobenius.GeneralPositionImpl D U t y → D.MatrixSubmoduleCondition U B → (∀ i, |t i| ≤ B) →
  let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p) γ, ToMonoidHomUnderTheory.affineHeightIdeal v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → expSym r₀ (γ r₀) 1 → CoeffEvalCondition r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, SubmoduleParSubalgebraMatrixBindData (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ SubgroupZModCondition.natDegreeBound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧ ReplaceNormAddLeOfLeTheory.Sub c' p E U t y x γ w 𝔱
end
def PrimeTopCondition : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], mvPowerSeries_3 D R → Top.CastAddCondition D → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, ∃ ζ, IsAlgebraicSubringCondition (F R) ζ ∧ IsAlgebraicSubringCondition_3 S D r₀ c c' ζ
def BoxSubmoduleCondition : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], mvPowerSeries_3 D R → Top.CastAddCondition D → Lie.SubmoduleColIdentityCondition D.L → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, SubringSubalgebraCondition_8 S D r₀ c c'
structure subalgebraInProof (D : Dt) (U₀ : CoeffConstantZeroCondition D.n) (R : ℕ) : Prop where
  selImpl : Top.SubmoduleForAllDataCondition D U₀
  sz : ValInvImpTheory.TotalDegreeCondition D R
  minpolyIdentity : (S.C D).r 3 ≤ R ∧ IsAlgebraicSubringCondition R ((S.C D).ζ 3)
  hasDerivAtEqEta : ∃ c ≤ R, ∃ n ≤ R, evalGtSubgroupZMod S D c n
  prodEqZero : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → subringInProof_5 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, IsAlgebraicSubringCondition R ζ ∧ IsAlgebraicSubringCondition_3 S D r₀ c c' ζ) ∧ (InvariantKernel.PlaceValuationIdentityCondition D → ∃ c, ∃ c' ≤ R, SubringSubalgebraCondition_8 S D r₀ c c')
def SubalgebraCondition_13 : Prop := ∀ D U₀ R, ComplexityBounds.SubmoduleForAllDataCondition R D U₀ → subalgebraInProof S D U₀ (F R)

def subalgebraInProof_28 := UniformBoundsGeneralPosition_2 F fun D => valuationLePow fun h : SpecialClosureComplexity.subalgebraInProof_28 ∧ InvariantKernel.PlaceValuationIdentityCondition D => h.1 D h.2
def PlaceGenusCondition := UniformBoundsGeneralPosition_2 F fun D => valuationLePow fun h : SpecialClosureComplexity.PlaceGenusCondition S ∧ InvariantKernel.PlaceValuationIdentityCondition D => h.1 D h.2
def subalgebraInProof_25 := DerivationSubringCondition F (AbsEqNatAbsIterateSuccApplyTheory.subalgebraInProof_47 S)
def UniformCmpCondition : Prop := ∀ D R, mvPowerSeries_3 D R → AbsEqNatAbsIterateSuccApplyTheory.SubalgebraCardCondition S D (F R)
def SubmoduleSubringCondition : Prop := ∀ D R, mvPowerSeries_3 D R → H.CanonicalHeightsCondition_2 (F R) (S.C D)
def SubalgebraCondition_12 : Prop := ∀ D R, mvPowerSeries_3 D R → H.subalgebraInProof S D (F R)
end PureShimuraBounds.X
