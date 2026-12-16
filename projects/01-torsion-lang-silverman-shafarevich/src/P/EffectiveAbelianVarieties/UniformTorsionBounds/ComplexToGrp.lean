import P.EffectiveAbelianVarieties.UniformTorsionBounds.ToGrpOfAdd2
import P.EffectiveAbelianVarieties.RiemannForms.TorsionCondition

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open ExplicitAbelianVarieties (AlgebraicNumbersChartOpensComplex ComplexCarrier AllDataCondition)
open SiegelModularVarieties.MumfordTateBounds (snocLast)

variable {K : Ground}
abbrev avImpl (A : AbelianVariety K) : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K := ⟨A.X, A.grp, A.proper, A.integral⟩
def overSpec (s : DualCondition K) : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, m⟩⟩
variable {A B : AbelianVariety K} {g g' : ℕ}
def Real (e : Algebraic →+* ℂ) (Φ : frameInProof A g) : Prop := ∃ F : AlgebraicNumbersChartOpensComplex (avImpl A) e g, Φ.L.j = F.complex ∧
  (∀ s, (Φ.L.ρ s).map Subtype.val = F.law (overSpec s)) ∧
    ∀ (n : ℕ+) (m : ComplexCarrier g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom
def subringInProof_28 {e : Algebraic →+* ℂ} (F : AlgebraicNumbersChartOpensComplex (avImpl A) e g) (F' : AlgebraicNumbersChartOpensComplex (avImpl B) e g')
    (φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl A) →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus (avImpl B)) (a : Matrix (ComplexCarrier g') (ComplexCarrier g) ℤ) : Prop :=
  ∀ P (x : ComplexCarrier g → ℝ), GaloisIsCommMonObjOfIsProperOfTheory.Pt.map (avImpl A) e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
    GaloisIsCommMonObjOfIsProperOfTheory.Pt.map (avImpl B) e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((adjoinEqA ℝ a *ᵥ x) i : ℂ))

def MatrixIsHomogeneousCondition : Prop := elimInr fun A _ => ∀ e, ∃ Φ : frameInProof A A.dimension, Real e Φ
def MvPolynomialTotalDegreeCondition_3 : Prop := ∀ (K : Ground) [NumberField K], ∃ χ, ∀ (A : AbelianVariety K) e g (Φ : frameInProof A g), Real e Φ → addSubmonoidInProof χ Φ.L
def CardCondition_2 : Prop := elimInr fun A B => ∀ e g g' (F : AlgebraicNumbersChartOpensComplex (avImpl A) e g) (F' : AlgebraicNumbersChartOpensComplex (avImpl B) e g'),
  (∀ a, adjoinEqA ℝ a * F.complex = F'.complex * adjoinEqA ℝ a → ∃ φ, AllDataCondition φ ∧ subringInProof_28 F F' φ a) ∧
    ∀ φ, AllDataCondition φ → ∃ a, adjoinEqA ℝ a * F.complex = F'.complex * adjoinEqA ℝ a ∧ subringInProof_28 F F' φ a
def ValuationSubringIdealCondition_5 : Prop := elimInr fun A B => ∀ e g g' (Φ : frameInProof A g) (Φ' : frameInProof B g'), Real e Φ → Real e Φ' → SubSubmoduleCondition Φ.L Φ'.L
def ElimInrFrameCondition_6 : Prop := elimInr fun A B => ∀ e g g' (Φ : frameInProof A g) (Φ' : frameInProof B g'), Real e Φ → Real e Φ' →
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)
def ElimInrFrameCondition_4 : Prop := elimInr fun A B => ∀ e g g' (Φ : frameInProof A g) (Φ' : frameInProof B g') u u', Real e Φ → Real e Φ' → LimitsPullbackCondition u → LimitsPullbackCondition u' →
  Dual (Φ.up u) (Φ'.up u') (Hom Φ.L Φ'.L ⊥)
def ElimInrFrameCondition_8 : Prop := elimInr fun {K} _ A _ => ∀ e g (Φ : frameInProof A g) R, Real e Φ → SiegelOptimalBounds.ContainsSpecialLinearImpl R → g ≤ R → ∃ k : snocLast,
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ SiegelOptimalBounds.E 1 R * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
    ∀ k', k ≤ k' → ∀ r : subgroupRingAut k' →* DualCondition K, MeasureSubgroupEquivCondition e r → intermediateFieldMatrix k' (Φ.L.comapSubmodule r)
def AnalyticOnNhdMapsToCondition : Prop := elimInr fun {K} _ A _ => ∀ σ, (∃ e : Algebraic →+* ℂ, e.comp (algebraMap K _) = σ) ∧ (∃ Λ, A.IsPeriodLattice σ Λ) ∧
  ∀ e g (Φ : frameInProof A g) Λ, Real e Φ → A.IsPeriodLattice (e.comp (algebraMap K _)) Λ → ∃ P, IsPeriodBasis Λ P Φ.L.j

end TorsionPoints
