module
public import P.VarietiesOverNumberFields.ProjBasicOpens.ProjectiveSpectrumExistsFinTwo
public import P.VarietiesOverNumberFields.RegularFunctions.AbcStatementPairConditionCondition
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module SchemeToBaseSpecToBaseData

section

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

def AbcStatementCondition_2 : Prop := NumberFieldIdealSheafDataCondition_2 → AbcStatement.SharpInequalityAtCondition

def PolynomialAlgebraMapCondition : Prop :=
  ∀ b : Fin 2, ∃ e : Γ(schemeInProof_2, opensInProof_2 b) ≃+* Polynomial ℚ,
    ∀ (x : schemeInProof_2) (hx : x ∈ opensInProof_2 b),
      algebraMap _ schemeInProof_2.functionField
          (schemeInProof_2.presheaf.germ (opensInProof_2 b) x hx (e.symm Polynomial.X)) =
        functionFieldInProof_5 (b + 1) / functionFieldInProof_5 b

def IsRegularLocalRingPresheafCondition : Prop :=
  ∀ y : schemeInProof_2, IsRegularLocalRing (schemeInProof_2.presheaf.stalk y)

def ArithmeticSchemeSettingCondition_6 : Prop := PolynomialAlgebraMapCondition → IsRegularLocalRingPresheafCondition

def FromSpecPrimeSpectrumCondition : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(schemeInProof_2, opensInProof_2 b),
    (affineOpensInProof b).2.fromSpec ⁻¹' (topologicalSpaceCloseds : Set schemeInProof_2) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : schemeInProof_2) (hx : x ∈ opensInProof_2 b),
        algebraMap _ schemeInProof_2.functionField
            (schemeInProof_2.presheaf.germ (opensInProof_2 b) x hx h) =
          aevalCoord b

def ArithmeticSchemeSettingCondition_13 : Prop := PolynomialAlgebraMapCondition → FromSpecPrimeSpectrumCondition

def IdealIdealCondition : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(schemeInProof_2, opensInProof_2 b),
    idealSheafData_2.ideal (affineOpensInProof b) = Ideal.span {h} ∧
      ∀ (x : schemeInProof_2) (hx : x ∈ opensInProof_2 b),
        algebraMap _ schemeInProof_2.functionField
            (schemeInProof_2.presheaf.germ (opensInProof_2 b) x hx h) =
          aevalCoord b

def ArithmeticSchemeSettingCondition_5 : Prop := FromSpecPrimeSpectrumCondition → IdealIdealCondition

def AffineOpensIsRegularParameter : Prop :=
  ∀ y : schemeInProof_2, ∃ (U : schemeInProof_2.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(schemeInProof_2, U.1)) (J : Finset (Fin n)),
    IsRegularParameterSystem (schemeInProof_2.presheaf.stalk y) n
        (fun i => schemeInProof_2.presheaf.germ U.1 y hy (f i)) ∧
      idealSheafData_2.ideal U = Ideal.span {∏ i ∈ J, f i}

def ArithmeticSchemeSettingCondition_14 : Prop :=
  PolynomialAlgebraMapCondition → IdealIdealCondition → AffineOpensIsRegularParameter

def DimCondition_6 : Prop :=
  IdealIdealCondition →
    ∀ i, toBaseDim.ChartAffineOpensCondition idealSheafData_2 0 (dimInProof_11 i)

def MvPolynomialCondition_38 : Prop :=
  toBaseDim.AevalIdentityMatrixDependent idealSheafData_2 mvPolynomialInProof_163

def ArithmeticSchemeSettingCondition_10 : Prop :=
  IdealIdealCondition → MvPolynomialCondition_38

def NumberFieldAbcStatementCondition_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (x : F), x ≠ 0 → x ≠ 1 →
    toBaseDim.heightOneSpectrumLog idealSheafData_2 ![1, x] ≤ AbcStatement.logarithmicRadical x

def ArithmeticSchemeSettingCondition_12 : Prop := MvPolynomialCondition_38 → NumberFieldAbcStatementCondition_7

def NumberFieldPointCondition_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    ∃ (P : toBaseDim.PointImpl (IntermediateField.adjoin ℚ {x}))
      (s : toBaseDim.X.presheaf.stalk P.pt),
      algebraMap _ toBaseDim.K s = coordInProof_5 ∧
        P.iso ((toBaseDim.X.residue P.pt).hom s) =
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def ArithmeticSchemeSettingCondition_9 : Prop := PolynomialAlgebraMapCondition → NumberFieldPointCondition_10

def PointPresheafCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] (P : toBaseDim.PointImpl F)
    (s : toBaseDim.X.presheaf.stalk P.pt) (x : F),
    algebraMap _ toBaseDim.K s = coordInProof_5 →
    P.iso ((toBaseDim.X.residue P.pt).hom s) = x →
    PresheafStalkCondition P toBaseDim.coord ![1, x] ∧ PresheafStalkCondition P dimInProof_11 ![1, x]

def PointPresheafCondition : Prop :=
  IdealIdealCondition →
    ∀ (F : Type) [Field F] [Algebra ℚ F] (P : toBaseDim.PointImpl F)
      (s : toBaseDim.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ toBaseDim.K s = coordInProof_5 →
      P.iso ((toBaseDim.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ idealSheafData_2.support

def TopologicalSpaceClosedsCondition : Prop :=
  ∀ Z : TopologicalSpace.Closeds toBaseDim.X, Z ≠ ⊤ →
    ∃ f : Polynomial ℚ, f.Monic ∧
      ∀ (F : Type) [Field F] [Algebra ℚ F] (P : toBaseDim.PointImpl F)
        (s : toBaseDim.X.presheaf.stalk P.pt),
        algebraMap _ toBaseDim.K s = coordInProof_5 → P.pt ∈ Z →
        Polynomial.aeval (P.iso ((toBaseDim.X.residue P.pt).hom s)) f = 0

def ArithmeticSchemeSettingCondition_11 : Prop := PolynomialAlgebraMapCondition → TopologicalSpaceClosedsCondition

def NumberFieldHeightCondition_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight ![1, x] = Height.logHeight₁ x

def NumberFieldAbcStatementCondition_4 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (x : L),
    x ≠ 0 → x ≠ 1 →
    AbcStatement.logarithmicRadical x + Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      AbcStatement.logarithmicRadical (algebraMap L F x) + Real.log |(discr F : ℝ)| / finrank ℚ F

end

end Arithmetic.V.SchemeSetting
