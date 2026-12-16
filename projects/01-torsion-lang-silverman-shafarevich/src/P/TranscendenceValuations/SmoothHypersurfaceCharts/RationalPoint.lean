import P.TranscendenceValuations.DualDerivationBases.PosLogLogHeight
import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65
open IntermediateField FunctionFieldHeights UniformBounds GT Set
def AlgebraicIndependentAdjoinCondition_2 : Prop := CharZeroCondition_5 fun k Ω _ _ _ => ∀ q (t : Fin q → Ω) C, AlgebraicIndependent k t → ∀ c ∈ adjoin k (range t),
  (∀ i, ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (s : Ω →+* E), Transcendental F (s (t i)) ∧ FiniteDimensional F⟮s (t i)⟯ E ∧
    (∀ a ∈ adjoin k (t '' {i}ᶜ), s a ∈ range (algebraMap F E)) ∧ asIdealEqP F (s c) ≤ C) →
  ∃ A B : MvPolynomial (Fin q) k, A.totalDegree ≤ q * C ∧ B.totalDegree ≤ q * C ∧ c = MvPolynomial.aeval t A / MvPolynomial.aeval t B
def RationalPointInProof {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (U : Submodule k Ω) (w : Ω) : Prop := ∃ a ∈ U, ∃ b ∈ U, w = a / b
def IsAlgClosedMvPolynomialCondition : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IntermediateFieldCharZeroCondition k Ω → GeneralType Ω R → ∀ Y : Finset R, ∃ (G : Finset R) (U : Submodule k Ω), U.FG ∧
  ∀ p : R → Ω, Pt Ω G p → ∀ y ∈ Y, RationalPointInProof U (p y)
def SubalgebraCondition_3 : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (Y : Finset R) (U : Submodule k Ω) (p : Finset R → R → Ω), adjoin Ω (Y : Set R) = ⊤ → U.FG →
  (∀ G, Pt Ω G (p G) ∧ ∀ y ∈ Y, RationalPointInProof U (p G y)) → ∃ (T L : Type) (_ : Field T) (_ : Field L) (_ : Algebra k T) (_ : Algebra Ω L) (_ : Algebra k L) (_ : IsScalarTower k Ω L)
    (j : T →ₐ[k] L) (α : R →ₐ[Ω] L), IntermediateFieldCharZeroCondition k T ∧ LeadInlCarrier Ω j ∧ ∀ a, α a ∈ range j → ∃ G, p G a ∈ range (algebraMap k Ω)
def GenNeBotCondition : Prop := BGtPrimePrimeSetoidData fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → IntermediateFieldCharZeroCondition k Ω → GeneralType Ω R → ∀ K K' : IntermediateField k R, K.FG → K'.FG →
  LeadInlCarrier Ω K.val → LeadInlCarrier Ω K'.val → K = K'
def SzpiroDistIdentityCondition : Prop := MatrixLogAddSubgroupCondition → GeneralTypeIsAlgebraicCondition → SubringContainsSpecialLinear_2 → IsAlgClosedCharZeroCondition_4 → IsAlgClosedMvPolynomialCondition → SubalgebraCondition_3 → GenNeBotCondition → NumberFieldIsGeneralTypeCondition
theorem szpiro_2 (vEqZero : MatrixIsHomogeneousCondition) (sub : GeneralTypeIsAlgebraicCondition) (evalEqSum : MatrixLogAddSubgroupCondition) (totalDegreeIffEval : SubringContainsSpecialLinear_2) (evalEqZero_3 : ElimAlgebraMapCondition) (distIdentity_6 : IsAlgClosedCharZeroCondition_4) (htbImpl : IsAlgebraicAdjoinCondition_3) (vj : LogCountCondition) (hy : GenusCountCondition) (adjoinInProof_15 : UnivGeneralTypeCondition) (gen : SubfieldSubringCondition) (logHeightBound : IsAlgClosedMvPolynomialCondition) (natInProof : SubalgebraCondition_3) (zModIdentity_9 : GenNeBotCondition)
    (a : HyperbolicSubmoduleCondition) (u : MatrixAnalyticOnNhdCondition) (c : AddSubmonoidProjCondition) (b : SzpiroDistIdentityCondition) : QuantitativeImpl :=
  ⟨(a htbImpl).1 vj, (a htbImpl).2 hy, u sub evalEqZero_3 adjoinInProof_15 hy, c vEqZero ((a htbImpl).1 vj), b evalEqSum sub totalDegreeIffEval distIdentity_6 logHeightBound natInProof zModIdentity_9, gen, fun Ω R ι _ _ _ _ _ _ x => adjoinInProof_15 Ω R ι x⟩
end submoduleInProof_65
