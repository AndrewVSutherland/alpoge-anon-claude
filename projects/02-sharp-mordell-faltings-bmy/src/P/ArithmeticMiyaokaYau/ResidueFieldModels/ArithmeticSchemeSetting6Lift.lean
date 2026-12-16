import P.ArithmeticMiyaokaYau.SmoothCurveCharts.IntegralField
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsAlgClosedLift
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ToFunToRingEquiv
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ClosedCondition3
import P.ArithmeticMiyaokaYau.ResidueFieldModels.Invariant
import P.ArithmeticMiyaokaYau.ResidueFieldModels.ArithmeticScheme
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (CoeffEvalCondition)
open scoped ENNReal NNReal
open DynamicalSetting FunctionFieldCurves
namespace arithmeticSchemeSetting_6
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] {d : Derivation E K K} {t : K}
theorem lift (k : SchemeBranchSmoothCurveIntegralData) (hK : IsFunctionFieldImpl E K) (d1 : d t = 1) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra E AlgebraicClosureCarrier)
    (_ : Algebra K Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : Algebra E Ω) (_ : IsScalarTower E K Ω) (_ : IsScalarTower E AlgebraicClosureCarrier Ω)
    (_ : IrreducibleSubmoduleCondition AlgebraicClosureCarrier Ω) (X : Frame AlgebraicClosureCarrier Ω), IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (algebraMap K Ω)) = ⊤ ∧
      X.x ∈ Set.range (algebraMap K Ω) ∧ ∀ a, X.D (algebraMap K Ω a) = algebraMap K Ω (d a) := by
  obtain ⟨Ω, i1Impl, i2Impl, _, i3Impl, i4Impl, _, powBoundInProof_12, _, powDivisibility, mulLePow_6, _, _, addBound_23, X, -, -, hadj, hx, hD, -⟩ :=
    Scheme.isAlgClosedLift k.aevalEqAlgebraMap k.toCMFieldPropertiesCentreSmoothCurve E E K K (RingHom.id K) t d d hK hK (fun _ => rfl) (by simp) d1 d1
  exact ⟨Ω, i1Impl, i2Impl, i4Impl, i3Impl, powBoundInProof_12, powDivisibility, mulLePow_6, addBound_23, X, hadj, ⟨t, hx.symm⟩, hD⟩
theorem mulEqMaximalIdeal (k : SchemeBranchSmoothCurveIntegralData) (hK : IsFunctionFieldImpl E K) (d1 : d t = 1) :
    (∀ m, ∃ (n : ℕ) (s : Fin n → K), BijectiveOfRealCondition d m s) ∧ ∀ (g : ℕ) (s : Fin g → K), BijectiveOfRealCondition d 1 s → 2 ≤ g →
      ∀ m ≥ 2, ∃ e : Fin ((2 * m - 1) * (g - 1)) → K, BijectiveOfRealCondition d m e := by
  obtain ⟨Ω, _, _, _, _, _, _, _, _, X, hadj, hx, hD⟩ := lift k hK d1
  have hG := Scheme.closedCondition_3 k.toCMFieldPropertiesCentreSmoothCurve
  have hR := Scheme.closedCondition_4 k.aevalEqAlgebraMap k.toCMFieldPropertiesCentreSmoothCurve
  have hind := (hG E K hK Ω X d hadj hx hD).2.2
  have hB := Scheme.closedCondition_9 k.aevalEqAlgebraMap hG hR E K hK Ω X d hadj hx hD
  refine ⟨fun w => ?_, fun g s hs hg m hm => ?_⟩
  · let S : Submodule E K := ((X.R w 0).restrictScalars E).comap (IsScalarTower.toAlgHom E K Ω).toLinearMap
    have hS : ∀ φ, CoeffEvalCondition d w φ ↔ φ ∈ S := hR E K hK Ω X d hadj hx hD w
    have : FiniteDimensional AlgebraicClosureCarrier (X.R w 0) := k.aevalEqAlgebraMap.ratFunc_5 AlgebraicClosureCarrier Ω _
    have hfin : FiniteDimensional E S := by
      by_contra hinf
      obtain ⟨e, he⟩ := exists_linearIndependent_of_le_rank (R := E) (M := S) (n := finrank AlgebraicClosureCarrier (X.R w 0) + 1)
        ((Cardinal.natCast_lt_aleph0).le.trans (not_lt.1 fun h => hinf (Module.rank_lt_aleph0_iff.1 h)))
      have hi := hind _ _ (he.map' S.subtype S.ker_subtype)
      have hvImpl : LinearIndependent AlgebraicClosureCarrier fun i => (⟨algebraMap K Ω (e i), (e i).2⟩ : X.R w 0) :=
        LinearIndependent.of_comp (X.R w 0).subtype hi
      simpa using hvImpl.fintype_card_le_finrank
    let b := Module.finBasis E S
    refine ⟨_, S.subtype ∘ b, b.linearIndependent.map' S.subtype S.ker_subtype, fun φ => ?_⟩
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top, hS]
  · have hsetImpl : {φ | CoeffEvalCondition d 1 φ} = (Submodule.span E (Set.range s) : Set K) := Set.ext hs.2
    have h1 := (hB 1).1
    rw [Nat.cast_one] at h1
    obtain rfl : g = genusImpl AlgebraicClosureCarrier Ω := by
      rw [← (hB 1).2.1, h1, hsetImpl, Scheme.arithmeticScheme.submoduleIdentity_11, ← Set.range_comp, finrank_span_eq_card (hind _ s hs.1),
        Fintype.card_fin]
    exact (hB m).2.2 hm hg
end arithmeticSchemeSetting_6
theorem arithmeticSchemeSetting_6 : BoundedDegreeMvPolynomialCondition := fun k _ _ _ _ _ _ hK _ _ m _ d1 _ _ => (arithmeticSchemeSetting_6.mulEqMaximalIdeal k hK d1).1 m
end Arithmetic.Parshin.SchemeSetting
