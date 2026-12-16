module
public import P.SmallPlaneModels.AdmissibleFamilies.FinitePlaceLeOne
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsValue
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.AdmissibleFamilies.InlConditionLamCondition
public import P.SmallPlaneModels.AdmissibleFamilies.IntegrableEqExp
public import P.SmallPlaneModels.AdmissibleFamilies.ValueIdentity

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

theorem LamLogCardBoundAdmissibleData.finitePlaceLeValue (V : LamLogCardBoundAdmissibleData hT s d Ω) {b : CoreBranchComputableGtBranchData s V.SubringCarrier}
    (hb : ∀ o, (V.C o).SpecCommRingCatCondition (V.f o) (b.toFunAdditive (V.valueImpl o))) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : ModelMvPolynomialDualIsHomogeneous V.SubringCarrier, ∀ o, (P.toFunAdditive (V.valueImpl o)).LeadingDenominatorCondition (b.toFunAdditive (V.valueImpl o)) A B s.reductionInProof ∧
      ∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.valueImpl o b.U) ≤ 1 →
        ∀ z ∈ (P.toFunAdditive (V.valueImpl o)).cardLeN (b.toFunAdditive (V.valueImpl o)) A s.reductionInProof, FinitePlace.mk l z ≤ 1 := by
  have key : ∀ o, CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof) ((V.C o).polynomialCoeff A B) ∧
      IsCoprime ((V.C o).polynomialCoeff A B) ((V.C o).metricStrictBound A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).pairInProof_6 (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.existsValue A B (fun o => (key o).1) (fun o => (key o).2)
  refine ⟨P, fun o => ⟨PairHeightOneSpectrumRangeLaData.NumDenNEqReductionData.fieldIdentityChart (hP o) (hb o) (key o).1, fun l hl hp hU z hz => ?_⟩⟩
  have hf : ∀ i, V.f o i ∈ (V.X o).iffLinearIndependentSubmodule l hl i.1.1 := fun i => by
    rw [← (V.C o).matrixCardIdentity_2 (V.admissible o) hl hT]
    exact FrameFrameHeightOneSpectrumTrivData.tailGtIff.1 ((V.reduced o i.1).mem i.2) l
  have hcan : (V.C o).NumDenNEqReductionData ((V.C o).pair l).1 ((V.C o).pair l).2 (P.toFunAdditive (V.valueImpl o)) := by
    rw [hp]
    exact hP o
  have hle := PairHeightOneSpectrumRangeLaData.NumDenNEqReductionData.finitePlaceLeOne (V.admissible o) hl hcan (hb o) hf hU
  rw [hp] at hle
  exact hle z hz

end Arithmetic.CurveReduction
