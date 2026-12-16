module
public import P.SmallPlaneModels.ChartEquations.AlgebraMapValue

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

theorem LamLogCardBoundAdmissibleData.computableGtIdentity_2 (hs : s.LinearIndependentCondition) (V : LamLogCardBoundAdmissibleData hT s d Ω) {U hSizeLeN q computableGt_4 : V.SubringCarrier}
    (hU : U * hSizeLeN = 1) (hq : q * computableGt_4 = 1) :
    ∃ b : CoreBranchComputableGtBranchData s V.SubringCarrier, b.U = U ∧ b.hSizeLeN = hSizeLeN ∧ b.q = q ∧ b.computableGt_4 = computableGt_4 ∧
      ∀ o, (V.C o).SpecCommRingCatCondition (V.f o) (b.toFunAdditive (V.valueImpl o)) := by
  classical
  obtain ⟨x, y, KInProof, t, W, polynomialPadicAlgCl_2, redInProof_16, frInProof_2, hG, hπ, hvalImpl, ht0Impl, hsizeInProof_2, hWcImpl, hUNotMemRange⟩ := V.coreEqValue hs
  let b₀ : CoreBranchComputableGtBranchData s V.SubringCarrier := ⟨x, y, KInProof, U, hSizeLeN, q, computableGt_4, 0, 0, 0, 0⟩
  choose Uc D hD hUc using V.valueDvdDerivative b₀ hG hπ redInProof_16
  choose l hl using fun η => subringInProof_31.existsSubringNatDegree (D η) (hD η)
  have key : ∀ η, b₀.kerEqIdeal (s.opensInProof_2 η) ∣
      (Polynomial.C (Polynomial.C (b₀.finrankExp_2 η)) * b₀.inlDerivative η * Uc η) *
        (derivative (b₀.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * Polynomial.C (derivative (b₀.mvPolynomialZMod η))) -
      Polynomial.C (Polynomial.C (b₀.finrankExp_2 η)) * b₀.inlDerivative η * Polynomial.C ((D η).comp (b₀.toAffinePoint_8 η)) :=
    fun η => by
      have := (hUc η).mul_left (Polynomial.C (Polynomial.C (b₀.finrankExp_2 η)) * b₀.inlDerivative η)
      convert this using 1
      ring
  let b : CoreBranchComputableGtBranchData s V.SubringCarrier := ⟨x, y, KInProof, U, hSizeLeN, q, computableGt_4,
    fun η => Polynomial.C (Polynomial.C (b₀.finrankExp_2 η)) * b₀.inlDerivative η * Uc η, D, l, fun η => (D η).natDegree⟩
  have hcert : b.LeadingDenominatorCondition := ⟨polynomialPadicAlgCl_2, redInProof_16, frInProof_2, hU, hq, hl, key⟩
  refine ⟨b, rfl, rfl, rfl, rfl, fun o => ⟨hcert.map (V.valueImpl o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨t o, ht0Impl o, fun c c' j => ?_⟩⟩⟩
  · exact (CoreBranchComputableGtBranchData.mapRingHomIdentity _ _ c).trans (hG c o)
  · exact (DPosEtaTopIrredData.polynomialMapAddGt _ _).trans (hπ o)
  · exact funext fun i => hvalImpl o i
  · have h := hUNotMemRange o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.hBasisIdentity, hsizeInProof_2] at h
    rw [CoreBranchComputableGtBranchData.mapRingHomIdentity_5]
    exact h
  · have h := hUNotMemRange o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.indepFunGt.ne c' j l hl
    rw [s.σ.hEqInProof_3, hWcImpl] at h
    rw [CoreBranchComputableGtBranchData.mapRingHomIdentity_5]
    exact h

end Arithmetic.CurveReduction
