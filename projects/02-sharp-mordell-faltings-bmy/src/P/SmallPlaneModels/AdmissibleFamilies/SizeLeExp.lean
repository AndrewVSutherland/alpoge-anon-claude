module
public import P.SmallPlaneModels.AdmissibleFamilies.MulLtSize
public import P.SmallPlaneModels.AdmissibleFamilies.CNePolynomial

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

theorem LamLogCardBoundAdmissibleData.sizeLeExp (overInProof_24 : IdealMvPolynomialCondition_17) (hs : s.LinearIndependentCondition) (V : LamLogCardBoundAdmissibleData hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩ := by
  classical
  obtain ⟨R, A, ρ₁, hSizeLePow, hscImpl⟩ := V.sizeGt_2 hδ
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | ⟨⟨finiteIndexInProof_14⟩⟩
  · exact ⟨1, one_pos, fun o => isEmptyElim o⟩
  have root : Fin s.β.r := ⟨0, by have := (V.C finiteIndexInProof_14).two_le; omega⟩
  have elimSym_2 : ∀ o, ((V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o))) →
      ∃ (τ : ArithmeticCarrierCarrier_2 s R) (hτ : τ.ContinuousOnClosedBallCondition root),
        Nonempty ((V.C o).LamHeightOneSpectrumInfinitePlace (τ.cNePolynomial A root hτ) (V.lam o) (δ * V.J o)) := by
    rintro o ⟨hs, a, ha⟩
    obtain ⟨U, q, h⟩ := hscImpl o hs
    exact h.existsRootLam hT ha.le root
  choose τ hτ hF using elimSym_2
  let σ : Ω → Option (ArithmeticCarrierCarrier_2 s R) := fun o =>
    if h : (V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) then some (τ o h) else none
  refine existsOfFiniteMvPolynomial σ
    (P := fun ρ o => (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩) ?_ ?_
  · intro ρ ρ' o _ hle hP hs
    exact hP (hs.trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (V.logBound_2 o))))
  rintro (_ | t)
  · refine ⟨ρ₁, hSizeLePow, fun o ho hs a => ?_⟩
    by_contra hlt
    have hb : (V.X o).size ≤ ρ₁ * V.J o ∧
        ∃ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) :=
      ⟨hs, a, not_le.1 hlt⟩
    simp [σ, hb] at ho
  by_cases ht : t.ContinuousOnClosedBallCondition root
  swap
  · refine ⟨1, one_pos, fun o ho => ?_⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    cases Option.some_inj.1 ho
    exact absurd (hτ o hb) ht
  have key : ∀ o : {o // σ o = some t},
      Nonempty ((V.C o.1).LamHeightOneSpectrumInfinitePlace (t.cNePolynomial A root ht) (V.lam o.1) (δ * V.J o.1)) := by
    rintro ⟨o, ho⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    obtain rfl := Option.some_inj.1 ho
    exact hF o hb
  obtain ⟨ρ, hρ, hlt⟩ := (V.comapSubmodule (Subtype.val : {o // σ o = some t} → Ω)).mulLtSize overInProof_24 hs
    (t.cNePolynomial A root ht) rfl (fun _ => rfl) hδ fun o => Classical.choice (key o)
  exact ⟨ρ, hρ, fun o ho hs => absurd hs (not_le.2 (hlt ⟨o, ho⟩))⟩

end Arithmetic.CurveReduction
