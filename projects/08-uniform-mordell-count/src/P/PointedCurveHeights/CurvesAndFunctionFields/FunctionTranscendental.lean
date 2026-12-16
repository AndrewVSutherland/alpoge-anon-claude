import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace functionTranscendental

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem detDistinct {P : ValuationSubring K} {x : K} (h : x ∉ P) : x⁻¹ ∈ P :=
  (P.mem_or_inv_mem x).resolve_left h

theorem intermediateFieldSubsetE {s : Set K} (P : ValuationSubring K) (hP : Over F P) (hs : s ⊆ P) :
    (Algebra.adjoin F s : Set K) ⊆ P := by
  let B : Subalgebra F K := { P.toSubring with algebraMap_mem' := hP }
  exact Algebra.adjoin_le (S := B) hs

theorem mulMembership_55 (aevalSubalgebraCoe_2 : SubringIsDedekindDomainCondition) (hPa : ClsPrimesCondition) (D : Subalgebra F K) (hD : SubalgebraFiniteTypeFiniteTypeQuot D)
    (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K) (hc : c ≠ 0)
    (hS : ∀ P ∈ S, (D : Set K) ⊆ P) (ha : ∀ P ∈ S, a P ∈ P) (hc' : ∀ P ∈ S, c⁻¹ ∈ P) :
    ∃ f ∈ D, ∀ P ∈ S, c * (f - a P) ∈ P := by
  have : IsDedekindDomain D.toSubring := hD.isDedekindDomainInProof
  have : IsFractionRing D.toSubring K := hD.fraction
  obtain ⟨f, hf₁, hf₂⟩ := hPa K D.toSubring inferInstance inferInstance S a c hS
  refine ⟨f, ?_, hf₁⟩
  have hmem := (aevalSubalgebraCoe_2 K D.toSubring inferInstance inferInstance).1 D.toSubring le_rfl f
    (fun W hW => by
      by_cases h : W ∈ S
      · have e : f = c⁻¹ * (c * (f - a W)) + a W := by field_simp; ring
        rw [e]
        exact add_mem (mul_mem (hc' W h) (hf₁ W h)) (ha W h)
      · exact hf₂ W h hW)
  exact hmem

end functionTranscendental

theorem functionTranscendental : GenerateFilterConditionCondition_2 := by
  classical
  intro aevalSubalgebraCoe_3 hPl aevalSubalgebraCoe_2 hPa hCA M Γ Q A ψ hA hψ
  have valuationAlgebraMap_6 : TranscendentalFiniteDimensional M.F M.K := M.function.1
  have injectiveInProof_268 : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  have finsuppSingle_54 : ψ ≠ 0 := by
    rintro rfl
    exact hψ (isAlgebraic_zero)
  obtain ⟨hcov, hsub, -, -, -⟩ := aevalSubalgebraCoe_3 M.F M.K valuationAlgebraMap_6 ψ⁻¹ injectiveInProof_268
  have hfin := (hPl M.F M.K valuationAlgebraMap_6).1 ψ
  constructor
  · intro b hb
    obtain ⟨ch, hch, hle, -⟩ := hA.chartImpl
    obtain ⟨hD, -, dvdTrans_3⟩ := hCA M ch hch
    have hfin' : {P : ValuationSubring M.K | Over M.F P ∧ (A : Set M.K) ⊆ P ∧ ψ ∉ P}.Finite :=
      hfin.subset fun P h => ⟨h.1, h.2.2⟩
    obtain ⟨f, hfDImpl, hf⟩ := functionTranscendental.mulMembership_55 aevalSubalgebraCoe_2 hPa _ hD hfin'.toFinset (fun _ => b) ψ finsuppSingle_54
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact functionTranscendental.intermediateFieldSubsetE P hP.1 fun x hx => hP.2.1 (hle hx))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (functionTranscendental.detDistinct hP.2.2) hb)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact functionTranscendental.detDistinct hP.2.2)
    obtain ⟨a', ha', hfaImpl⟩ := (dvdTrans_3 f).1 hfDImpl
    refine ⟨a', ha', a' • f, hle hfaImpl, fun P hP setInProof_2 hAlgebraMapEqPolynomial => ?_⟩
    have errInProof_14 : P ∈ hfin'.toFinset := (Set.Finite.mem_toFinset _).2 ⟨hP, setInProof_2, hAlgebraMapEqPolynomial⟩
    have hc : algebraMap M.O M.K a' ∈ P := by
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
      exact hP _
    have e : ψ * (a' • b - a' • f) = -(algebraMap M.O M.K a') * (ψ * (f - b)) := by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (neg_mem hc) (hf P errInProof_14)
  · intro a c y hc hca
    let ap : ValuationSubring M.K → M.K := fun P =>
      if (A : Set M.K) ⊆ P then a else algebraMap M.F M.K y
    have hu0 : algebraMap M.F M.K (algebraMap M.O M.F c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap M.F M.K).injective,
        map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)]
      exact hc
    obtain ⟨b, hEMembership, hb⟩ := functionTranscendental.mulMembership_55 aevalSubalgebraCoe_2 hPa _ hcov.1 hfin.toFinset ap ψ finsuppSingle_54
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact (hsub P hP.1).2 (functionTranscendental.detDistinct hP.2))
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        simp only [ap]
        split_ifs with setInProof_2
        · have e : a = (algebraMap M.F M.K (algebraMap M.O M.F c))⁻¹ * (c • a) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              inv_mul_cancel₀ hu0, one_mul]
          rw [e, ← map_inv₀]
          exact mul_mem (hP.1 _) (setInProof_2 hca)
        · exact hP.1 y)
      (fun P hP => by
        rw [Set.Finite.mem_toFinset] at hP
        exact functionTranscendental.detDistinct hP.2)
    refine ⟨b, hEMembership, fun P hP setInProof_2 hAlgebraMapEqPolynomial => ?_, fun P hP setInProof_2 hAlgebraMapEqPolynomial => ?_⟩
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, hAlgebraMapEqPolynomial⟩)
      simpa [ap, setInProof_2] using h
    · have h := hb P ((Set.Finite.mem_toFinset _).2 ⟨hP, hAlgebraMapEqPolynomial⟩)
      simpa [ap, setInProof_2] using h

end Arithmetic.SmoothCurve
