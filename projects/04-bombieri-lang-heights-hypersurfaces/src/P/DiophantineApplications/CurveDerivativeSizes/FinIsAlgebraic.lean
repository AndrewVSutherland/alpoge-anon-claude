import P.BombieriLangHeights.HeightTransferSites.NumberFieldSubalgebraCondition
import P.DiophantineApplications.PadicValuationGraphs.ValuationEvalCondition
import P.DiophantineApplications.CurveFunctionFields.CorollariesCurves
import P.DiophantineApplications.CurveFunctionFields.HspanLinearMap
import P.DiophantineApplications.CurveFunctionFields.BasisDerivation
import P.DiophantineApplications.CurveDerivativeSizes.IsAlgebraicZeroHcomapEq
import P.DiophantineApplications.CurveFunctionFields.CorollariesCurves3
import P.DiophantineApplications.CurveFunctionFields.CorollariesCurves2
import P.DiophantineApplications.PlaneModelHeights.Constants
import P.DiophantineApplications.BoundedHeightCurvePoints.MvPolynomial
import P.DiophantineApplications.CurveFunctionFields.ValuationIdentity
import P.DiophantineApplications.FunctionSizeBounds.PolynomialIdentity
import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurves

noncomputable section

namespace Arithmetic.TwoTopTheory

open Polynomial IntermediateField Module V V.EffectiveForm Corollaries.Curves

theorem corollariesCurvesArithmeticHstep : PadicValuationGraphs.BinaryPolynomialNatDegreeCondition :=
  have h := corollariesCurves_3 corollariesCurves hspanLinearMap (linearMapToSpanSingleton hspanLinearMap)
  PadicValuationGraphs.arithmeticHstep h.2 fun k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩ => by
    have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
    exact (h.1 k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem genusBound [CharZero k] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    [Algebra k L] (h : IsCurveFunctionField k K) {ι : Type} [Fintype ι] (x : ι → K) (i₀ : ι) (hx : Transcendental k (x i₀))
    (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : ι → F | Specialises x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) : 2 ≤ functionFieldGenus k K := by
  by_contra! lt
  obtain ⟨𝓑, hB, -⟩ := corollariesCurves k K h _ hx
  have := PadicValuationGraphs.arithmeticHstep.finiteDimensionalInProof_10 h _ hx
  have : CharZero k⟮x i₀⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨u, hu⟩ := Field.exists_primitive_element k⟮x i₀⟯ K
  have int : IsIntegral k⟮x i₀⟯ u := Algebra.IsIntegral.isIntegral u
  obtain ⟨G, -, deg, root⟩ := evalIdentity_32 hx int
  have hG : IsModel G (x i₀) u := ⟨hx, by rw [← adjoin_simple_adjoin_simple, hu, restrictScalars_top], root,
    deg ▸ minpoly.natDegree_pos int, by rw [deg, ← adjoin.finrank int, hu, finrank_top']⟩
  obtain ⟨E, _, _, _, _, emb, hE, adj, lin, aevalEqPolynomial⟩ := corollariesCurves_8 k K L h
  obtain ⟨D, D₁, D₂⟩ := aevalEqPolynomial 0 𝓑.D
  have hGE := InjectiveConstrOfLinearIndependentTheory.mapRingHomAlgebraMap emb lin hE adj D (fun c => by rw [D₁]; simp) 𝓑.D D₂ (hB ▸ 𝓑.hOneIdentity) hG
  obtain ⟨Γ, hΓ⟩ := CurveFunctionFields.corollariesCurves_9 (isAlgebraicZeroHcomapEq corollariesCurves hspanLinearMap) (linearMapToSpanSingleton hspanLinearMap) valuationIdentity_6
    CurveFunctionFields.polynomialIdentity_2 k K G _ u h hG
  let z : PointImpl k L := ⟨⊤, (algebraMap k L).comp (⊤ : Subring k).subtype⟩
  have eq : functionFieldGenus L E = functionFieldGenus k K := hΓ L z ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩ E _ _
    (by rw [InjectiveConstrOfLinearIndependentTheory.specEqMapRingHom_2 z fun c => by simp [PointImpl.val, z]]; exact hGE)
  have val : ∀ H : MvPolynomial ι ℤ, MvPolynomial.aeval (fun i => emb (x i)) H = emb (MvPolynomial.aeval x H) :=
    fun H => (MvPolynomial.comp_aeval_apply x emb.toRingHom.toIntAlgHom H).symm
  obtain ⟨F, hF, inf⟩ := lNeCard (corollariesCurvesArithmeticHstep L E hE (show functionFieldGenus L E ≤ 1 by omega) (pointsInProof_9 hE))
    (fun i => emb (x i)) i₀ hGE.transcendental ρ (by rw [val]; simpa using hρ)
  have : NumberField F := @NumberField.mk F _ _ hF
  exact inf ((fin F).subset fun z hz => ⟨fun H hH => hz.1 H (by rw [val, hH, map_zero]), hz.2⟩)

theorem finIsAlgebraic : NumberFieldSubalgebraCondition_7 := by
  intro k K _ _ _ _ _ ι _ x i ρ hC ht hρ fin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) := Algebra.IsAlgebraic.trans ℚ k _
  obtain ⟨𝓑, hB, -⟩ := corollariesCurves k K hC _ ht
  obtain ⟨s₁, s₂, h⟩ := ArithmeticCondition_35.expNeAlgebraMap (linearMapToSpanSingleton hspanLinearMap) 𝓑
    (genusBound (AlgebraicClosure k) hC x i ht ρ hρ fin)
  rw [← hB]
  exact ⟨𝓑.D, s₁, s₂, 𝓑.hOneIdentity, h⟩

end Arithmetic.TwoTopTheory
