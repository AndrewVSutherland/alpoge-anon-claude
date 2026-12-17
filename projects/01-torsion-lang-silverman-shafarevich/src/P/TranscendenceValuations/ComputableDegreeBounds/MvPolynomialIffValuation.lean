import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.DerivativeValuationBounds.Subring
import P.TranscendenceValuations.DerivativeValuationBounds.LinearMapIff
set_option autoImplicit false

noncomputable section
namespace UniformPoints.PderivMulVsTheory
open MvPolynomial IntermediateField Set
open UniformBoundedness.ReductionModP.J (evalInProof)

theorem mvPolynomialIffValuation (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_13 : UniformPoints.IsAlgClosedMvPolynomialCondition_3) : UniformPoints.ValuationSubringComapCondition := by
  intro k K _ _ _ _ fg σ _ _ u D isHomogeneousIdentity ac m m0 f valuationSubringInProof_2
  obtain ⟨O, comapInProof, sumLeMul⟩ : ∃ O, UniformBounds.KillKillData k O ∧ ¬ UniformBounds.BoundedByJacobianPower D O m f 1 := by
    by_contra n
    exact valuationSubringInProof_2 fun O d => by_contra fun a => n ⟨O, d, a⟩
  obtain ⟨-, a2, a3⟩ := uniformBounds_2 k K fg σ u D isHomogeneousIdentity O comapInProof
  obtain ⟨w, i, natDegreeBound, un⟩ := (valuationIff k K fg σ u D isHomogeneousIdentity O comapInProof).resolve_left fun h => sumLeMul (by
    clear sumLeMul valuationSubringInProof_2
    induction m, m0 using Nat.le_induction with
    | base => exact h f
    | succ n _ ih => simpa only [mul_one] using (a3 _ _ _ ih).2.1 _ _ _ (h 1))
  rw [a2 w i m f 1 natDegreeBound un, one_mul] at sumLeMul
  obtain ⟨⟨D', hUniformBoundsEqBy, -⟩, ch⟩ := vEqZero k K fg σ w natDegreeBound.1
  have j1Impl : evalInProof D w * evalInProof D' u = 1 := ((ch u D isHomogeneousIdentity).2 D' hUniformBoundsEqBy u).symm.trans (UniformBounds.UnreachableTacticUnusedTacticTheory.evalEqOne_4 isHomogeneousIdentity.dual)
  have g1 : f * evalInProof D' u ^ m ∉ O := fun o => sumLeMul (by
    have : f = f * evalInProof D' u ^ m * evalInProof D w ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (evalInProof D' u), j1Impl, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o))
  generalize hg : f * evalInProof D' u ^ m = g at g1
  have g0Impl : g ≠ 0 := fun z => g1 (z ▸ zero_mem O)
  have g2 : (w i * g)⁻¹ ∈ O := by
    have := un.2.2 g⁻¹ (by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 g1)))
    rw [← O.valuation_le_one_iff, mul_inv, mul_comm, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ this zero_le
  obtain ⟨θ, χ₀, top, finsuppAntidiagIffDegree, e0, c0, d0⟩ := (existsMvPolynomialTotalDegree k K fg σ O w i natDegreeBound).2 un
  let η : Option σ → K := fun o => o.elim θ w
  have algebraMapIdentity_5 : ∀ a : adjoin k (range w), algebraMap _ K a ∈ O → algebraMap _ K a ∈ subringInProof_35 k O (η ∘ some) := fun a => valuationEqAeval_2 natDegreeBound.2.1 natDegreeBound.2.2 un.1 a a.2
  have mem : ∀ P : MvPolynomial (Option σ) k, aeval η P ∈ O := aevalMemO comapInProof.2 fun o => by
    cases o
    exacts [aMemAlgebraicClosure O finsuppAntidiagIffDegree e0 c0, UniformBounds.UnreachableTacticUnusedTacticTheory.oMembership_3 natDegreeBound.2.1 natDegreeBound.2.2 _]
  obtain ⟨s, s1, s2, s3Impl⟩ := detLog O θ χ₀ (subringInProof_35 k O η) finsuppAntidiagIffDegree e0 c0 d0 (fun a o => by
    obtain ⟨P, Q, v, e⟩ := algebraMapIdentity_5 a o
    exact ⟨rename some P, rename some Q, by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩)
    ⟨X none, 1, by rw [map_one, map_one], by rw [map_one, one_mul, aeval_X]; rfl⟩ _ (top.ge mem_top) g2
  obtain ⟨A, B, powBoundInProof_77, eA⟩ := aMemSubring_3 s1 s2 s3Impl
  obtain ⟨ψ, Q, inrInProof_40, e1, d1⟩ := valuationEqAeval η χ₀ fun n => algebraMapIdentity_5 _ (c0 n)
  have e2 : aeval η ψ = 0 := e1.trans (mul_eq_zero_of_right _ e0)
  have d2 : O.valuation (aeval η (pderiv none ψ)) = 1 := by
    rw [d1, map_mul, inrInProof_40, one_mul]
    exact d0
  obtain ⟨i1Impl, i2Impl⟩ := (uniformPoints_13 k K σ).2 η natDegreeBound.1.1
  obtain ⟨χ, hYIdentity, ir⟩ := i2Impl fun z => by
    rw [(Submodule.eq_bot_iff _).1 z ψ (RingHom.mem_ker.2 e2), map_zero, map_zero, map_zero] at d2
    exact zero_ne_one d2
  obtain ⟨ρ, rfl⟩ := Ideal.mem_span_singleton.1 ((i1Impl χ hYIdentity ir).le (RingHom.mem_ker.2 e2))
  have hAevalEqRingHom : aeval η χ = 0 := RingHom.mem_ker.1 hYIdentity
  rw [pderiv_mul, map_add, map_mul _ χ, hAevalEqRingHom, zero_mul, add_zero] at d2
  obtain ⟨q, q1Impl, q2Impl⟩ := isMaximalIffAlgebraMap mem (G := pderiv none χ * ρ * B) (by rw [map_mul, map_mul, d2, powBoundInProof_77, one_mul])
  rw [map_mul, map_mul] at q1Impl
  refine ⟨η, q, χ, A, B, i, D', ?_, hUniformBoundsEqBy, ir, hAevalEqRingHom, q2Impl χ (by rw [hAevalEqRingHom, map_zero]; exact zero_lt_one), left_ne_zero_of_mul (left_ne_zero_of_mul q1Impl), right_ne_zero_of_mul q1Impl,
    (eval_X _).symm.trans (q2Impl (X (some i)) (by rw [aeval_X]; exact natDegreeBound.2.1)), ?_⟩
  · have : range η = range w ∪ {θ} := by
      rw [Option.range_eq, union_singleton]
      rfl
    rw [this, ← adjoin_adjoin_left, top]
    rfl
  · rw [mul_assoc, hg, eA]
    change _ = w i * _ * _
    field_simp [un.1, g0Impl]
end UniformPoints.PderivMulVsTheory
