import P.FunctionFieldValuations.IntegralClosures.Restrict

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module BivariateRatTheory
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} [H : RealDepData W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AnalyticOnNhdSubfieldCondition L W} {V : OrderEmbOfFinCondition L W}
  {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

theorem closureRatEq (hf : Transcendental K f) : isReducedCompleteOrthogonal W f⁻¹ = isReducedCompleteOrthogonal W f := (H.h.closure K L W H.rat f hf).2.2.1

theorem existsRatPolynomialIdentity (T : ν.ContinuousOnClosedBallCondition) : ∃ ν' : ValuationSubringTranscendentalPair W f⁻¹ Q, ν'.N = ν.N ∧ ν'.logLeLogHeight = ν.logLeLogHeight ∧ ν'.ContinuousOnClosedBallCondition := by
  obtain ⟨ν', h1, h2⟩ := (H.h.exact K L W H.rat f m Q ν).2.2.2
  have u {V : OrderEmbOfFinCondition L W} (hV : V ∈ isReducedCompleteOrthogonal W f) : V.polynomialIdentity f ≠ 0 := by simpa using polynomialIdentityNeZero hV 0
  refine ⟨ν', h1, h2, fun b s => ?_, fun b hb => ?_⟩
  · rw [h1, h2] at s
    have hb : b.1 ∈ isReducedCompleteOrthogonal W f := s.elim (ν.on b) fun ⟨j, e⟩ => e ▸ ν.hMem_4 j
    obtain ⟨a, a1, o⟩ := T.1 b s
    refine ⟨a⁻¹, by simp [a1], ?_⟩
    lift a to W using (W.valuation_le_one_iff _).1 a1.le
    have a0 : residue W a ≠ 0 := by rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, a1]; exact lt_irrefl _
    have a2 := b.2.2.2 _ a0
    have a3 : algebraMap _ b.1.AlgebraicClosureMvPolynomialCarrier (residue W a) ≠ 0 := by simpa using a0
    have a4Impl := b.1.polynomialIdentityIffValuation_2.1 (b.1.polynomialIdentityEqAlgebraMap a ▸ a3)
    rw [polynomialIdentityIdentity_14 hb.1] at o
    have f1 := (b.2.1.map_eq_of_sub_lt ((uNeWithZero o).2.2.trans_eq a2.symm)).trans a2
    rw [map_inv₀, b.1.redIdentity (closureRatEq (W := W) ν.tr ▸ hb :).1 (valuationIffComap.1 (by simp [a4Impl])), b.1.redIdentity_2 a4Impl,
      b.1.redIdentity_2 (b.1.polynomialIdentityIffValuation_2.1 (u hb)), b.1.polynomialIdentityEqAlgebraMap, inv_sub_inv (u hb) a3, ← o]
    exact valuationIdentityIdentity_25 (by rw [map_div₀, map_mul, f1, a2, mul_one, div_one, Valuation.map_sub_swap])
  · rw [closureRatEq ν.tr] at hb
    rw [b.1.redIdentity_2 (b.1.polynomialIdentityIffValuation_2.1 (u hb)), ← zpow_neg_one, valuationSubringInProof.valuationIdentityIdentity, neg_one_mul, abs_neg]
    exact T.2 b hb

variable {d : Derivation K L L} {C : Dv K L}

theorem appIdentity_2 (T : ν.ContinuousOnClosedBallCondition) (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) (hU : HermiteCondition W U) (s : ∀ x, ¬ MatrixAlgCondition K U x) :
    ∃ l, GeneralPositionImpl ν d C (detLog W f U) l := by
  rcases U.mem_or_inv_mem f with hr | hr
  · obtain ⟨b, z, a, G, h, c, e⟩ := iciBound ν T hU (s _) hr
    exact ⟨_, e ▸ generalPositionDetLog ν c T hd hC⟩
  · obtain ⟨ν', h1, h2, T'⟩ := existsRatPolynomialIdentity ν T
    obtain ⟨b, z, a, G, h, c, e⟩ := iciBound ν' T' hU (s _) hr
    obtain ⟨g1, g2, continuousLinearMapInProof⟩ := generalPositionDetLog ν' c T' hd hC
    rw [e, submoduleEqZ_2 ν.tr hU] at g2 continuousLinearMapInProof
    refine ⟨_, g1, fun P i => g2 P ((submoduleEqZ_2 ν.tr (bijectiveKer_2 W P)).trans i), fun b' hb i => ?_⟩
    rw [← h1, ← h2]
    exact continuousLinearMapInProof b' (closureRatEq (W := W) ν.tr ▸ hb :) ((submoduleEqZ_2 ν.tr (basicRat b')).trans i)

def residueFieldInProof (V : OrderEmbOfFinCondition L W) (b : AnalyticOnNhdSubfieldCondition L W) : Dv (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := if h : b.1 = V then mvPolynomialEqAeval (h ▸ b.2) else 0

theorem residueFieldIdentity_2 : residueFieldInProof b.1 b' b.2 = if b' = b then 1 else 0 := by
  obtain ⟨V, P⟩ := b
  obtain ⟨V', P'⟩ := b'
  rcases eq_or_ne V' V with rfl | n
  · simp [residueFieldInProof, Finsupp.single_apply]
  · simp [residueFieldInProof, n]

theorem residueFieldIdentity_5 : (residueFieldInProof V b).degree = if b.1 = V then 1 else 0 := by
  rw [residueFieldInProof]; split_ifs <;> simp

theorem degreeIdentity_18 (T : ν.ContinuousOnClosedBallCondition) (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) : ∃ c : SubringResidueFieldUnitData W f,
    c.D = C + ∑ j, mvPolynomialEqAeval (Q j) + natDegreeBound K (d f) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, (c.E V).degree = 2 * V.g - 2 + ν.formallySmoothIsLocalRing V := by
  have (V : OrderEmbOfFinCondition L W) : ∃ δ E, V ∈ isReducedCompleteOrthogonal W f → PolynomialIdentityCondition d f V δ ∧ ValuationSubringValuationIdentity δ E := by
    by_cases hV : V ∈ isReducedCompleteOrthogonal W f
    · obtain ⟨δ, -, D⟩ := polynomialIdentityIdentity_22 hd hV
      exact ⟨δ, _, fun _ => ⟨D, (existsAevalIdentityFin D.1).choose_spec⟩⟩
    · exact ⟨0, 0, fun i => (hV i).elim⟩
  choose δ E hE using this
  have g (U) (hU : HermiteCondition W U) (s) := Classical.epsilon_spec (appIdentity_2 ν T hd hC hU s)
  refine ⟨⟨fun O => Classical.epsilon (fun l => GeneralPositionImpl ν d C O l) / d f, _,
    fun V => E V + ∑ b ∈ ν.N, residueFieldInProof V b + ∑ j, residueFieldInProof V (ν.logLeLogHeight j),
    fun b hb => (g _ (basicRat b) (notBasicRat b)).mvPolynomialIdentity ν hd hb rfl, fun P => ?_, fun b hb => ?_⟩,
    rfl, fun V hV => ?_⟩
  · have k := g _ (bijectiveKer_2 W P) (notBijectiveKer W P)
    rw [valuationIdentityIdentity_2 _ k.ne (evalNeZero_4 hd ν.tr), k.specIdentity P rfl, Finsupp.add_apply, valuationIdentityIdentity_3]; ring
  · refine Eq.trans ?_ (congrArg Neg.neg ((g _ (basicRat b) (notBasicRat b)).closed b hb rfl f _ (hE _ hb).1).2).symm
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, residueFieldIdentity_2, (hE _ hb).2 b.2, Finset.sum_ite_eq']
    ring
  · simp only [map_add, map_sum, residueFieldIdentity_5, ((hE V hV).2.canonInProof (hE V hV).1.1).asIdealEqP.1, Finset.sum_boole, add_assoc]
    rfl

end Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory

namespace Arithmetic.FunctionFieldValuations
open BivariateRatTheory BivariateAevalAevalTheory

theorem degreeIdentity_11 (h : ContractData_2) : MatrixLinearIndependentCondition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T d C hd hC
  have := basicInProof L h.toAdjoinIdentityContractData hW
  exact ⟨existsRatPolynomialIdentity ν T, degreeIdentity_18 ν T hd hC, fun k η hη U hU s hr => valuationConditionIdentity_2 ν T hd hC hη hU s hr⟩

end Arithmetic.FunctionFieldValuations
