import P.PadicFrobeniusMethod.FrobeniusProofAssembly.FilterGenFilterSubmodule
import P.PureShimuraBounds.EffectiveWitnesses.CountableToIntAlgHom
import P.PureShimuraBounds.EffectiveWitnesses.AutAbs
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RedReplace
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc

set_option autoImplicit false
set_option exponentiation.threshold 999
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura PureShimura.PadicFrobenius PureShimura.PowerSeriesExpansions PureShimuraBounds.Y PureShimuraProof
@[reducible] def pxImpl (R₀ : ℕ) : MvPolynomialCarrier_2 where
  F x := ack 6 (x + R₀)
  mono _ _ h := ack_mono_right 6 (Nat.add_le_add_right h _)
  le x := ack_mono_right 6 (x.le_add_right _)
  aevalIdentityValuation a := ⟨(PureShimuraBounds.C.MatrixAttributeFromColsData · a), TotalDegreeOneMemRangeSuccIffTheory.subringMonoSubgroup⟩
  derivationRatFunc_2 D := .subringLinearMap fun R => InvariantKernel.PlaceValuationIdentityCondition D → ∃ c ≤ R, subringSubgroup D c
  lc S D := .subringLinearMap (subalgebraInProof S D)
  mulMemToSubmodule _ _ _ := fun ⟨_, l, h⟩ => ⟨let ⟨_, _, h, _⟩ := h.env; h.2.1.trans l, iffExistsCongrPolynomial h.mvPolynomialInProof_7 l⟩
variable {R₀ R : ℕ}
theorem matrixInProof_19 (j : ℕ) (h : R₀ ≤ R) : A j R₀ ≤ A j R := (ack_mono_right 6 : Monotone (ack 6)).iterate j h
theorem top {P : ℕ → Prop} (h : ∃ c ≤ R₀, P c) : letI := pxImpl R₀; matrixInProof_7 .top (mvPolynomialInProof_3 1) subringInProof_5 P :=
  letI := pxImpl R₀
  let ⟨c, a, b⟩ := h
  .intro c (b := ⟨fun R _ => (a.trans ((R₀.le_add_left R).trans (lt_ack_right 6 _).le)).trans (monotoneInProof_5 (j := 1) (by decide) le_rfl)⟩) b
theorem elimDistinct (o : AllData) (a : ValInvImpTheory.SubmoduleSubmoduleCondition R₀) : @filterInProof_5 (pxImpl R₀) :=
  letI := pxImpl R₀
  { env := fun S D s => by
      obtain ⟨⟨g, c, ζ⟩, u, h⟩ := (inrAevalIff (S := (IsOpenIsConnectedCondition S D).depGt (subringInProof_5 D)) (k := mvPolynomialInProof_3 1) (F := fun x => (subringInProof_5 x.1).depGt ((subringInProof_5 x.2.1).depGt (subringInProof_5 x.2.2)))
        (P := fun x : subgroupInProof_12 D (S.C D) × ℕ × ℂ => IsAlgebraic ℚ x.2.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p), x.2.1 < p → ToMonoidHomUnderTheory.affineHeightIdeal v →
          v.σ x.2.2 = x.2.2 → ∃ e : padicAlgCl D (S.C D) p, e.v = v ∧ e.tosubgroupInProof_12 = x.1) 0 (let ⟨g, c, ζ, h⟩ := matrixElim_8 o S D s; ⟨(g, c, ζ), h⟩)
        fun R _ ⟨⟨R', l, i⟩, _⟩ => let ⟨g, ζ, u, v, w⟩ := i.env; let u := TotalDegreeOneMemRangeSuccIffTheory.coeSubsetImageSubsetImageSubset u l
          ⟨(g, R', ζ), ⟨⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun a => u.2.2.2.2.2.2 _ a.2⟩, l, iffExistsCongrPolynomial v l⟩, TotalDegreeOneMemRangeSuccIffTheory.rangeIffIsAlgebraic v, w⟩).ex
      exact .intro g (b := ⟨fun R s => (u.le R s).1⟩) (.intro c (b := ⟨fun R s => (u.le R s).2.1⟩) (.intro ζ (b := ⟨fun R s => (u.le R s).2.2⟩) h))
    cardDistinct := fun S D c => natDegreeNeEval_2 0 (subringLieFinsuppLapply o S D c) fun _ _ ⟨⟨_, l, i⟩, _⟩ => (i.valuationInProof_5 c).1.imp fun _ h => ⟨h.1.trans l, h.2⟩
    finsuppLapply_3 := fun D c => natDegreeNeEval_2 0 (elimFrameSubmodule o D c) fun _ _ ⟨_, _, l, i⟩ => (i c).imp fun _ h => ⟨h.1.trans l, h.2⟩
    ch := top a.2.1
    hd := top a.2.2
    mvPowerSeriesDegree := fun D C s K N g d J f => natDegreeNeEval_2 7 (allDataValuationIdentity o D C s K N g d J f) fun R b ⟨c, t, u, v, w⟩ =>
      ⟨_, le_rfl, mvPowerSeriesDegree (EvalMonomialProdPUnitTheory.pts PureShimuraBounds.K.ForAllDataInProof.intermediateFieldInProof_10) D C s K N g R f b c t d J u v w⟩
    gen := fun {D C} s {K N} g f ζ z => matrixGt_32 5 (TrdegOverCondition.gen (topInProof_34 o) g z) fun R b ⟨c, t, u, v⟩ =>
      let ⟨n, l, h⟩ := EvalMonomialProdPUnitTheory.gen PureShimuraBounds.K.ForAllDataInProof.affineHeightImpl (EvalMonomialProdPUnitTheory.pts PureShimuraBounds.K.ForAllDataInProof.intermediateFieldInProof_10) D C s K N g R f b c t ζ u v; ⟨n, ValInvImpTheory.powIdentity_2 l, _, le_rfl, h⟩
    hb := fun S D s t => natDegreeNeEval_2 30 (frameSubmoduleSubmoduleLie o S D s t) fun _ _ ⟨⟨R, l, i⟩, _⟩ => (hbnImpl (allDataHcomapRange o) (subringInProof_46 o) (subgroupZMod_20 o)
      (allDataLieTheor o) (yUCondition o) (valuationSubalgebra o) (uniformPointsSubring o) S D R s t i).imp fun _ h => ⟨h.1.trans (matrixInProof_19 _ l), h.2⟩
    cn := hMap_11.grpRed_2
    rangeLeStar := hMap_11.grpRed (derivationCondition_4 o) (subalgebraInProof_55 o) (subgroupZModSubmodule o) (hMap_11.vIdentityToLin (vIdentitySubalgebra o))
    ce := hMap_11.redReplace (derivationCondition_4 o) (subalgebraInProof_55 o) }
theorem ackBound_7 {h : ℕ} (b : ContainsSpecialLinearImpl R) (e : h ≤ 99 := by decide) : letI := pxImpl R; ValuationSubringValuationCondition (mvPolynomialInProof_3 h) R ≤ ack 8 R := by
  letI := pxImpl R
  have t : ∀ x, 2 ^ (x + 2) ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add, pow_add]; omega
  have a : ∀ k, ValuationSubringValuationCondition k R ≤ A (2 * k) R := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i =>
      have := rBound_3 k R
      have := @Nat.lt_two_pow_self (ValuationSubringValuationCondition k R)
      rw [ValuationSubringValuationCondition, Function.iterate_succ_apply', mul_add, ValInvImpTheory.addEqAck, ValInvImpTheory.addEqAck]
      exact ack_mono_right 6 (le_trans (by rw [pow_add]; unfold ValuationSubringValuationCondition at *; omega) ((t _).trans (ack_le_ack (by decide) i)))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((by decide : 1 ≤ 65536).trans b)
  have c : mvPolynomialInProof_3 h ≤ 2 ^ (r - 1) := ((Nat.pow_le_pow_left (show Nat.pow 10 100 ≤ 2 ^ 400 by decide) h).trans_eq (pow_mul 2 400 h).symm).trans
    (Nat.pow_le_pow_right two_pos (by unfold ContainsSpecialLinearImpl at b; omega))
  have d := @Nat.lt_two_pow_self r
  have f : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (r.sub_le 1)
  rw [ack_succ_succ 7]
  exact (a _).trans ((J.ackBound_14 6 _ _).trans (ack_mono_right 7 (le_trans (by rw [pow_add]; omega) ((t r).trans (ack_mono_left r (by decide))))))
theorem exit : SubmoduleSubringCondition_2 := fun w S D R r₀ _ s i r2 l => by
  letI := pxImpl R
  have o : AllData := ⟨w.valuationSubringValuation, w.ch⟩
  haveI := elimDistinct o i.abs
  have x : ((IsOpenIsConnectedCondition S D).depGt ((subringInProof_5 D).depGt (subringInProof_5 r₀))).p R :=
    ⟨⟨R, le_rfl, i⟩, ⟨⟨R, le_rfl, let ⟨_, _, h, _⟩ := i.env; h.1⟩, R, le_rfl, fun c => (i.valuationInProof_5 c).2.1⟩, l⟩
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, h⟩ := (envRecSubmodule o S D s r₀ r2).toLexIdentity
    obtain ⟨c', a, h⟩ := h.matrixAckMembership x
    obtain ⟨ζ, b, h⟩ := h.matrixAckMembership x
    exact ⟨c, c', a.trans (ackBound_7 i.abs.1), ζ, iffExistsCongrPolynomial b (ackBound_7 i.abs.1), h⟩
  · obtain ⟨c, h⟩ := (filterGenFilterSubmodule o S (squarefreeConditionAlgebIdentity o) D s t r₀ r2).toLexIdentity
    obtain ⟨c', a, h⟩ := h.matrixAckMembership x
    exact ⟨c, c', a.trans (ackBound_7 i.abs.1), h⟩
end PureShimuraBounds.EffectiveWitnesses
