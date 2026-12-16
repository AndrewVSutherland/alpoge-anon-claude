import P.PureShimuraBounds.EffectiveWitnesses.ForAllDataOverCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.PureShimuraVarieties.SiegelSets.ArithmeticActionSpanBoundConditionLemmas
import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.SpecialClosureComplexity.AdicGaloisRepresentations.MulEqZero
import P.SpecialClosureComplexity.AdicGaloisRepresentations.StThreePos
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DetBound
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.BSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura ValInvImpTheory ReplaceNormAddLeOfLeTheory Matrix
open J (idLeG)
section
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def MvPolynomialSubgroupCondition_6 := SiegelSetBounds.ValuationSubringIsTranscendenc F fun D _ b => SizedSubringUnivDescPochhammerClass D b ∧ SubgroupZModMemPtsCondition D b ∧ IsUltrametricDistFderivIdentity b (addBoundEvalGt (1 + D.n + D.n))
def AlgCondition_2 : Prop := ∀ D n R, ComplexityBounds.PlaceValuationIdentityCondition R D → n ≤ R → IsUltrametricDistFderivIdentity (F R) (algInProof_3 S D n) ∧ IsUltrametricDistFderivIdentity (F R) (LogDetBoundCondition S D) ∧ IsUltrametricDistFderivIdentity (F R) (algInProof_4 S D)
def impTra := X.UniformBoundsGeneralPosition_2 F (evalGtSubmoduleCondition S)
def impInProof_8 := X.UniformBoundsGeneralPosition_2 F (submoduleBinaryPolynomial_4 S)
def ImpSubmoduleCompletionCondition : Prop := ∀ D n R, ComplexityBounds.PlaceValuationIdentityCondition R D → n ≤ R → IsUltrametricDistFderivIdentity (F R) (valueInProof_3 S D n)
end
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {D : Dt} {R a b j n : ℕ} {P : ℕ → Prop}
theorem IsUltrametricDistFderivIdentity.up (h : IsUltrametricDistFderivIdentity a P) (l : a ≤ b) : IsUltrametricDistFderivIdentity b P := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem IsUltrametricDistFderivIdentity.mulEqDiagonal (g : submoduleCompletion F) (i k : ℕ) (h : IsUltrametricDistFderivIdentity (A j (F^[i] R)) P) (l : j + 9 * i ≤ 9 * k := by decide) : IsUltrametricDistFderivIdentity (F^[k] R) P :=
  h.up (st' g i k le_rfl l)
theorem depInProof_8 (g : submoduleCompletion F) (R i k : ℕ) (l : i ≤ k := by decide) : F^[i] R ≤ F^[k] R := J.ackBound_7 g l R
theorem ofRealIdentity (h : ComplexityBounds.PlaceValuationIdentityCondition R D) : mvPowerSeries_3 D R := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.existsMvPolynomialIdeal.2.2.1.1
theorem powBoundInProof_455 (h : ComplexityBounds.PlaceValuationIdentityCondition R D) : W.IsStarProjectionCondition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.existsMvPolynomialIdeal.1.cut.existsMvPolynomialIdeal.1
theorem idealMvPolynomial (nm : ExplicitInequalitiesImpl F S) (s : mvPowerSeries_3 D R) (l : F R ≤ b) : CardSubringCondition S D b := by
  obtain ⟨r, ⟨k, prodEqZero, -, mvPolynomialInProof, f, -, u⟩, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  exact ⟨r.trans l, k, prodEqZero.trans l, mvPolynomialInProof, fun j h => ⟨u j h, fun ⟨P, p, e⟩ => AlgebraicCoordinates.K.subringInProof_61 (InvariantKernel.J.subringGtMvPolynomial f p) e⟩⟩
theorem submoduleInProof_61.polynomialMvPolynomial (h : submoduleInProof_61 S D n R) : CardConditionSpanBoundCondition S D n R := let ⟨c, l, r, z, h, _⟩ := h
  ⟨c, l, r, z, fun D ι X M a b c d e f => let ⟨⟨w, h1, h2, h3⟩, h4⟩ := h D ι X M a b c d e f
    ⟨⟨w, h1, h2⟩, fun Ξ q => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ q; ⟨s, 𝔇, h5⟩, h4⟩⟩
theorem isIntegralEqRange_2 (el : ContainsSpecialLinearFactorial) (s : mvPowerSeries_3 D R) : IsUltrametricDistFderivIdentity (A 11 R) (addBoundEvalGt (1 + D.n + D.n)) := by
  have factorialBoundIdentity := s.1
  have := s.2.1.1
  exact filterInProof_4 (el _ (A 2 R) (factorialBound factorialBoundIdentity) (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply mu factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity))
theorem filterFactorialBound (el : ContainsSpecialLinearFactorial) (eq : topInProof_5) (s : mvPowerSeries_3 D R) : IsUltrametricDistFderivIdentity (A 41 R) (submoduleCondition_38 D) :=
  filterInProof_4 (eq D _ (factorialBound s.1) (ofNatLeNatCastNatAbs (castLeMatrix s (powIdentity_2 le_rfl))) (isIntegralEqRange_2 el s))

theorem leRflSt (el : ContainsSpecialLinearFactorial) (eq : topInProof_5) (g : submoduleCompletion F) : SiegelSetBounds.topInProof_5 (casesZero F) := fun D R b s l x m a h u => by
  obtain ⟨c, _, e⟩ := filterFactorialBound el eq s
  obtain ⟨G, q, μ, v⟩ := (e x m a R h).1 u
  have factorialBoundIdentity := s.1
  have : R ≤ R := le_rfl
  have y : (R + 2) ^ c ≤ b := (st' (j := 42) g 0 99 (show _ ≤ A 42 R from by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity)).trans l
  exact ⟨G, q, μ, ⟨v.sz.1, v.sz.2.1, fun p w => ⟨(v.sz.2.2 p w).1.trans y, fun i => ((v.sz.2.2 p w).2 i).trans (Int.ofNat_le.2 y)⟩⟩,
    v.supportMemIdeal, v.aut⟩
theorem totalDegreeEqElim (smImpl : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (el : ContainsSpecialLinearFactorial) (ke : FinrankSubringCondition) (pi : ContainsSpecialLinearSubmodule_2) (eq : topInProof_5) (g : submoduleCompletion F) (fractionRingAlgebraMap : submoduleInProof_154 F) (pt : submoduleSubmoduleCard F) : MvPolynomialSubgroupCondition_6 (casesZero F) :=
  fun D R b s l => by
  have l1 := (depInProof_8 g R 1 99).trans l
  have s1 := castLeMatrix s (idLeG g R)
  exact ⟨⟨s1.1.trans l1, ofNatLeNatCastNatAbs (castLeMatrix s1 l1), fractionRingAlgebraMap D R b s l1, (IsUltrametricDistFderivIdentity.mulEqDiagonal g 0 99 (smImpl D R s.1 (ofNatLeNatCastNatAbs s))).up l,
    (IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 99 (pi ke D _ s1.1 (ofNatLeNatCastNatAbs s1) (pt D R _ s le_rfl))).up l, (IsUltrametricDistFderivIdentity.mulEqDiagonal g 0 99 (filterFactorialBound el eq s)).up l⟩, pt D R b s l1,
    (IsUltrametricDistFderivIdentity.mulEqDiagonal g 0 99 (isIntegralEqRange_2 el s)).up l⟩
theorem submoduleInProof_628 (g : submoduleCompletion F) (ws : X.submoduleInProof_61 F S) (c : ComplexityBounds.PlaceValuationIdentityCondition R D) (l : n ≤ R) : submoduleInProof_61 S D (n + D.n) (F^[2] R) :=
  ws D _ _ (c.mono (idLeG g R)) le_add_self (st' (j := 1) g 0 1 (ValInvImpTheory.ad (j := 0) (ofRealIdentity c).1 l (ofRealIdentity c).2.1.1))
theorem algCondition (mvPolynomialInProof_7 : IsHomogeneousEvalCondition_5 S) (mvPolynomialAddBound : AlgEtaleCoordinatesCondition S) (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (submoduleInProof_2 : X.MvPolynomialExpCondition F) (ws : X.submoduleInProof_61 F S) (sp : CanonicalModels.FiniteDimensionalSubringCondition F) : AlgCondition_2 (casesZero F) S :=
  fun D n R c l => by
  have s := ofRealIdentity c
  have s2 := castLeMatrix s (depInProof_8 g R 0 2)
  have addBound_3 : A 20 (F^[2] R) ≤ F^[5] R := st' g 2 5 le_rfl
  have valuationSubringMembership := castLeMatrix s (powIdentity_2 (j := 16) (depInProof_8 g R 0 7))
  have z := mvPolynomialInProof_7 D _ _ (A 7 (F^[7] R)) s2.1 (ofNatLeNatCastNatAbs s2) (idealMvPolynomial nm s (depInProof_8 g R 1 2)) (IsUltrametricDistFderivIdentity.up (submoduleInProof_2 _ R s.1 s.2.1.1) (depInProof_8 g R 1 2)) (submoduleInProof_628 g ws c l)
    (powIdentity_2 (addBound_3.trans (depInProof_8 g R 5 7))) fun y h => cardCondition_44 g nm sp (castLeMatrix s (depInProof_8 g R 0 5)) (FixedLocusForms.Bc.impGcongrSubset h addBound_3)
  rw [addIdentity_4] at z
  obtain ⟨a1, a2, a3⟩ := mvPolynomialAddBound D n _ c.toLexIdentity valuationSubringMembership.1 (ofNatLeNatCastNatAbs valuationSubringMembership) z
  exact ⟨IsUltrametricDistFderivIdentity.mulEqDiagonal g 7 99 (filterInProof_4 (i := 46) a1), IsUltrametricDistFderivIdentity.mulEqDiagonal g 7 99 (filterInProof_4 (i := 46) a2), IsUltrametricDistFderivIdentity.mulEqDiagonal g 7 99 (filterInProof_4 (i := 56) a3)⟩
theorem zeroLeCardDistinct (mvPolynomialAddBound : AlgCondition_2 F S) : X.topPrime F S := fun D R c => (mvPolynomialAddBound D 0 R c R.zero_le).2.1
theorem cardDistinct (fr : RangeGenCondition) (h : PlaceGenusCondition S) (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (oneLtValuation : trueInProof S F) (mvPolynomialAddBound : AlgCondition_2 F S) : X.PlaceGenusCondition (casesZero F) S := fun D R c =>
  have s := castLeMatrix (ofRealIdentity c) (idLeG g R)
  IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 99 (h fr D _ s.1 s.2.1.1 (idealMvPolynomial nm (ofRealIdentity c) le_rfl) (oneLtValuation D R _ (ofRealIdentity c) le_rfl) (mvPolynomialAddBound D 0 R c R.zero_le).2.2)
theorem finsuppLapply_3 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (ch : FactorialPrimeCondition) (normedFieldEqNorm : PrimeSubMembershipCondition) (tr : SubmoduleCondition_27) (ta : SubmoduleCondition_36) (h : subalgebraInProof_28 S) (g : submoduleCompletion F) (totalDegreeEqElim : MvPolynomialSubgroupCondition_6 F) (ws : X.submoduleInProof_61 F S) :
    X.subalgebraInProof_28 (casesZero F) := fun D R c => by
  have s := ofRealIdentity c
  have factorialBoundIdentity := s.1
  have := s.2.1.1
  have := detBound_2 factorialBoundIdentity (ofNatLeNatCastNatAbs s)
  obtain ⟨d1, -, d2⟩ := totalDegreeEqElim D R _ s le_rfl
  obtain ⟨n, l, t⟩ := ta ch D R (F^[6] R) (powBoundInProof_455 c) factorialBoundIdentity ‹_› (depInProof_8 g R 0 6) (IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 6 (tr normedFieldEqNorm D _ d1 d2))
    ⟨_, st' (j := 9) g 0 6 (show _ ≤ A 9 R from by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity), AdicIndexBounds.posOfNeZeroAbsurd_3 D (powBoundInProof_455 c)⟩ fun f _ =>
      ⟨IsUltrametricDistFderivIdentity.up (AdicIndexBounds.expAevalIdentity.existsFactorial f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity)),
        IsUltrametricDistFderivIdentity.up (AdicIndexBounds.WeilRestrictionEmbeddings.detBound_11 auImpl AdicIndexBounds.WeilRestrictionEmbeddings.valueEqZero_104 D (powBoundInProof_455 c) f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity))⟩
  have hMulLeMulOfNonnegRightIdentity := castLeMatrix s (depInProof_8 g R 0 9)
  exact IsUltrametricDistFderivIdentity.mulEqDiagonal g 9 99 (h D n _ c.toLexIdentity hMulLeMulOfNonnegRightIdentity.1 (ofNatLeNatCastNatAbs hMulLeMulOfNonnegRightIdentity) (l.trans (depInProof_8 g R 6 9)) (IsUltrametricDistFderivIdentity.mulEqDiagonal g 6 9 t)
    (submoduleInProof_628 g ws (c.mono (depInProof_8 g R 0 7)) (l.trans (depInProof_8 g R 6 7))).polynomialMvPolynomial)
theorem leRflDep (fr : RangeGenCondition) (dg : ContainsSpecialLinearAlgCondition S) (aevalLeMul : SubringSubgroupCondition S) (h : SubalgebraValuationPrimesCondition S) (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (totalDegreeEqElim : MvPolynomialSubgroupCondition_6 F) (ws : X.submoduleInProof_61 F S)
    (smImpl : X.PlaceGenusCondition F S) : impTra (casesZero F) S := fun D R c =>
  have s := ofRealIdentity c
  have d := (totalDegreeEqElim D R _ s le_rfl).1
  IsUltrametricDistFderivIdentity.mulEqDiagonal g 6 99 (h fr D _ (totalDegreeEqElim D R _ s (depInProof_8 g R 1 6)).1 (idealMvPolynomial nm s (depInProof_8 g R 1 6))
    (IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 6 (dg fr D _ c.toLexIdentity d (ws D _ R c le_rfl s.2.1.1).polynomialMvPolynomial)) (IsUltrametricDistFderivIdentity.up (smImpl D R c) (depInProof_8 g R 1 6)) (IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 6 (aevalLeMul D _ d)))
theorem topEqAlg (ke : FinrankSubringCondition) (h : ContainsSpecialLinearCardCondition_2 S) (g : submoduleCompletion F) (totalDegreeEqElim : MvPolynomialSubgroupCondition_6 F) (polynomialMvPolynomial : impTra F S) (pt : subalgebraFinrank S F) : impInProof_8 (casesZero F) S := fun D R c =>
  IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 99 (h ke D _ (totalDegreeEqElim D R _ (ofRealIdentity c) le_rfl).1 (polynomialMvPolynomial D R c) (pt D R _ (ofRealIdentity c) le_rfl))
theorem engelBound (axImpl : NumberFieldPolynomialCondition_2 S) (h : SubmoduleCoprimeCondition S) (g : submoduleCompletion F) (nu : X.PrimrecPrimrecRelCondition_2 F) (ch : X.ValuationSubringOverCondition_3 F) (ta : X.matrixCondition_8 F) (mvPolynomialAddBound : AlgCondition_2 F S) : ImpSubmoduleCompletionCondition (casesZero F) S :=
  fun D n R c l =>
  have b := (ofRealIdentity c).1
  have s := castLeMatrix (ofRealIdentity c) (depInProof_8 g R 0 8)
  IsUltrametricDistFderivIdentity.mulEqDiagonal g 8 99 (h D n _ c.toLexIdentity s.1 s.2.1.1 ((mvPolynomialAddBound D n R c l).1.up (depInProof_8 g R 1 8)) (IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 8 (axImpl n _ (b.trans (idLeG g R))
    (l.trans (idLeG g R)) (nu n R b l) (ch n R b l) (ta n R b l))) ((mvPolynomialAddBound D n R c l).2.2.up (depInProof_8 g R 1 8)))
end PureShimuraBounds.NumberFieldFullCondition
