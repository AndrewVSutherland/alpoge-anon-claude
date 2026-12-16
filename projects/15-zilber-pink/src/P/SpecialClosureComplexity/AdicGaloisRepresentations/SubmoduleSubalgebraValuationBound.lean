import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubmoduleCompletionExplicitCondition
import P.SpecialClosureComplexity.AdicGaloisRepresentations.StWithReducible
import P.SpecialClosureComplexity.AuxiliaryModularForms.PolynomialIdentity
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ExistsSubmodule2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ValuationSubring

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura ValInvImpTheory ReplaceNormAddLeOfLeTheory Matrix
open J (idLeG)
section
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def TotalDegreeEvalCondition_2 : Prop := ∀ D D' R, ComplexityBounds.PlaceValuationIdentityCondition R D → ComplexityBounds.PlaceValuationIdentityCondition R D' → ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → IsUltrametricDistFderivIdentity (F R') (submoduleInProof_334 D D' n j)
def SubalgebraCondition_16 : Prop := ∀ D U R, ComplexityBounds.SubmoduleForAllDataCondition R D U → IsUltrametricDistFderivIdentity (F R) (IntermediateFieldAdjoinCondition_10 S D U)
def SubalgebraSubmoduleSubalgebra : Prop := ∀ D D' U U' f R, ComplexityBounds.PlaceValuationIdentityCondition R D → ComplexityBounds.SubmoduleForAllDataCondition R D U → ComplexityBounds.SubmoduleForAllDataCondition R D' U' → f ≤ R → IsUltrametricDistFderivIdentity (F R) (subalgebraInProof_45 S D D' U U' f)
def SubmoduleSubalgebraValuationBound : Prop := ∀ D D' U U' R, ComplexityBounds.PlaceValuationIdentityCondition R D → ComplexityBounds.PlaceValuationIdentityCondition R D' → ComplexityBounds.SubmoduleForAllDataCondition R D U → ComplexityBounds.SubmoduleForAllDataCondition R D' U' → IsUltrametricDistFderivIdentity (F R) (submoduleSubalgebra S D D' U U')
end
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {D : Dt} {R : ℕ}
theorem valuationBound_18 {U} (h : ComplexityBounds.SubmoduleForAllDataCondition R D U) : mvPowerSeries_3 D R := let ⟨_, _, _, a, _⟩ := h; a.1
theorem subalgebraCondition_7 (differentiableOnIdentity : X.SubringPderivGtCondition) (h : SubalgebraCanonicalHeightsCondition_2 S) (g : submoduleCompletion F) (i : X.SubmoduleCompletionExplicitCondition_4 F S) : SubalgebraCondition_16 (casesZero F) S := fun D U R s =>
  IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 99 (h D U _ (differentiableOnIdentity _ ((valuationBound_18 s).1.trans (idLeG g R))) (i D U R s))
theorem leRflRed (differentiableOnIdentity : X.SubringPderivGtCondition) (h : SubalgebraCanonicalHeightsCondition S) (g : submoduleCompletion F) (i : X.SubmoduleCompletionExplicitCondition_4 F S) (totalDegreeEqElim : MvPolynomialSubgroupCondition_6 F) : SubalgebraSubmoduleSubalgebra (casesZero F) S := fun D D' U U' f R c s s' l => by
  obtain ⟨d, -, e⟩ := totalDegreeEqElim D R _ (ofRealIdentity c) le_rfl
  obtain ⟨c₀, PP, ⟨-, fractionRingAlgebraMap⟩, -, leCiSupBddAboveRangeLe⟩ := d.red
  exact IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 99 (h D D' U U' f _ (differentiableOnIdentity _ d.factorialBound) (i D U R s) ⟨c.toLexIdentity, d.smImpl, ⟨_, le_rfl, fun x m =>
    let ⟨γ, a, P, p, r⟩ := fractionRingAlgebraMap x m; ⟨γ, a, fun U N o n => (AdelicGaloisAction.LeAddOneMapMonoTheory.powBoundInProof_808 (leCiSupBddAboveRangeLe P p).1 U _ N r o n).2⟩⟩, e⟩ (i D' U' R s') (l.trans (idLeG g R)))
theorem monoDep (h : InrGtCondition S) (g : submoduleCompletion F) (co : TotalDegreeEvalCondition_2 F) (en : ImpSubmoduleCompletionCondition F S) (is : impInProof_8 F S) (pl : SubalgebraSubmoduleSubalgebra F S) : SubmoduleSubalgebraValuationBound (casesZero F) S :=
  fun D D' U U' R c c' s s' => by
  obtain ⟨n, l, co⟩ := co D D' R c c'
  obtain ⟨subalgebraMatrixOfReal, _, en⟩ : IsUltrametricDistFderivIdentity (F^[2] R) _ := en D n _ (c.mono (idLeG g R)) l
  obtain ⟨spanBoundSubmodule, _, is⟩ := IsUltrametricDistFderivIdentity.up (is D R c) (depInProof_8 g R 1 2)
  have : n ≤ F^[2] R := l.trans (depInProof_8 g R 1 2)
  have factorialBoundIdentity : ContainsSpecialLinearImpl (F^[2] R) := (ofRealIdentity c).1.trans (depInProof_8 g R 0 2)
  have m := depInProof_8 g R 0 3
  exact IsUltrametricDistFderivIdentity.mulEqDiagonal g 4 99 (h D U D' U' _ n subalgebraMatrixOfReal spanBoundSubmodule (factorialBoundIdentity.trans (depInProof_8 g R 2 4)) en is (co _ (F^[3] R) m (st' (j := 9) g 2 3 (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity)))
    (pl D D' U U' _ _ (c.mono m) (s.mono m) (s'.mono m) (st' (j := 9) g 2 3 (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply mu factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity))))
theorem subalgebraInProof_88 (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (h : SubmoduleContainsSpecialLinear_5 S) (g : submoduleCompletion F) (em : SubmoduleCardCondition_8 F) (ssImpl : ComplexityBounds.SSImpl F) (totalDegreeEqElim : MvPolynomialSubgroupCondition_6 F) (hm : MatrixNatCastNatAbsTheory.ProjectiveVarietiesCondition_4 F S)
    (polynomialMvPolynomial : impTra F S) (r1 : SubalgebraCondition_16 F S) (pa : SubmoduleSubalgebraValuationBound F S) : X.subalgebraInProof_25 (casesZero F) S := fun D R s => by
  obtain ⟨ι, _, E, α, β, l, a, b⟩ := em D R s
  have m := depInProof_8 g R 1 2
  have m' := depInProof_8 g R 1 3
  have factorialBoundIdentity : ContainsSpecialLinearImpl (F^[2] R) := s.1.trans (depInProof_8 g R 0 2)
  refine IsUltrametricDistFderivIdentity.mulEqDiagonal g 4 99 (h D (F^[2] R) (F^[4] R) ι E α β (fun j => {W | ComplexityBounds.SubmoduleForAllDataCondition (F^[3] R) (E j) W}) factorialBoundIdentity (depInProof_8 g R 2 4)
    (s.2.1.1.trans (depInProof_8 g R 0 2)) (l.trans m) (fun j => ?_) b)
  obtain ⟨a1, c, a2, a3, U₀, u, a4Impl⟩ := a j
  have d := totalDegreeEqElim _ _ _ (ofRealIdentity c) le_rfl
  refine ⟨⟨⟨a1, U₀, u.toLexIdentity, a4Impl, ?_, fun γ q o p => ?_⟩, ⟨d.1, d.2.1⟩, hm D _ _ _ (castLeMatrix s (idLeG g R)) (ofRealIdentity c) a2 a1, polynomialMvPolynomial _ _ c⟩,
    ComplexityBounds.subringInProof_5.mono m a3, fun W w => ⟨r1 _ W _ w, fun j' W' w' => pa _ _ W W' _ (c.mono m') ((a j').2.1.mono m') w w'⟩⟩
  · obtain ⟨N, n⟩ := (addBound_3 _ U₀ _ (L.submoduleSpanInduction ⟨a1.2 _ (mem_connectedComponentIn D.mem), u.2.1.1,
      L.toRMemSubmodule.2 fun φ => L.matrixIdentity_24 φ (α j) D.y₀ ▸ a4Impl _⟩)).1
    exact ((ssImpl _ _ U₀ U₀ ⟨(ofRealIdentity c).1, (ofRealIdentity c).2.1⟩).2.2.2 u.1).2.2.2.1 N n
  · have : F^[2] R ≤ F^[2] R := le_rfl
    have y : F^[2] R * F^[2] R ^ 2 ≤ F^[3] R := st' (j := 9) g 2 3 (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity)
    refine ⟨le_trans p (Submodule.span_mono fun _ ⟨x, v, e, z⟩ => ⟨x, fun i => e ▸ AckLeAckLtAckRightTheory.subringInProof_14 ((z i).trans (Int.ofNat_le.2 y))
      (le_trans (by decide) (factorialBoundIdentity.trans (depInProof_8 g R 2 3)))⟩), (SpecialClosureComplexity.R.mulVecLinInProof_2 (((lv _ 3).1 γ).1 q).1 u.toLexIdentity o).1, ?_⟩
    rw [← (Submodule.equivMapOfInjective (algebraMapIffMul γ).mulVecLin (Function.LeftInverse.injective (g := (algebraMapIffMul γ⁻¹).mulVec) (SpecialClosureComplexity.R.invEqRightInvMemPtsEq γ))
      U₀).finrank_eq]
    exact (u.mono m').2.2
theorem valuationLtOne_6 (p : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (r : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (differentiableOnIdentity : X.SubringPderivGtCondition) (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (h : X.subalgebraInProof_25 F S) : X.UniformCmpCondition (casesZero F) S := fun D R s => by
  have k := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have b := s.1.trans (idLeG g R)
  have factorialBoundIdentity := s.1
  have := s.2.1.1
  refine ⟨IsUltrametricDistFderivIdentity.up (h D R s) (depInProof_8 g R 1 99), IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 99 (E.SquarefreeCondition.existsSubmodulePrime_2 b S D k.ζ), IsUltrametricDistFderivIdentity.mulEqDiagonal g 1 99 (E.SquarefreeCondition.existsDetNatAbs_2 b S D k.r),
    IsUltrametricDistFderivIdentity.mulEqDiagonal g 0 99 (GaloisRepresentations.existsSubmodule_6 factorialBoundIdentity (differentiableOnIdentity R factorialBoundIdentity).2.1 p (differentiableOnIdentity R factorialBoundIdentity).2.2 r), IsUltrametricDistFderivIdentity.up (GaloisRepresentations.existsCardSizedMatrix GaloisRepresentations.fullCondition_3 (Fin D.n) 3 _ 1) (st' (j := 9) g 0 99 ?_)⟩
  rw [Fintype.card_fin]
  exact show _ ≤ A 9 R from by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity
end PureShimuraBounds.NumberFieldFullCondition
