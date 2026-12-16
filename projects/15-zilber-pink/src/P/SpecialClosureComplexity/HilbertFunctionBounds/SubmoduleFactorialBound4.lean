import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModPolynomialIdentity
import P.SpecialClosureComplexity.HilbertFunctionBounds.TotalDegreeSmulLeMemSup
import P.SpecialClosureComplexity.HilbertFunctionBounds.StatementEqProofType

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 RankMatrixCondition)
open GaloisActionOnPoints.CosAddSinAddTheory (subsemiringDepIffMvPolynomial)
variable {D : Dt}
theorem submoduleBound_108 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (sz : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) (polynomialMvPolynomial : PureShimuraBounds.NumberFieldFullCondition.CardConditionSpanBoundCondition S D D.n submoduleInProof_30) (c : InvariantKernel.PlaceValuationIdentityCondition D) :
    ∃ w r z, ∃ Δ ≤ PureShimuraBounds.A 9 submoduleInProof_30, RankMatrixCondition D 3 w (r := r) z Δ := by
  have := PureShimuraBounds.ValInvImpTheory.detBound_2 factorialBoundIdentity sz
  obtain ⟨_, _, _, _, h⟩ := polynomialMvPolynomial
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((isKillingDistinct D.L ℤ).det.natAbs + 3) 3 c.cut.existsMvPolynomialIdeal.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) matrixEqOne).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, e⟩
theorem submoduleFactorialBound_3 (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (evalEqSuccAbove : BaseVarSubMembershipCondition) (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.ContainsSpecialLinearAlgCondition S := by
  intro fr D submoduleInProof_30 cr totalDegreeEqElim polynomialMvPolynomial
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  have := totalDegreeEqElim.sz.1
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  obtain ⟨w, r, z, Δ, _, E⟩ := submoduleBound_108 factorialBoundIdentity totalDegreeEqElim.sz polynomialMvPolynomial cr
  obtain ⟨c, PP, re, -, leCiSupBddAboveRangeLe, -⟩ := PureShimuraBounds.NumberFieldFullCondition.B.polynomialIdentity totalDegreeEqElim.red
  obtain ⟨c1, _, existsIsUnitFactorial_2⟩ := totalDegreeEqElim.subgroupZModEqSingle
  obtain ⟨c2, _, el⟩ := totalDegreeEqElim.existsLeNatAbs
  obtain ⟨c3Impl, _, fx⟩ : ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.subgroupZModSubmoduleCondition_2 D.n 1 c := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, (fr D.n).2.2.2.2 1⟩
  obtain ⟨s, _, hs⟩ := PureShimuraBounds.NumberFieldFullCondition.B.natAbsLeS factorialBoundIdentity totalDegreeEqElim.sz
  obtain ⟨Y, hY, pYImpl⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (submoduleInProof_30 * T ^ 2 + D.n + 2) ^ c1) ∧ HFCondition Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow⟩
  have : Y 2 ≤ PureShimuraBounds.A 9 submoduleInProof_30 := by rw [hY]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  obtain ⟨e, analyticAtInProof, he⟩ := PureShimuraBounds.ValInvImpTheory.powBoundInProof_273 (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ c3Impl)
    (by repeat' first | exact pYImpl | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow)
  refine ⟨e, analyticAtInProof.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun y U B M o de matrixInProof_6 M0 M3Impl => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ
  refine subMembership_22 cn mulBoundInProof lv mulVecLinArithmeticAction hγ (addBound_3 D U y o).2.2.2.1 ?_
  replace o := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1
  replace de := TorCondition.mulVecLinInProof g de
  replace matrixInProof_6 : PureShimura.E.CoreConditionGeneralPosition D (U.map (algebraMapIffMul γ).mulVecLin) := matrixInProof_6.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : idealIdentity ℚ γ *ᵥ idealIdentity ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]
    rw [← aevalGtEval g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [aevalGtEval g]
  generalize U.map (algebraMapIffMul γ).mulVecLin = U at o de matrixInProof_6
  generalize arithmeticAction γ y = y at o hr
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := gen addBound_3 o matrixInProof_6
  obtain ⟨t, x, m, p, n, b⟩ := existsIsUnitFactorial_2 U y _ _ G o (FiniteDimensionalMatrixCondition.mono (leCiSupBddAboveRangeLe P hP U y B hr o de).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, n2Impl, toNNRealSubmodule, -, powBoundInProof_3⟩ := (el x m.1 t _ (polynomialNeEval p)).2 (FiniteDimensionalMatrixCondition.valuationLePow b fun i => FiniteDimensionalMatrixCondition.valuationLePow (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := toNNRealSubmodule.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨n2Impl, toNNRealSubmodule, evalIdentity_81 (fun b => (powBoundInProof_3 b).2) (polynomialNeEval p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ linearMapKer (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [linearMapKer, sub_mulVec, sub_eq_zero]) (powBoundInProof_3 b)
  obtain ⟨l1, l2Impl⟩ := matrixEqCard addBound_3 dimInProof_3 ((dimInProof_3 D U y o).1 x m).1 p (submoduleSpanInduction (d2 0).1) z fun b q => continuousLinearMapInProof _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [endInProof_3, ← l1, ← l2Impl] at k
  rw [Fin.sum_univ_one] at d1
  refine arithmeticInProof_99 (evalEqSuccAbove D w r _ Δ M _ y x _ E M0 M3Impl (addBound_3 D U y o).2.2.2.1 ⟨m.1, submoduleIff_2.2 (cenBound le_rfl) m.2⟩
    (arithmeticInProof_99 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr
end PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
namespace PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 countImpl)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : Dt}
theorem cardLeSubmoduleSubmodule {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) (_ : D.n ≤ submoduleInProof_30)
    (smImpl : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.submoduleMvPolynomial_6 D c) {Cb : ℝ} (_ : ⌈Cb⌉₊ ≤ submoduleInProof_30) (c : ℝ) : ∃ k ≤ PureShimuraBounds.A 20 submoduleInProof_30, ∀ P P', PureShimuraBounds.NumberFieldFullCondition.B.subgroupZModPowBound D P c submoduleInProof_30 → PureShimuraBounds.NumberFieldFullCondition.B.subgroupZModPowBound D P' c submoduleInProof_30 →
    PureShimuraBounds.NumberFieldFullCondition.B.subgroupZModPolynomialIdentity D P P' c Cb → PureShimuraBounds.NumberFieldFullCondition.B.subgroupZModPolynomialIdentity D P' P' c Cb → ∀ y U (B : ℕ), D.KillingFormToSubmoduleCondition P c y → D.valuationPrimes U y → D.MatrixSubmoduleCondition U B →
    ∃ S : Finset (MatrixMvPolynomialCondition D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.submoduleSubmodule (D.cenImpl U) y, ∀ γ ∈ D.subMembership 3, AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x →
      |lamNeZero_2 D t t| ≤ B → D.KillingFormToSubmoduleCondition P' c (arithmeticAction γ x) → arithmeticAction γ x ∈ S := by
  obtain ⟨a, _, ha⟩ := smImpl
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  obtain ⟨k, kl, hk⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 ((2 * (C submoduleInProof_30 * (((C submoduleInProof_30 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈Cb⌉₊ * (.X + 1) + C ⌈Cb⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk kl
  simp only [Fintype.card_prod, Fintype.card_fin] at kl
  refine ⟨k, kl.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun P P' h1 h2 h3 h4 y U B r tiImpl d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, optionEquivLeftEqPolynomial, -⟩ := addBound_3 D U y tiImpl.1
  obtain ⟨s, v, idealSpan, -⟩ := h1 U y B r tiImpl.1 d
  obtain ⟨N, nb, totalDegreeEqElim⟩ := (ha (D.cenImpl U) _ ((ha U _ s).2 ⊥ (show (⊥ : CoeffConstantZeroCondition D.n) ≤ _ from bot_le)).2).1 y optionEquivLeftEqPolynomial
  obtain ⟨S, S1, S2Impl⟩ := countImpl (submoduleInProof_30 * N ^ 2 + ⌈Cb⌉₊ * (B + 1) + ⌈Cb⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : MatrixMvPolynomialCondition D.n ℝ) => ∃ V t, D.SubSubmoduleCondition V p ∧ D.AddSubmonoidFormIsHomogeneousData V N (of fun i j => d (0, i, j)) ∧
      AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - matrixInProof_33 (of fun i j => d (2, i, j)) *ᵥ y ∈ submoduleInProof_2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a4Impl, ackBound_2⟩ ⟨V', t', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩
    obtain rfl := le_antisymm (idealBound a2 a1 fun _ => (b2Impl.2 _).1) (idealBound b2Impl b1Impl fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (injectiveLieAlgebra D.mem
      (by rw [matrixSumApplyEq, matrixSumApplyEq, a4Impl, b4Impl] : ad D.L ℚ (zeroLocusGt t) = ad D.L ℚ (zeroLocusGt t'))) i)
    refine xEqY_17 dimInProof_3 b1Impl ⟨a1.1, ((submoduleInProof_2 V).smul_mem_iff (valuationBound_7 idealSpan).ne').1 ?_⟩ a3 b3Impl
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackBound_2 pointSubmoduleLePow)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g ((dimInProof_3 D _ y optionEquivLeftEqPolynomial).1 x m).1).1
  obtain ⟨-, v', hSubringEqIdealSpan, b1Impl⟩ := h2 _ _ N r' o' (TorCondition.mulVecLinInProof g totalDegreeEqElim)
  have p' := mulVecLinArithmeticAction_2 g pi
  have b2Impl := h4 _ _ _ _ (B + 1 : ℕ) r' r' (equivPerm_3 (polynomialNeEval p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← traceIdentity, ← lamNeZero_2, convRhsMulVecMulVecEq g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have b3Impl := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [mulIdentity_21, mulIdentity_21, transpose_mul, mul_assoc, matrixIdentity_77 g, ← mul_assoc, primrecGtPair idealSpan (valuationPrimesMulVecLin tiImpl m).1, ← mul_assoc]
    refine congrArg (· * _) (mvPolynomialIdentity_4 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, TorCondition.traceIdentity_2, TorCondition.traceIdentity_2, TorCondition.matrixIdentity_241 (addBound_3 D _ y optionEquivLeftEqPolynomial).2.2.2.1 m.2
      (submoduleIff_2.2 (cenBound le_rfl) (valuationEqOne_3 idealSpan b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact primrecGt idealSpan tiImpl.1)
  refine S2Impl (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hSubringEqIdealSpan, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1Impl i j).trans (Nat.cast_le.2 (by omega)), (ofRealIdentity_6 (b2Impl i j)).trans (Nat.cast_le.2 (by omega)),
      (ofRealIdentity_6 (b3Impl i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := mulEqZero tiImpl.1 (valuationEqOne_3 idealSpan (y - u)) fun z k => (subInProof_7 idealSpan _ k).trans (mul_eq_zero_of_right _ ((traceIdentityTraceMulCommEq _ _).trans
      (((oneLtLog D).2 y tiImpl.1.1).2.2 U ((dimInProof_2 D U y).2 tiImpl).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, p3Impl idealSpan tiImpl.1 hu] at e
    change (B : ℝ) • matrixInProof_33 γ.1 *ᵥ x - matrixInProof_33 (γ.1 * v) *ᵥ y ∈ _
    rw [mulIdentity_21, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact TorCondition.arithmeticActionMemSubmodule (Submodule.smul_mem _ _ (add_mem m.2 hz))
theorem submoduleFactorialBound_4 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (c2 : F.C2Impl) (m0 : modelInProof_2) (c1 : MvPolynomialAlgebraicNumbers) (addBound_2 : TorsionValuationSubringCondition) (mapMulMulNeZeroEq : ValuationPrimesExpSymCondition)
    (oneLtLog : MvPolynomialSubgroupCondition) (prodEqZero : SubgroupZModCondition) (pc : submoduleInProof_14) (subgroupZMod_3 : SubringSubmoduleConditionCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.SubringSubgroupCondition S := by
  classical
  intro D submoduleInProof_30 totalDegreeEqElim
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  obtain ⟨c, PP, re, _, leCiSupBddAboveRangeLe, Cb, cbImpl, bs⟩ := PureShimuraBounds.NumberFieldFullCondition.B.polynomialIdentity totalDegreeEqElim.red
  obtain ⟨K, _, t3Impl⟩ := cardLeSubmoduleSubmodule factorialBoundIdentity lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction oneLtLog totalDegreeEqElim.sz.1 totalDegreeEqElim.smImpl cbImpl c
  obtain ⟨e, el, he⟩ := PureShimuraBounds.ValInvImpTheory.evalLePow_5 (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun y k₀ U t x B hk tiImpl de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have hIsIntegralEqMapOfCompEq := (mulVecLinArithmeticAction D D _ U y ((lv D 3).2 γ g) tiImpl.1).2.2.2.2 tiImpl
  rw [TorCondition.matrixEqArithmeticAction] at hIsIntegralEqMapOfCompEq
  choose! Q countableAlgebraicNumbers hQ using fun P' (h' : P' ∈ PP) => t3Impl P P' (leCiSupBddAboveRangeLe P hP) (leCiSupBddAboveRangeLe P' h') (bs P hP P' h') (bs P' h' P' h') _ _ B hr hIsIntegralEqMapOfCompEq (TorCondition.mulVecLinInProof g de)
  obtain ⟨k₁, i₁, d₁⟩ := (univPiFinset D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (univPiFinset D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, sigmaInProof, comapIffValuation, -⟩ := existsSubmoduleSubmoduleCen addBound_3 dimInProof_2 c2 m0 c1 addBound_2 mapMulMulNeZeroEq m tiImpl h
    obtain ⟨t', p, q⟩ := subgroupZModIdentity_6 m0 prodEqZero pc subgroupZMod_3 mv (k D v' v sigmaInProof.symm U U comapIffValuation).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (TorCondition.aevalMemO g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' _ _ (aevalGtEval g ▸ (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g (addBound_3 D U y tiImpl.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (aevalGtEval g ▸ mulVecLinArithmeticAction_2 g p) (by rwa [convRhsMulVecMulVecEq g, q]) r⟩, _, TorCondition.arithmeticActionIdentity β γ x' ▸
        ((m0 D (linExpSym _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (countableAlgebraicNumbers P' h').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) le_rfl)))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => dimEqDim lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction c2 m0 c1 addBound_2 mapMulMulNeZeroEq m m' tiImpl h⟩
end PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
