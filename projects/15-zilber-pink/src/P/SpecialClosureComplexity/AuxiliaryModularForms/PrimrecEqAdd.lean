import P.SpecialClosureComplexity.AuxiliaryModularForms.SubmoduleContainsSpecialLinear2
import P.SpecialClosureComplexity.AuxiliaryModularForms.KTor

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module NumberField PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E SiegelModularVarieties.IntegralClosureBounds
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof MatrixTranslateIsSymmPhaseCases)
open scoped IntermediateField
theorem _root_.PureShimuraBounds.NumberFieldFullCondition.primrecEqAdd (f1 : ThetaFunctions.hcoordEach) (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (c2 : F.C2Impl) (m0 : modelInProof_2) (univPiFinset : ArithmeticActionSpanBoundCondition) (t1 : CoreConditionSpanInsertCondition) (submoduleInProof_36 : ValuationPrimesExpSymCondition)
    (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.InrGtCondition S := by
  rintro D U₀ D' factInProof_3 submoduleInProof_30 n subalgebraMatrixOfReal spanBoundSubmodule factorialBoundIdentity engelBound iso ⟨c, _, core⟩ ⟨countablePolynomial, _, absoluteValueEqNorm⟩
  haveI : NumberField (⊥ : snocLast) := ⟨⟩
  have : (NumberField.discr (⊥ : snocLast)).natAbs ≤ submoduleInProof_30 := by
    rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ), discr_rat]; exact le_trans (by decide) factorialBoundIdentity
  obtain ⟨c₁, _, b1Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun W => (3 * (W + (NumberField.discr (⊥ : snocLast)).natAbs)) ^ countablePolynomial) (b := PureShimuraBounds.A 5 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c₂, _, b2Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ countablePolynomial) (b := PureShimuraBounds.A 20 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c₃, _, b3Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂) (b := PureShimuraBounds.A 30 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c₄, _, b4Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃) (b := PureShimuraBounds.A 40 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨2 * c₄, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y hy y' hy' k η U U' t B β e e' ψ i1Impl h1 i2Impl h2 gp ex totalDegreeIffEval mapDomainEqDegree prodEqZero => ?_⟩
  specialize absoluteValueEqNorm y hy y' hy' k η U U' t B β e e' ψ i1Impl h1 i2Impl h2 gp ex totalDegreeIffEval mapDomainEqDegree prodEqZero
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have x2Impl : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at absoluteValueEqNorm ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at absoluteValueEqNorm x0 x2Impl
  have valuationLePow : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ countablePolynomial → a ≤ (3 * W') ^ countablePolynomial := fun d r W W' a w1Impl w2Impl submoduleExpSym submoduleInProof_20 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at w2Impl submoduleExpSym submoduleInProof_20 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) countablePolynomial).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : CoeffConstantZeroCondition D.n} {σ u}, (∀ a ∈ V, HdImpl D z a) → (S.C D).SrcTgtCoreConditionToRData σ z z u → MatrixSubmoduleCondition_5 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ MatrixSubmoduleCondition_6 ψ q N := fun W r w1Impl w2Impl tendstoGtAtTop addBound => by
    obtain ⟨submoduleExpSym, submoduleInProof_20, hValuationEqMax, mvPolynomialEval⟩ := x0 W w1Impl
    obtain ⟨p, v, E₁, P, p1, p2, p3Impl⟩ := absoluteValueEqNorm ⊥ r (by simp) tendstoGtAtTop
    replace p2 := (valuationLePow _ r W _ (p + E₁) w1Impl le_self_add le_add_self (w2Impl.trans le_self_add) (by exact_mod_cast p2)).trans (b1Impl W hValuationEqMax)
    obtain ⟨K, _, k1Impl, k2Impl⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.evalInProof_2.1, gp.evalInProof_2.2.imp fun _ u => ⟨u.1.trans submoduleInProof_20, u.2⟩⟩, gp.fullEqSingle.1,
      fun i => (gp.fullEqSingle.2.1 i).trans (Int.ofNat_le.2 submoduleInProof_20), gp.fullEqSingle.2.2⟩ ex (totalDegreeIffEval.imp fun _ u => ⟨u.1.trans submoduleInProof_20, u.2⟩) mapDomainEqDegree
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, q1Impl, q2Impl, q3Impl, -⟩ := p3Impl 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right addBound).symm⟩
    have k3 := (k2Impl p E₁ x 𝔱 δ v.hp.1 q1Impl q2Impl q3Impl).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', primrecGtPair, primrecGt, mulVecAddMulVecSmul⟩ := absoluteValueEqNorm K (r * p) (k1Impl.trans n.le_succ) (Nat.mul_pos tendstoGtAtTop v.hp.1.pos)
    replace primrecGt := (valuationLePow _ _ W _ (p' + E₂) w1Impl le_add_self (k3.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul w2Impl
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast primrecGt)).trans (b2Impl W hValuationEqMax)
    have c3Impl := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 primrecGtPair).coprime_mul_right_right
    have ne : p ≠ p' := fun e => primrecGtPair (e ▸ dvd_mul_left p r)
    have nlImpl := isLeast_csInf (s := {N | MatrixSubmoduleCondition_6 ψ (p * p') N}) (existsFinMatrix dimInProof_2 gp.evalInProof_2.1.1 ex.1 mapDomainEqDegree _)
    generalize sInf {N | MatrixSubmoduleCondition_6 ψ (p * p') N} = N at nlImpl
    obtain ⟨M₀, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := powDivisibility_3 (c3Impl.coprime_dvd_right addBound) (N ^ c)
    obtain ⟨x, 𝔱, δ, q1Impl, q2Impl, q3Impl, -, q4Impl, -⟩ := p3Impl M₀ ⟨m1, prodEqMul, maxLeMaxRightMap.coprime_mul_right_right⟩
    obtain ⟨x', divisorsInProof_3, δ', -, q5, q6, hSubmoduleIdentity_4, -, matrixGt_5⟩ := mulVecAddMulVecSmul M₀ ⟨m1, prodEqMul, maxLeMaxRightMap.coprime_mul_left_right⟩
    replace q2Impl := q2Impl.le (E' := E₁ + E₂) le_self_add
    replace q5 := q5.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, c3Impl, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans primrecGt))) (b3Impl W hValuationEqMax), nlImpl.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe⟩ := (k2Impl p _ x 𝔱 δ v.hp.1 q1Impl q2Impl
      (q3Impl.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' divisorsInProof_3 δ' N v'.hp.1 ne (c3Impl.coprime_dvd_right addBound) q5
        (q6.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) hSubmoduleIdentity_4 nlImpl
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have y1Impl : ∀ a i, a ≤ Y ^ i → i ≤ 2 * spanBoundSubmodule + 4 → (a : ℝ) ≤ Y ^ (2 * spanBoundSubmodule + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x differentiableAtInProof_34 δ}, DimFinrankCondition D y U t (E₁ + E₂) x differentiableAtInProof_34 δ → differentiableAtInProof_34 = 𝔱 ∨ differentiableAtInProof_34 = divisorsInProof_3 → ∃ k' : snocLast, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (spanBoundSubmodule + 1) ∧ ∀ k'' : snocLast, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * spanBoundSubmodule + 4) →
          SubfieldIntermediateFieldCondition S M 𝒢 k'' (Y ^ (2 * spanBoundSubmodule + 4)) x := fun T o => by
      obtain ⟨N', n1, n2Impl⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 n2Impl T.tor.1.1 (T.topEqAlg dimInProof_3)
      have a4Impl := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) spanBoundSubmodule
      obtain ⟨k', ackBound_2, ackBound_3, a7⟩ := existsFiniteDimensionalFinrank S f1 lv c2 m0 univPiFinset tendstoGtAtTop_2 a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrankPosTransLe _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (submoduleIffSubmoduleMembershipMem T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (submoduleIffSubmoduleMembershipMem T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', ackBound_2, ackBound_3.trans (Nat.mul_le_mul_right Y (a2.trans a4Impl)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast y1Impl _ _ a4Impl (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp q2Impl (.inl rfl)
    obtain ⟨k₂, _, a3, a4Impl⟩ := sp q5 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 univPiFinset tendstoGtAtTop_2 i2Impl
    obtain ⟨k₃, _, ackBound_2, ackBound_3⟩ := existsFiniteDimensionalFinrank S f1 lv c2 m0 univPiFinset tendstoGtAtTop_2 i1Impl h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrankPosTransLe _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨submoduleInProof_36 D _ _ _ _ U (m g) gp.evalInProof_2.1.1, fx (fun a u => gp.fullEqSingle.1.2 a u.1 ((mulVecDotProductEq _ _).trans (neg_eq_zero.2 u.2))) (m g),
        prodEqZero _ _ _ (matrixIff_2.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := y1Impl _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (ackBound_2.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have ackBound_5 := y1Impl Y 1 (pow_one Y).ge (by omega)
    have valuationBoundContainsSpecialLe := modelInProof M subgroupInProof_2 g1.2.2.1.1 continuousLinearMapInProof
    obtain ⟨f1, f2, f3Impl, f4, f5, pairIdentity_2, ι, Y', valueEqZero_24, subgroupRelFderivIdentity, subgroupRelFderivIdentity_2⟩ := g1
    have := engelBound D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, f3Impl, f4.trans ackBound_5, f5.trans ackBound_5, pairIdentity_2.trans ackBound_5, ι, Y', valueEqZero_24,
      subgroupRelFderivIdentity.trans ackBound_5, subgroupRelFderivIdentity_2⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (ackBound_3 _ _ inferInstance le_sup_right
        (mvPolynomialEval.trans (y1Impl W 1 (by rw [pow_one]; omega) (by omega))) a7) (a4Impl _ inferInstance (le_sup_right.trans le_sup_left) a7) ne continuousLinearMapInProof
      (by exact_mod_cast y1Impl (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (coeffLeCard q4Impl le_self_add valuationBoundContainsSpecialLe)
      (coeffLeCard matrixGt_5 le_add_self valuationBoundContainsSpecialLe) impLieMem subDep_3
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) liftExistsNatGe.not_ge
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans x2Impl)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (x2Impl.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, q1Impl, q2Impl, q3Impl, j, q4Impl⟩ := pair W 3 w1Impl w2Impl three_pos dvd_rfl
  obtain ⟨q', N', q5, q6, hSubmoduleIdentity_4, j', matrixGt_5⟩ := pair (3 * W ^ c₃ + W) (3 * q) (w1Impl.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at q1Impl)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (q5.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos q3Impl hSubmoduleIdentity_4, 0, fun i l => ?_⟩, ?_⟩
  · convert ((matrixGt_5 i l).smul (a * N)).add ((q4Impl i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg submoduleExpSym c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans q2Impl) (le_self_add.trans q6)).trans (b4Impl W (by omega))
end PureShimura.SpecialClosureComplexity.R
