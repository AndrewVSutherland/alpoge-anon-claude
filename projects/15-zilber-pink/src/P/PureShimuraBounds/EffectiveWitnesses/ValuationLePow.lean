import P.PureShimuraBounds.EffectiveWitnesses.MatrixSymCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CutPair
import P.PureShimuraBounds.EffectiveWitnesses.LieTop
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.ZariskiClosureBounds.IsIntegralLeadingCoeffSmulCoeNnnorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulLeftRightNsmulMemTheory
open Matrix Finset PureShimura.L
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition MatrixRankEvalDistinctSpanData matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition submonoidInProof_5 CutOutInWeightImpl KInProof)
open InvariantKernel.A FixedLocusForms FixedLocusForms.Bc
open FixedLocusForms.TraceFormEmbeddings hiding M
open PureShimuraBounds (subalgebraInProof_3 IsAlgebraicSubringCondition matrixInProof_38)

def ContainsSpecialLinearSubalgebra_2 : Prop := ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n R, PureShimuraBounds.ContainsSpecialLinearImpl R → n ≤ R → m₀ ≤ R → Dt.n D₀ ≤ R →
  (∀ k, subalgebraInProof_3 R (ρ₀ k)) → subalgebraInProof_3 R a₀ → subalgebraInProof_3 R φ₀ → subalgebraInProof_3 R φ₁ → CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ →
  MatrixRankEvalDistinctSpanData D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeightImpl H₀ y' s₀ → MatrixRankEvalDistinctSpanData H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ CommuteIsHomogeneousCondition ρ₀ a₀ φ₀, b * matrixInProof_8 e₁ = matrixInProof_8 e₁ * b) →
  PureShimuraBounds.ComplexityBounds.SubmonoidSubalgebraCondition R ρ₀ matrixInProof_953 a₀ (aevalIff_2 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∃ c ≤ PureShimuraBounds.A 23 R, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e X q → SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e X → submonoidInProof_4 D X α →
    l * α = α * t i → subringInProof_7 ρ ψ a (matrixInProof_6 α) (e i) e' → DenMatrixCondition X e' → MatrixRankEvalDistinctSpanData D l H φ (aevalIff_2 (α * ι) c₀) → DenMatrixCondition 1 φ → φ * ι' = α * ι * φ₀ →
    PrimeMatrixCondition H₀ H ι' X X → matrixInProof_7 H ι' s₀ s → KInProof H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : FlipCondition m ℤ) A, 0 < N →
      A = (fun x => aevalIff_2 φ x + aevalIff_2 (α * ι) c₀) '' W.subgroupRingAut H (matrixInProof_6 l') → ∀ x ∈ A, ∀ x' ∈ A, expSym (d * N) g 1 → (SubgroupZModCondition.isAlgebraicIff g)ᵀ * ψ * SubgroupZModCondition.isAlgebraicIff g = ψ →
      SubgroupZModCondition.isAlgebraicIff g * (1 - e') = 1 - e' → matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g) * (Jy ρ z x * matrixInProof_6 e') = Jy ρ z x' * matrixInProof_6 e' * matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g) →
      ∃ γ ∈ D.subMembership N, isAlgebraicIff γ * l = l * isAlgebraicIff γ ∧ arithmeticAction γ '' A = A ∧ arithmeticAction γ x = x' ∧
        ∀ y, aevalIff_2 l y = y → matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g) * (Jy ρ z y * matrixInProof_6 e') = Jy ρ z (arithmeticAction γ y) * matrixInProof_6 e' * matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff g)

theorem matrixInProof_186 {R : ℕ} {q : ℚ} (h : IsAlgebraicSubringCondition R q) : matrixInProof_38 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.fderivIdentity p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.den p1 c' e']
theorem ContainsSpecialLinearCharZero (k R : ℕ) : SiegelOptimalBounds.E k R ≤ PureShimuraBounds.A k R := by
  have t : ∀ x j, SiegelOptimalBounds.iteratedTower j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [SiegelOptimalBounds.addEqPow, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [SiegelOptimalBounds.addIdentity_47, PureShimuraBounds.ValInvImpTheory.addEqAck]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (SiegelOptimalBounds.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
theorem factorialBound_58 {Q c n m : ℕ} (g : PureShimuraBounds.ContainsSpecialLinearImpl Q) (h : c ≤ SiegelOptimalBounds.E 22 Q) (u : n ≤ Q) (v : m ≤ Q) :
    (c.factorial + Q.factorial + 2 * (m * n) + 2 + 2) * (n + 9) * 2 * c * 13 ≤ PureShimuraBounds.A 23 Q :=
  (SiegelOptimalBounds.polynomialIdentity_2 g (SiegelOptimalBounds.Le.mono (j := 10) (.mul (.mul (.mul (.mul (.add (.add (.add (.add (.primrecGtFactorial (.subInProof_2 h)) (.primrecGtFactorial (.subInProof_2 (SiegelOptimalBounds.rBound 22 Q))))
    (.mul .ackBound (.mul (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 22 v)) (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 22 u))))) .ackBound) .ackBound) (.add (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 22 u)) .ackBound)) .ackBound) (.subInProof_2 h))
    .ackBound))).trans (ContainsSpecialLinearCharZero 23 Q)
section
variable {D H H' : Dt} {m Q : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a f : FlipCondition m ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {Ψ toAffinePoint_50 : FlipCondition m (MvPolynomial (Fin m × Fin m) ℚ)}
variable (ρ ψ a f φ φ') in
abbrev modularFormAdjoin := modularFormInProof ψ a f (Algebra.adjoin ℚ (subgroupInProof_8 ρ a φ)) (Subalgebra.centralizer ℚ (subgroupInProof_8 ρ a (φ * φ'))) ![LinearMap.range (powIdentity_18 ρ),
  LinearMap.range (powIdentity_18 ρ ∘ₗ (φ * φ').mulVecLin)]
def valuationLePow {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
theorem subgroupDecayLog {y : MatrixMvPolynomialCondition D.n ℝ} (F : modularFormAdjoin ρ ψ a f φ φ' toAffinePoint_50) (hΨ : valuationLePow (fun U : submonoidInProof_5 ρ ψ a y (φ * φ') f => U.ext) Ψ) : modularFormAdjoin ρ ψ a f φ φ' Ψ := by
  refine ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, fun g g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog => ?_⟩
  have sk := F.fx.sk
  have subalgebraMatrixGt := F.eeImpl.2.2
  have cm : ∀ {H : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ a φ) ↔ matrixInProof_8 b ∈ CommuteIsHomogeneousCondition ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map injectiveInProof_40⟩).trans stabIff.symm
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hΨ g _ rfl (sk.aevalIdentity.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (matrixInProof_8 f, matrixInProof_8 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (matrixInProof_8 f, matrixInProof_8 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (continuousLinearMapInProof _ (mul_mem (mul_mem subalgebraMatrixGt r) subalgebraMatrixGt) (by simp only [← mul_assoc, F.eeImpl.1, mul_assoc _ f f])).eq)
    (xMemSubmodule_5 (stabIff.1 r))) subgroupInProof_2 decayLog
  refine ⟨h1, h2, sk.aevalIdentity.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (matrixInProof_8 1 *ᵥ fun i => x i)
    rw [matrixEqPowIdentity, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, powIdentityIdentity i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := h6Impl fun i => x i
  rw [matrixEqPowIdentity] at r
  exact ⟨_, algebraMapMemW (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem existsReplaceContainsSpecialLinear (lin : MatrixContainsSpecialLinearCondition_4) (g : PureShimuraBounds.ContainsSpecialLinearImpl Q) (mQ : m ≤ Q) (matrixLog_2 : D.n ≤ Q) (hQ : H.n ≤ Q) (hQ' : H'.n ≤ Q) (subalgebraInProof_270 : ∀ k, subalgebraInProof_3 Q (ρ k)) (mulBoundInProof : subalgebraInProof_3 Q a)
    (subalgebraInProof_272 : subalgebraInProof_3 Q φ) (subalgebraInProof_276 : subalgebraInProof_3 Q φ') (starIdentity_2 : subalgebraInProof_3 Q f) (insertSubring : ∀ i j, PureShimuraBounds.matrixInProof_9 Q (Ψ i j)) (F : modularFormAdjoin ρ ψ a f φ φ' Ψ)
    (hS : B a = Algebra.adjoin ℚ (insert a (Set.range ρ))) : ∃ c ≤ SiegelOptimalBounds.E 22 Q, valuationLePow (fun _ : True => commuteIdentity_2 F hS) c := by
  replace g : SiegelOptimalBounds.ContainsSpecialLinearImpl Q := g
  have z : ∀ {α β : Type} {x : Matrix α β ℚ}, subalgebraInProof_3 Q x → ValuationMatrixCondition 0 Q x := fun h i j => matrixInProof_186 (h i j)
  have s : ∀ {H : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, ValuationMatrixCondition 1 Q φ → ∀ i, ValuationMatrixCondition 4 Q (powIdentity_18 ρ (φ *ᵥ Pi.single i 1)) := fun h i => by
    rw [mulVec_single_one]
    exact (scaleRootsIffEval g matrixLog_2 fun k => specialisesElim g (PureShimuraBounds.B.ProjectiveVarietiesCondition_4.smul (h.mvPolynomialIsHomogeneous_2 k i) ((z (subalgebraInProof_270 k)).mono (l := 1)).mvPolynomialIsHomogeneous_2)).mono
  have prodEqMul : SiegelOptimalBounds.Le 1 Q (m * m) := .mul (.subInProof_2 mQ) (.subInProof_2 mQ)
  have powBoundInProof_3 : m * m ≤ SiegelOptimalBounds.E 4 Q := SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin g prodEqMul.mono)
  have a4Impl : ValuationMatrixCondition 4 Q a := (z mulBoundInProof).mono
  have e : subgroupInProof_8 ρ a (φ * φ') = Set.range fun o : Option (Fin H'.n) => o.elim a fun i => powIdentity_18 ρ ((φ * φ') *ᵥ Pi.single i 1) := by
    rw [Option.range_eq]; rfl
  rw [← SiegelOptimalBounds.addIdentity_3 18 4]
  refine commuteIdentity_3 (g.E 4) powBoundInProof_3 lin F hS (Set.forall_mem_insert.2 ⟨a4Impl, Set.forall_mem_range.2 fun k => (z (subalgebraInProof_270 k)).mono (l := 4)⟩)
    (Set.forall_mem_insert.2 ⟨a4Impl, Set.forall_mem_range.2 (s (z subalgebraInProof_272).mono)⟩) ?_ ((z starIdentity_2).mono (l := 4)) fun i j k =>
      SiegelOptimalBounds.cardLeMinpoly 4 (matrixInProof_186 ((insertSubring i j).2 k)).2
  rw [e]
  exact fun x => xMemSubmodule (g.E 4) powBoundInProof_3 lin (SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin g (SiegelOptimalBounds.Le.mono (j := 2) (.mul (by
    rw [Fintype.card_option, Fintype.card_fin]; exact .add (.subInProof_2 hQ') .ackBound) prodEqMul))))
    (by exact Option.forall.2 ⟨a4Impl, s (houseBound_3 g ((Fintype.card_fin _).trans_le hQ) (z subalgebraInProof_272) (z subalgebraInProof_276))⟩)
end

set_option maxHeartbeats 1000000 in
theorem matrixLogMulBound (lin : MatrixContainsSpecialLinearCondition_4) (pos : MatrixPosDefCondition_3) (ld : SubsemiringDepMatrixCondition_5) : ContainsSpecialLinearSubalgebra_2 := by
  rintro D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n Q g₀ hMulLeQ mQ matrixLog_2 subalgebraInProof_270 mulBoundInProof subalgebraInProof_272 subalgebraInProof_276 d₀ σ₀ cut σ₁ eeImpl hc ⟨U, starIdentity_2, Ψ, insertSubring, hΨ⟩
  have p₀ := d₀.pair.1
  have U₀ := (evalIdentity σ₀).comp (evalIdentity σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.evalDistinct.superset ⟨cut.existsMvPolynomialIdeal.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨_, f⟩, hS, iso, fa⟩ := xEqZero d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (evalIdentity σ₀) (σ₀.evalDistinct.subset ⟨y', cut.existsMvPolynomialIdeal.2.2.2, rfl⟩).1 hc U
  replace f := subgroupDecayLog (y := y₀) f hΨ
  have h0 : H₀.n ≤ Q := σ₀.hom.2.1.ge.trans ((rank_le_height φ₀).trans matrixLog_2)
  obtain ⟨c, subalgebraMatrixOfReal, c0, core⟩ := existsReplaceContainsSpecialLinear lin g₀ mQ matrixLog_2 h0 (σ₁.hom.2.1.ge.trans ((rank_le_height φ₁).trans h0)) subalgebraInProof_270 mulBoundInProof subalgebraInProof_272 subalgebraInProof_276 starIdentity_2 insertSubring f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.existsMvPolynomialIdeal.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨uniformPointsSucc, hValuePos_49, hda, hFactorial_3⟩ : ∃ uniformPointsSucc : ℕ, 0 < uniformPointsSucc ∧ (∀ i : Fin m₀ × Fin m₀, ∃ z : ℤ, uniformPointsSucc • a₀ i.1 i.2 = z) ∧ uniformPointsSucc = Q.factorial :=
    ⟨_, Q.factorial_pos, fun i => factorialEqZ (matrixInProof_186 (mulBoundInProof _ _)).2, rfl⟩
  have CardBoxCondition := f.le.2.1
  have eCImpl : e₀ i ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, mulIdentity_467 σ₀])⟩
  refine ⟨(c.factorial + uniformPointsSucc + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, hFactorial_3 ▸ factorialBound_58 g₀ subalgebraMatrixOfReal hMulLeQ mQ, ?_⟩
  clear g₀ subalgebraMatrixOfReal hFactorial_3
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn toAffinePoint ex R ⟨infinitePlaceInProof, hκ, hm⟩ ⟨hInjectiveIdentity_3, valuationCondition_96, -⟩ hl ⟨A, submoduleSubfield_3, eA⟩ de σ polynomialDerivative_8 hφ hToBlocks ex' ⟨β, hAlgebraicIndependentEqOfComp, hβ⟩
  have p := R.pair.1
  have sk := atTopMemSubMembership p
  obtain ⟨H', φ', ι'', σ', -, hφ', hRankLeHeight, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) hToBlocks
    (fun _ => ex' j) hAlgebraicIndependentEqOfComp hβ
  have U' := (evalIdentity σ).comp (evalIdentity σ')
  obtain ⟨h, submoduleInProof_71, A', rStrictBound_2, hh, isAdicCompleteIdeal_2⟩ := finrankEqGenus p (evalIdentity σ) _ hAlgebraicIndependentEqOfComp.2.1
  have memOfValuationLeOne := liftIdentity_2 rStrictBound_2 submoduleSubfield_3
  have cardInProof_2 : A * up ℝ (e i) * ringHomEqSupport ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (mulIdentity_504 p submoduleSubfield_3).2.1, mul_one]; rfl)
  have cr := cardInProof_2 ▸ existsMonicNatDegree p hInjectiveIdentity_3 hl submoduleSubfield_3
  have MulIdentityMvPolynomialCondition : A' * A * up ℝ (e i) * ringHomEqSupport ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (ringHomEqSupport ψ A), cardInProof_2, ← mul_assoc,
      ← (isAdicCompleteIdeal_2 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← mulIdentity_4, mulIdentity_467 σ])).eq, mul_assoc, (mulIdentity_504 p rStrictBound_2).2.1, mul_one]
  generalize A' * A = P at memOfValuationLeOne MulIdentityMvPolynomialCondition
  obtain ⟨colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff⟩ := mulIdentity_504 p memOfValuationLeOne
  obtain ⟨κ, toSubringInProof, submatrixEqMul⟩ : ∃ κ : FlipCondition m₀ ℚ →ₗ[ℚ] FlipCondition m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = infinitePlaceInProof ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨infinitePlaceInProof.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg infinitePlaceInProof (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have k1Impl : κ 1 = 1 := (submatrixEqMul (one_mem _)).trans (map_one infinitePlaceInProof)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [submatrixEqMul r, submatrixEqMul s, submatrixEqMul (mul_mem r s), ← map_mul]; rfl
  have flipCondition : ∀ {x}, x ∈ B a₀ → κ (ringHomEqSupport matrixInProof_953 x) = ringHomEqSupport ψ (κ x) := fun r => by
    rw [submatrixEqMul r, submatrixEqMul (f.fx.sk.mvPolynomialNeAeval f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have hPowIdentityIdentity_3 : ∀ v, κ (powIdentity_18 ρ₀ v) = powIdentity_18 ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ powIdentity_18 ρ₀) (g := powIdentity_18 ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (submatrixEqMul (powIdentityMembership p₀ _)).trans ((hκ _).2.2.1 k (powIdentityIdentity k)))
  have botGt : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : FlipCondition m₀ ℚ → FlipCondition m ℝ, ∀ x, P * up ℝ (κ x) * ringHomEqSupport ψ P = θ x := ⟨_, fun _ => rfl⟩
  have hPowIdentityEqMatrix : ∀ v, θ (powIdentity_18 ρ₀ v) = continuousLinearMapProj_2 ρ (h *ᵥ matrixInProof_4 (α * ι) *ᵥ isAdicCompleteIdeal v) := fun v => by
    rw [← hθ, hPowIdentityIdentity_3, mvPolynomialInProof_176, subIff, mulIdentity_4, ← matrixIdentity_8, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have hSubmoduleMembership_3 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, colIdentityMemValuationSubring, one_mul]
  have realInProof_69 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (hSubmoduleMembership_3 r s).symm.trans ((congrArg θ k).trans (hSubmoduleMembership_3 s r))
  have da' : ringHomEqSupport ψ (up ℝ a) = -up ℝ a := by rw [algebraMapDetEq, iffEqNegOfAddEqZeroLeftEq p, map_neg]
  have depInProof_5 : Commute (up ℝ a) P := memOfValuationLeOne.2.1.symm
  have hCommuteEqDep : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (depInProof_5.mul_right ((toSubringInProof x).map (up ℝ))).mul_right (sk.mvPolynomialNeAeval da' depInProof_5)
  have hDa_2 : ∀ {x}, x ∈ B a₀ → ringHomEqSupport matrixInProof_953 x = x → ringHomEqSupport ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.ddImpl, algebraMapDetEq, ← flipCondition r, s, ← mul_assoc]
  have hFactorialIdentity_3 : θ (e₀ i) = up ℝ e' := by rw [← hθ, submatrixEqMul (CardBoxCondition eCImpl), (hκ _).2.2.2.1 i rfl, MulIdentityMvPolynomialCondition]
  have hValuePos_3 : ∀ v, h *ᵥ matrixInProof_4 (α * ι) *ᵥ matrixInProof_4 φ₀ *ᵥ v = matrixInProof_4 φ *ᵥ matrixInProof_4 (β * ι') *ᵥ v := fun v => by
    rw [valuationStrictBound (show _ = matrixInProof_4 φ * matrixInProof_4 ι' by rw [← mulIdentity_4, ← hφ, mulIdentity_4]), valuationStrictBound hh, mulIdentity_4, ← mulVec_mulVec]; rfl
  have hOneBound_26 : ∀ v, h *ᵥ matrixInProof_4 (α * ι) *ᵥ matrixInProof_4 (φ₀ * φ₁) *ᵥ v = matrixInProof_4 (φ * φ') *ᵥ matrixInProof_4 ι'' *ᵥ v := fun v => by
    rw [mulIdentity_4 φ₀, ← mulVec_mulVec, hValuePos_3, valuationStrictBound (show matrixInProof_4 (β * ι') * _ = matrixInProof_4 φ' * matrixInProof_4 ι'' by rw [← mulIdentity_4, ← hφ', mulIdentity_4]), mulIdentity_4, ← mulVec_mulVec]
  have mulBoundCarrier : ∀ {G G'} {W : Submodule ℝ (FlipCondition m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have integralBoundMembership_4 : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (submoduleInProof_70 x).toSubmodule, up ℝ a * up ℝ a * y ∈ (submoduleInProof_70 x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have aevalEqZero_8 : ∀ W : Submodule ℝ (FlipCondition m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (powIdentity_18 ρ₀ x) ∈ W) → ∀ v, continuousLinearMapProj_2 ρ v ∈ W := fun W k r v => by
    have := matrixMemW p (matrixInj R.cut.1) toAffinePoint (mulBoundCarrier (G' := ringHomEqSupport ψ P) depInProof_5 k) (fun x => by
      simpa only [matrixEqOne, one_mulVec, ← hθ, hPowIdentityIdentity_3, mvPolynomialInProof_176, matrixIdentity_8] using! r x) ((h * matrixInProof_6 α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, subIff, matrixEqOne, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (connectedComponentInSubsetIsClosed (mulMemSubgroup submoduleInProof_71 valuationCondition_96)).1.1, one_mulVec] at this
  have evalEqZero_30 : ∀ W : Submodule ℝ (FlipCondition m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (powIdentity_18 ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, continuousLinearMapProj_2 ρ (matrixInProof_4 (φ * φ') *ᵥ v) ∈ W := fun W k r => matrixMemW p U' hRankLeHeight k fun x => by simpa only [hPowIdentityEqMatrix, ← matrixIdentity_8, hOneBound_26] using r x
  obtain ⟨r1, b1Impl, z1Impl⟩ := totalDegreeEqElim R.den.2.1
  obtain ⟨r2, b2Impl, z2Impl⟩ := totalDegreeEqElim R.den.2.2.1
  obtain ⟨addBound, b3Impl, powMemAddSubmonoid⟩ := totalDegreeEqElim de
  choose zMod_4 b4Impl finCasesExacts using fun k => totalDegreeEqElim (R.den.1 k)
  obtain ⟨hboundaryEq, pointSubmoduleLePow, connInProof⟩ := totalDegreeEqElim ((hκ ⟨_, hS.le (nsmul_mem botGt uniformPointsSucc)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨hideal, phiInProof, connInProof_2⟩ := totalDegreeEqElim toAffinePoint.1
  obtain ⟨baseInProof_2, phiInProof_2, hDistB⟩ := totalDegreeEqElim (denIdentity polynomialDerivative_8 (denIdentity hAlgebraicIndependentEqOfComp.2.2 hToBlocks.1))
  have aevalEqZero : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.existsMvPolynomialIdeal.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have aclInProof : 0 < (isKillingDistinct D.L ℤ).det.natAbs ∧ (isKillingDistinct D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem (by
    rw [matrixInProof_58, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, q1Impl, natDegreeBound⟩ := elimPos_8 hn aevalEqZero c.factorial_pos hValuePos_49 b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof phiInProof_2 aclInProof
  have finsuppAntidiagIffDegree : ∀ {x : FlipCondition m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} mvPolynomialInProof w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one mvPolynomialInProof] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => isHomogeneousDvdCastRingHom (finCasesExacts k q (natDegreeBound (.inl k)))
  have morSubalgebraEndGt : ∀ x ∈ Λ m, q ^ 2 • ringHomEqSupport ψ x ∈ Λ m := fun x w => by
    simpa only [adjoinEqPow, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (isHomogeneousDvdCastRingHom (z2Impl q (natDegreeBound (.inr 1)))) (lam w).2.2.1) (isHomogeneousDvdCastRingHom (z1Impl q (natDegreeBound (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := finsuppAntidiagIffDegree two_ne_zero (by
    obtain ⟨w, r⟩ : uniformPointsSucc * hboundaryEq ∣ q := natDegreeBound (.inr 3)
    have := isHomogeneousDvdCastRingHom (connInProof _ (dvd_mul_right hboundaryEq w))
    rwa [← submatrixEqMul (nsmul_mem botGt uniformPointsSucc), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (natDegreeBound (.inr 7))
  have l2Impl := Nat.le_self_pow two_ne_zero q
  obtain ⟨hCorePair, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, iffEqNegOfAddEqZeroLeftEq p, R.pair.2.1⟩, k1Impl, km, flipCondition, toSubringInProof, fun x r w => aMemAdjoin R.hcAnd r.symm
    (aevalEqZero_8 _ (integralBoundMembership_4 r) fun v => hθ _ ▸ (w _ (powIdentityMembership p₀ v)).symm), fun x r => detIdentity_2 p.cm.2.2.2.1 (R.hcAnd x (Commute.of_map injectiveInProof_40 (mulIdentity_34 rfl r).symm)
      fun k => Commute.of_map injectiveInProof_40 (mulIdentity_34 (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨colIdentityMemValuationSubring, depInProof_5⟩, pow_pos q0 2, by omega, morSubalgebraEndGt,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← powIdentityIdentity (ρ := ρ₀), hPowIdentityIdentity_3]; exact cardIdentity_2 dq (connInProof_2 q (natDegreeBound (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, submatrixEqMul botGt ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) depInProof_5.symm).eq, mul_assoc, BinaryPolynomialImpl, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, hPowIdentityEqMatrix, ← matrixIdentity_8, hValuePos_3, matrixIdentity_8, matrixIdentity_8, mulVec_mulVec, ← mvPolynomialInProof_176]; exact cardIdentity_2 dq (hDistB q (natDegreeBound (.inr 5))) k⟩⟩
    ((natDegreeBound (.inr 8)).pow two_ne_zero) hθ
  have expLeNorm := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, pow_pos (pow_pos (pow_pos q0 2) c) 13, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left q1Impl 2) c) 13
  replace morSubalgebraEndGt := fun x w => finsuppAntidiagIffDegree c0.ne' (morSubalgebraEndGt x w)
  replace dq := fun k => finsuppAntidiagIffDegree c0.ne' (finsuppAntidiagIffDegree two_ne_zero (dq k))
  have contDiffAtInProof := finsuppAntidiagIffDegree c0.ne' (finsuppAntidiagIffDegree two_ne_zero (isHomogeneousDvdCastRingHom (powMemAddSubmonoid q (natDegreeBound (.inr 2)))))
  have derivationMvPolynomial : (isKillingDistinct D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((natDegreeBound (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, subalgebraMatrixGt⟩ := f.eeImpl
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam hCorePair).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have actionInProof_14 : ∀ b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (continuousLinearMapProj_2 ρ (matrixInProof_4 (φ * φ') *ᵥ v)) := fun b r =>
    evalEqZero_30 _ (integralBoundMembership_4 (hCommuteEqDep b)) fun x => realInProof_69 (CardBoxCondition r) (powIdentityMembership p₀ _) (mvPolynomialGt r x)
  have nz : continuousLinearMapProj_2 ρ (matrixInProof_4 (φ * φ') *ᵥ isAdicCompleteIdeal (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (FlipCondition m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← matrixIdentity_8, ← hOneBound_26, matrixIdentity_8, ← hPowIdentityEqMatrix, hF, ← hSubmoduleMembership_3 (powIdentityMembership p₀ _) (CardBoxCondition subalgebraMatrixGt), ← hθ, (IsUnit.of_mul_eq_one _ colIdentityMemValuationSubring).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ BinaryPolynomialImpl).mul_right_eq_zero, map_eq_zero_iff _ injectiveInProof_40] at r
    exact (one_ne_zero (congrFun (fa _ (xEqZero_23 f.fx k1Impl km (mul_mem (powIdentityMembership p₀ _) (CardBoxCondition subalgebraMatrixGt)) r)) k)).elim)
  have ofRealIdentity_13 := hF ▸ gMemA p U' (hF ▸ actionInProof_14 _ subalgebraMatrixGt) nz
  have inj : Function.Injective (continuousLinearMapProj_2 ρ) := (injective_iff_map_eq_zero _).2 fun v r => gMemA p (matrixInj R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [matrixEqOne, one_mulVec, map_one, mul_one, matrixIdentity_8] using left_ne_zero_of_mul nz)
    v (by simp [matrixEqOne, r])
  have castAddEqZero : h *ᵥ matrixInProof_4 (α * ι) *ᵥ (matrixInProof_4 φ₀ *ᵥ c₁ + c₀) = matrixInProof_4 φ *ᵥ aevalIff_2 (β * ι') c₁ + aevalIff_2 (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, hValuePos_3]
    refine congrArg _ (inj ?_)
    rw [← (mulIdentity_504 p rStrictBound_2).2.2, ← show _ = A' * continuousLinearMapProj_2 ρ (matrixInProof_4 _ *ᵥ _) from isAdicCompleteIdeal_2 _ (commuteMatrix_5 p (evalIdentity σ)), mul_assoc, (mulIdentity_504 p rStrictBound_2).2.1, mul_one]; rfl
  have totalDegreeEqTrace : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (continuousLinearMapProj_2 ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (powIdentity_18 ρ₀ x)) → Commute y (θ (powIdentity_18 ρ₀ x))) →
      Commute y (continuousLinearMapProj_2 ρ (h *ᵥ matrixInProof_4 (α * ι) *ᵥ v)) := fun r k => vMemW_3 r (W := (submoduleInProof_70 _).toSubmodule.comap
    (continuousLinearMapProj_2 ρ ∘ₗ h.mulVecLin ∘ₗ (matrixInProof_4 (α * ι)).mulVecLin)) fun x w => (hPowIdentityEqMatrix x ▸ k x w :)
  have hA : (fun x => aevalIff_2 φ x + aevalIff_2 (α * ι) c₀) '' W.subgroupRingAut H (matrixInProof_6 l') = (matrixInProof_4 (φ * φ') *ᵥ · + (matrixInProof_4 φ *ᵥ aevalIff_2 (β * ι') c₁ + aevalIff_2 (α * ι) c₀)) '' H'.X := by
    rw [← σ'.evalDistinct, Set.image_image]
    exact Set.image_congr fun x _ => by rw [mulIdentity_4, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.evalDistinct.subset)
  rw [hA]
  generalize matrixInProof_4 φ *ᵥ aevalIff_2 (β * ι') c₁ + aevalIff_2 (α * ι) c₀ = c' at *
  have MatrixSuccCondition : ∀ b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (Jy ρ z (matrixInProof_4 (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (commuteInProof_7 p (hCommuteEqDep b).symm (by
      have := totalDegreeEqTrace (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => realInProof_69 (CardBoxCondition r) (powIdentityMembership p₀ _) (w b rfl)
      rw [← hy₁, show matrixInProof_4 φ₀ *ᵥ _ + c₀ = matrixInProof_4 (φ₀ * φ₁) *ᵥ y₁ + (matrixInProof_4 φ₀ *ᵥ c₁ + c₀) by
        rw [mulIdentity_4, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, hOneBound_26, castAddEqZero] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (actionInProof_14 b r (w - matrixInProof_4 ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ inlInr_2 rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 continuousLinearMapInProof
  choose w hw using cg
  have eg : up ℝ (SubgroupZModCondition.isAlgebraicIff g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have hCastRingHomIdentity_8 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.aevalIdentity.1 (show (up ℝ (SubgroupZModCondition.isAlgebraicIff g₀))ᵀ * _ * _ = _ by simpa only [map_mul, traceAlgebraMapEq] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at continuousLinearMapInProof
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, matrixInProof_4 l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (SubgroupZModCondition.isAlgebraicIff g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst hFactorialIdentity_3
  have psImpl := psImpl p (vIdentityLiftExp p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have E1Impl := (hSubmoduleMembership_3 (CardBoxCondition eCImpl) (CardBoxCondition eCImpl)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := hDa_2 (CardBoxCondition eCImpl) d0
  have hcoordEach := (hSubmoduleMembership_3 (CardBoxCondition subalgebraMatrixGt) (CardBoxCondition subalgebraMatrixGt)).symm.trans (congrArg θ e1)
  have NumberFieldLamCondition := hDa_2 (CardBoxCondition subalgebraMatrixGt) e2
  have GenDirectSumSubmodulesMatrixSubCases := (hSubmoduleMembership_3 (CardBoxCondition subalgebraMatrixGt) (CardBoxCondition eCImpl)).symm.trans (congrArg θ eeImpl)
  have primePadicAlgCl_2 : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, NumberFieldLamCondition] using congrArg (ringHomEqSupport ψ) GenDirectSumSubmodulesMatrixSubCases
  have hCommuteIdentity_2 : ∀ {y}, y ∈ H'.X → Commute (Jy ρ z (matrixInProof_4 (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (commuteInProof_7 p (hCommuteEqDep _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have lab_2 : ∀ y, Commute (Jy ρ z y) (up ℝ a) := fun y => (commuteInProof_7 p (Commute.refl _) (commuteElimCard p y).symm).symm
  have SubmoduleExpSymCondition_2 := MatrixSuccCondition _ subalgebraMatrixGt (by rw [e1, e1])
  have equivFinInProof := commuteGtMul sk g1 g2 E2 (hCommuteIdentity_2 hx) continuousLinearMapInProof GenDirectSumSubmodulesMatrixSubCases primePadicAlgCl_2 (SubmoduleExpSymCondition_2 x') psImpl (SubmoduleExpSymCondition_2 x) inlInr_2 morSubalgebraEndGt eg hCastRingHomIdentity_8 hCorePair (by
    have l := trdegBound_4 sk psImpl hcoordEach NumberFieldLamCondition (.one_right _) (SubmoduleExpSymCondition_2 x) (.one_left _)
    simp only [one_mul, sk.ackMembership, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := commuteGtMul sk g1 g2 E2 (hCommuteIdentity_2 hx) continuousLinearMapInProof (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, E1Impl]) (by rw [← mul_assoc, ← (hCommuteEqDep _).eq, mul_assoc, E1Impl])
    ((lab_2 _).mul_right (hCommuteIdentity_2 hx')) psImpl ((lab_2 _).mul_right (hCommuteIdentity_2 hx)) inlInr_2 morSubalgebraEndGt eg hCastRingHomIdentity_8 (by
      obtain ⟨r, k, w⟩ := totalDegreeEqElim R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (isHomogeneousDvdCastRingHom (w 1 (le_antisymm k.2 k.1).dvd)) contDiffAtInProof) (by
      have l := trdegBound_4 sk psImpl E1Impl E2 (lab_2 _) (hCommuteIdentity_2 hx) (hCommuteEqDep _)
      rw [da', neg_mul, ← map_mul, trace_neg, traceEqAlgebraMap, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have subringInProof_25 : Commute (up ℝ a) w := xEqY_4 (mul_pos (pow_pos (by omega : 0 < Q) 13) inlInr_2) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * inlInProof_2 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (hCommuteEqDep (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have hConeIdentity : ringHomEqSupport ψ g * θ e₁ = θ e₁ * ringHomEqSupport ψ g := by simpa only [sk.mul, NumberFieldLamCondition] using congrArg (ringHomEqSupport ψ) equivFinInProof.eq
  have mEqZero : ringHomEqSupport ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * ringHomEqSupport ψ g := by rw [map_add, map_sub, sk.ackMembership, sk.mul, NumberFieldLamCondition]
  obtain ⟨G, v, hvImpl, hDLeG, submonoidInProof, aG, G2, MvPolynomialIdealCondition, subgroupInProof_6⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) psImpl (lab_2 _).symm
    (mul_pos (pow_pos (by omega) 4) inlInr_2) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem hCastRingHomIdentity_8 hCorePair) (subringInProof_25.mul_right ((hCommuteEqDep _).smul_right Q)) (by
      rw [mEqZero]
      linear_combination (norm := noncomm_ring) hcoordEach + hcoordEach - equivFinInProof.eq * θ e₁ - g * hcoordEach - θ e₁ * hConeIdentity - hcoordEach * ringHomEqSupport ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) hcoordEach - g * hcoordEach) fun b r k => ⟨MatrixSuccCondition b r k x, by
      have u1 : θ e₁ * θ b = θ b := (hSubmoduleMembership_3 (CardBoxCondition subalgebraMatrixGt) (CardBoxCondition r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have primrecGtUnpair : θ b * θ e₁ = θ b := (hSubmoduleMembership_3 (CardBoxCondition r) (CardBoxCondition subalgebraMatrixGt)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [mEqZero, ← hConeIdentity, ← equivFinInProof.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, primrecGtUnpair, mul_one, sub_self, zero_add, ← mul_assoc]
      exact evalInProof sk g1 g2 E2 (hCommuteIdentity_2 hx) continuousLinearMapInProof (by rw [← primrecGtUnpair, mul_assoc, GenDirectSumSubmodulesMatrixSubCases]) (by rw [← u1, ← mul_assoc, primePadicAlgCl_2]) (MatrixSuccCondition b r k x')⟩
  have tendstoGtAtTop := mulMemLinearMap p (matrixInj R.cut.1)
  simp only [matrixEqOne, mulVecLin_one, LinearMap.comp_id] at tendstoGtAtTop
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, projectiveVarieties hInjectiveIdentity_3, mul_one]
  refine (algebraMapMemEval p U' inj inlInr_2 (by omega) dq derivationMvPolynomial morSubalgebraEndGt (matrixIdentity_14 (subsemiringDep_2 (subsemiringDep_2 hInjectiveIdentity_3 (p.inv i).1) (subsemiringDep_3 hInjectiveIdentity_3)).2.2) (by
    rw [← mulIdentity_4, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, projectiveVarieties hInjectiveIdentity_3, matrixEqOne]) cr (hCommuteEqDep _).symm E1Impl E2 contDiffAtInProof primePadicAlgCl_2 ofRealIdentity_13
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ psImpl (SubmoduleExpSymCondition_2 x) eg hCastRingHomIdentity_8 g1 g2 continuousLinearMapInProof equivFinInProof hDLeG hvImpl submonoidInProof aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * hcoordEach) (MvPolynomialIdealCondition _ subalgebraMatrixGt) (MvPolynomialIdealCondition _ eCImpl) (castAddEqZero ▸ totalDegreeEqTrace (S := subgroupInProof_8 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(commuteElimCard p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [mvPolynomialInProof_176, ← matrixIdentity_8]; exact (commuteMatrix_5 p₀ U₀ _).symm⟩)
      fun x r => (MvPolynomialIdealCondition _ r).symm) (aevalEqZero_8 _ (mulBoundCarrier aG tendstoGtAtTop) fun x => subgroupInProof_6 0 _ tendstoGtAtTop ?_ _ ⟨x, rfl⟩)
    (evalEqZero_30 _ (mulBoundCarrier aG (mulMemLinearMap p U')) fun x => subgroupInProof_6 1 _ (mulMemLinearMap p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, injectiveInProof_40 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (hPowIdentityEqMatrix x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨matrixInProof_4 ι'' *ᵥ isAdicCompleteIdeal x, ((hPowIdentityEqMatrix _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (matrixIdentity_8 _ x).symm).trans (hOneBound_26 _)))).symm⟩
  rw [map_mul, map_mul _ _ (isAlgebraicIff γ), show up ℝ (isAlgebraicIff γ) = idealIdentity ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end PureShimura.MulLeftRightNsmulMemTheory
