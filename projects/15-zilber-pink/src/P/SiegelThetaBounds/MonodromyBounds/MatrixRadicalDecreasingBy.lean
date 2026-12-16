import P.SiegelThetaBounds.MonodromyBounds.CanonicalHeights
import P.SiegelThetaBounds.MonodromyBounds.SubmoduleAddSubgroupCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.CommuteFourTheory
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric PureShimura.MonodromyBounds.PbImpl
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv existsMulIdentityExp)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.G (ncardLeNcardToFiniteMap expBound_27)
open MixedShimura (ValuationPrimesCastCondition)

theorem expLeExpFactorialMap {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, l.Prime → p l → p' l) : subalgebraMvPolynomial W p → subalgebraMvPolynomial W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l x (c l x y)⟩
theorem addGt_78 {W : ℝ} {p : ℕ → Prop} (k : ℕ) : subalgebraMvPolynomial W p → subalgebraMvPolynomial (W + k * k) fun l => k < l ∧ p l := fun ⟨N, a, b, c⟩ =>
  ⟨N * k.factorial, Nat.mul_pos a k.factorial_pos, by
    rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul b (le_trans (by exact_mod_cast k.factorial_le_pow) (pow_le_pow_left₀ k.cast_nonneg
      (by linarith [Real.add_one_le_exp (k : ℝ)]) k)) (by positivity) (by positivity),
    fun l x y => ⟨not_le.1 fun z => y ((x.dvd_factorial.2 z).mul_left _), c l x fun z => y (z.mul_right _)⟩⟩
theorem injectiveRingHom_2 {n l m : ℕ} {G : Type} [Group G] {C : Set (FlipCondition n ℤ)} {w} (c : w ∈ C) (o : G → FlipCondition n ℤ) {P : FlipCondition n ℤ → Prop}
    (h : (∀ γ, Commute (fractionRingAlgebraMap l (o γ)) (fractionRingAlgebraMap l w)) → l ∣ m) (k : ∀ u, ((∀ γ, Commute (fractionRingAlgebraMap l (o γ)) (fractionRingAlgebraMap l u)) → l ∣ m) → P u) : AlgebraicNumbersAddMonoidEndData C l P := by
  by_cases d : l ∣ m
  · exact .inl fun u => k u fun _ => d
  · exact .inr ⟨⨅ γ, LinearMap.eqLocus (LinearMap.mulLeft _ (fractionRingAlgebraMap l (o γ))) (LinearMap.mulRight _ (fractionRingAlgebraMap l (o γ))),
      ⟨w, c, fun z => d (h ((Submodule.mem_iInf _).1 z))⟩, fun u z => k u fun a => absurd ((Submodule.mem_iInf _).2 a) z⟩

theorem ackMembership (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (evalEqZero_3 : MvPolynomialSubgroupCondition_3) (gp : IsHomogeneousAevalCondition) (aevalEqSpan : SubmonoidCondition) (genMulMembership : SubmoduleAddSubgroupCondition) (genIdentity : ExpLieCondition) (D : Dt) (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (inrIdentitySubmodule g d e)) Γ A a Y, submoduleInProof_22 c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), LieValuationPrimesCondition_3 D U (R.pt false s.2.1) → D.AddSubmonoidFormIsHomogeneousData U N v →
    ¬ MatrixDerivationCondition D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ asIdealLeFinrank R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      subalgebraMvPolynomial ((Y + K) ^ c) fun l => AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D (R.pt false s.2.1) v w} l fun w => ∀ v', ArithmeticSubmoduleMatrixCondition K c fun γ : Γ =>
        fractionRingAlgebraMap l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * fractionRingAlgebraMap l w = v' * fractionRingAlgebraMap l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (arithmeticAction (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      subalgebraMvPolynomial ((Y + K) ^ c) fun l => AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D (R.pt false s.2.1) v w} l fun w =>
        ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => Commute (fractionRingAlgebraMap l (R.ρ false (γ * T * γ⁻¹)).1.1) (fractionRingAlgebraMap l w) := by
  obtain ⟨c₁, valuationEqOne_5⟩ := valuationEqOne_5 D
  obtain ⟨c₂, genMulMembership⟩ := genMulMembership D
  obtain ⟨c₃, fin⟩ := fin aevalEqSpan gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := existsAddSubgroup_3 dimInProof_3 dimInProof_2 colLeSpan D
  obtain ⟨diagonalInProof_6, genIdentity⟩ := genIdentity D c₀
  refine ⟨c₃ + (diagonalInProof_6 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp smImpl => ?_⟩
  have G := P.valuationLtOne evalEqZero_3
  have hY := P.two
  have ms := subsetClosureMemMem (R := R) P.evalEqFderiv.1 hs
  have notBallCountable : ¬ addSubgroupInProof_2 (asIdealLeFinrank R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := genIdentity g R Γ _ A a Y G hb
    refine smImpl (sizeInProof_2 ?_ (en _ _ (hY.trans (bLePow_2 hY diagonalInProof_6)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) diagonalInProof_6.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := expBound_27 hY
  have l1 := bLePow_2 e0 c₁
  have l2Impl := l1.trans (bLePow_2 (e0.trans l1) c₁)
  have expLeNorm := l2Impl.trans (bLePow_2 (e0.trans l2Impl) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((valuationEqOne_5 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have valuationLePow := fun j (γ : D.subMembership 3) q n => ((sz _ (m0 j) _ (arithmeticActionMembership γ (m0 j)) q _ l2Impl n).2 _ γ.2 rfl).imp (expBound_10 · (up l2Impl))
    (expBound_10 · (up l2Impl))
  have s0 : submoduleInProof_7 (rangeInclusion R Γ false) A _ := fun γ m => valuationLePow false _ (P.eq γ m false) (hb.trans l2Impl)
  obtain ⟨r1, r2⟩ := genMulMembership Γ _ _ A _ G.evalEqZero_3 G.gen (e0.trans expLeNorm) _ ms U N v (L.submoduleSpanInduction ha.1) hp s0 notBallCountable
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (diagonalInProof_6 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b submoduleInProof_8 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : submoduleInProof_7 (rangeInclusion R Γ true) A _ := fun γ m => valuationLePow true _ (P.eq γ m true) ((sz _ (submoduleInProof_8.2 true) _ (m0 true) (singleSubalgebra (q true)) _ l1
      ((sz _ (m0 false) _ (submoduleInProof_8.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, mvPolynomialInProof, k1Impl, k2Impl, k3⟩ := r1 s1 ⟨b, submoduleInProof_8⟩ ne
    refine expLeExpFactorialMap w (fun l p k => injectiveRingHom_2 (G := Γ) mvPolynomialInProof _ (k3 l p) fun u z v' => ncardLeNcardToFiniteMap (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.evalEqZero_3.four true) (G.evalEqZero_3.four false) hY (e0.trans expLeNorm) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans expLeNorm)) s1 s0 k1Impl k2Impl)
    obtain rfl : fractionRingAlgebraMap l u = v' := by simpa using a 1
    exact a
  · have traceEnd := (valuationLePow false _ q (hb.trans l2Impl)).1
    obtain ⟨u, m, mvPolynomialInProof, k1Impl, k2Impl, k3⟩ := r2 T traceEnd ne
    exact expLeExpFactorialMap w (fun l p k => injectiveRingHom_2 (G := Γ) mvPolynomialInProof _ (k3 l p) fun u z => ncardLeNcardToFiniteMap (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.evalEqZero_3.four false) (G.evalEqZero_3.four false) hY (e0.trans expLeNorm) traceEnd s0 s0 k1Impl k2Impl)

theorem _root_.MixedShimura.R.matrixRadicalDecreasingBy (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (powBoundLeTrans : MonodromyFramework.MatrixIntermediateFieldCondition_3) (bp : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialBallCondition) (ind : SiegelModularVarieties.GaloisOrbitLemmas.BallAlgebraicIndependentCondition) (us : supportMonomialSubalgebraCondition)
    (impAckBound : MvPolynomialSubgroupCondition_31) (colIdentity : submoduleInProof_70) (valuationEqOne_5 : AevalIdentityArithmeticAction) (un : MatrixIsNilpotentCondition) (prodEqOne : AnalyticOnNhdMapsToCondition_3) (evalEqZero_3 : MvPolynomialSubgroupCondition_3) (gp : IsHomogeneousAevalCondition) (aevalEqSpan : SubmonoidCondition) (ch : EqvSymCondition) (genIdentity : ExpLieCondition) : MixedShimura.R.UniqCondition := by
  intro cg D c₀ d _
  obtain ⟨c1, h1⟩ := submoduleCondition_4 powBoundLeTrans bp ind us impAckBound colIdentity prodEqOne ch D c₀
  obtain ⟨c2, h2⟩ := ackMembership dimInProof_3 dimInProof_2 colLeSpan valuationEqOne_5 evalEqZero_3 gp aevalEqSpan (genMulMembership lv valuationEqOne_5 un aevalEqSpan cg) genIdentity D c₀
  refine ⟨(c1 + 2) * c2 + 5, fun g R e _ X h S Γ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 => ?_⟩
  obtain ⟨r, y, n, β, mapsToIdentity, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7
  refine ⟨r, y, n, β, mapsToIdentity, T, hP, fun s hs U N v K κ b1Impl b2Impl => or_iff_not_imp_left.2 fun hsmImpl => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hW1Impl : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hW1Impl (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hW1Impl (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.valuationStrictBound fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (mulVecLinIff α b1Impl)
    (Ab.mulVecLinInProof_4 (subgroupEquiv_2 α) b2Impl) fun k => hsmImpl (sizeInProof_2 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (arithmeticActionIdentity_2 α.1 (R.pt false s.2.1) ▸ arithmeticActionInProof_5 α⁻¹ k))
  have evalIdentity : ∀ i z, arithmeticAction (α * (κ i)⁻¹).1 (arithmeticAction (κ i).1 z) = arithmeticAction α.1 z := fun i z => (arithmeticActionIdentity _ _ _).trans (congrArg _ (arithmeticActionIdentity_2 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, subalgebraMvPolynomial ((X ^ c1 + K) ^ c2) fun l => (∃ b, subfieldInProof_3 D (fun u => R.pt false (β i u).1) b ∧
      subfieldInProof_3 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) →
      AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', ArithmeticSubmoduleMatrixCondition K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (fractionRingAlgebraMap l w) v' (κ i) (T i) γ true := fun i => by
    refine subalgebraMvPolynomial.instMaxInProof p0 fun ⟨b, l1, l2Impl⟩ => subalgebraMvPolynomial.instMaxInProof p0 fun ne => subalgebraMvPolynomial.mono le_rfl (fun l => impComap α fun w k v' => ?_)
      ((H i).1 (arithmeticAction α.1 b) ?_ ?_ fun z => ne ?_)
    · refine ncardLeNcardToFiniteMap (fun γ q => ?_) cc (k (fractionRingAlgebraMap l (α * (κ i)⁻¹).1.1 * v' * fractionRingAlgebraMap l (α * (κ i)⁻¹).1⁻¹.1))
      have := mulIdentity_270 l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have addBound_2 : ∀ γ : D.subMembership 3, Continuous (arithmeticAction γ.1) := fun γ => (L.idealIdentity ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.colIdentity i).2 (t * I) (by simpa [HsInProof] using ht), rfl⟩), fun _ => arithmeticActionMembership α l1.1⟩
      cases j
      · exact ((addBound_2 α).tendsto _).comp l1.2
      · have := ((addBound_2 (α * (κ i)⁻¹)).tendsto _).comp l2Impl.2
        rw [evalIdentity] at this
        exact this
    · rintro (_ | _)
      · exact eqvArithmeticAction α ((hE i false).2 b l1)
      · have := eqvArithmeticAction (α * (κ i)⁻¹) ((hE i true).2 _ l2Impl)
        rw [evalIdentity] at this
        exact this
    · exact (arithmeticActionIdentity_2 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (evalIdentity i _).symm)).trans (arithmeticActionIdentity_2 _ _))
  have A2 : ∀ i, subalgebraMvPolynomial ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → AlgebraicNumbersAddMonoidEndData {w | ValuationPrimesCastCondition D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', ArithmeticSubmoduleMatrixCondition K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (fractionRingAlgebraMap l w) v' (κ i) (T i) γ false := fun i => by
    refine subalgebraMvPolynomial.instMaxInProof p0 fun ne => subalgebraMvPolynomial.mono le_rfl (fun l => impComap α fun w k _ => ncardLeNcardToFiniteMap (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (arithmeticActionIdentity_53 α _ _)).mpr (eqvArithmeticAction α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := mulIdentity_270 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← mulIdentity_25 l α.1.1, ← mulIdentity_25 l (α.1.1 * w)] at this
    exact this
  refine expLeExpFactorialMap ?_ (fun l p k => ?_) (addGt_78 (n + n) (existsMulIdentityExp _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ hW1Impl three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have e3Impl := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) hW1Impl))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := equivLeCard (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => exactsImpGt fun a => exactsImpGt ((k.2 i).1 a), fun i => exactsImpGt (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩

end PureShimura.MonodromyBounds.CommuteFourTheory
