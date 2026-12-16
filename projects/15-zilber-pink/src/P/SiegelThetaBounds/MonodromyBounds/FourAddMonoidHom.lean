import P.SiegelModularVarieties.AnalyticDiscs.MvPolynomialSubgroupCondition
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.MbFour
import P.SiegelModularVarieties.AnalyticDiscs.AMemIntermediateField

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv existsMulIdentityExp)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.G (ncardLeNcardToFiniteMap expBound_27)
variable {D : Dt}

theorem expBound_10 {n : ℕ} {A : FlipCondition n ℤ} {B B' : ℝ} (h : Bd B A) (l : B ≤ B') : Bd B' A := fun i j => (h i j).trans l
theorem bLePow_2 {B : ℝ} (h : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (one_le_two.trans h) c.succ_ne_zero
theorem sizeInProof_2 {y : MatrixMvPolynomialCondition D.n ℝ} {Y Y' : ℝ} (h : Y ≤ Y') : MatrixDerivationCondition D y Y → MatrixDerivationCondition D y Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem mulIdentity_25 {n : ℕ} (l : ℕ) (a b : FlipCondition n ℤ) : fractionRingAlgebraMap l (a * b) = fractionRingAlgebraMap l a * fractionRingAlgebraMap l b := Matrix.map_mul (f := Int.castRingHom (ZMod l))
theorem mulIdentity_270 (l : ℕ) (α δ x : D.subMembership 3) {v : FlipCondition D.n ℤ} {w : FlipCondition D.n (ZMod l)} (h : fractionRingAlgebraMap l x.1.1 * fractionRingAlgebraMap l v = w * fractionRingAlgebraMap l x.1.1) :
    fractionRingAlgebraMap l (δ * x * α⁻¹).1.1 * fractionRingAlgebraMap l (α.1.1 * v * α.1⁻¹.1) = fractionRingAlgebraMap l δ.1.1 * w * fractionRingAlgebraMap l δ.1⁻¹.1 * fractionRingAlgebraMap l (δ * x * α⁻¹).1.1 := by
  have k : ∀ (γ : D.subMembership 3) (z : FlipCondition D.n (ZMod l)), fractionRingAlgebraMap l γ.1⁻¹.1 * (fractionRingAlgebraMap l γ.1.1 * z) = z := fun γ z => by
    rw [← mul_assoc, show fractionRingAlgebraMap l γ.1⁻¹.1 * fractionRingAlgebraMap l γ.1.1 = 1 from (L.idealIdentityIdentity γ.1).2, one_mul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mulIdentity_25, mul_assoc, k]
  rw [← mul_assoc (fractionRingAlgebraMap l x.1.1), h, mul_assoc]

theorem matrixInProof_174 {G : Type} [Group G] (σ σ' : G →* D.subMembership 3) (h : ∀ γ, expSym 4 (σ γ).1.1 1) (h' : ∀ γ, expSym 4 (σ' γ).1.1 1)
    (y : FlipCondition D.n ℤ) : SubmonoidCondition_2 fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 := fun γ => by
  obtain ⟨p, hp⟩ := expSymIffAdd.1 (h γ)
  obtain ⟨q, hq⟩ := expSymIffAdd.1 (h' γ⁻¹)
  rw [map_inv] at hq
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (aevalEqSpan : SubmonoidCondition) (gp : IsHomogeneousAevalCondition) (D : Dt) (c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.subMembership 3) (A : Set G)
    (y : FlipCondition D.n ℤ) (o : G → FlipCondition D.n ℤ) (Y B : ℝ) (K m : ℕ), (∀ γ, o γ = (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) → B = Real.exp Y ^ c₁ →
    Submonoid.closure A = ⊤ → (∀ γ, expSym 4 (σ γ).1.1 1) → (∀ γ, expSym 4 (σ' γ).1.1 1) → 2 ≤ Y → 2 ≤ B → Bd B y → submoduleInProof_7 σ A B →
    submoduleInProof_7 σ' A B → 0 < m → (m : ℝ) ≤ B ^ c₂ → ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ mulIdentity → ∀ v v' : FlipCondition D.n (ZMod l), ((∀ γ, fractionRingAlgebraMap l (o γ) * v = v' * fractionRingAlgebraMap l (o γ)) → l ∣ m) →
        ArithmeticSubmoduleMatrixCondition K c fun γ => fractionRingAlgebraMap l (o γ) * v = v' * fractionRingAlgebraMap l (o γ) := by
  obtain ⟨c₃, aevalEqSpan⟩ := aevalEqSpan D
  obtain ⟨c₄, gp⟩ := gp D.n
  obtain ⟨c, hc⟩ := finrankEqSubmodule (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y o Y B K m ho e gen f f' hY hB hy s s' m1 prodEqMul => ?_⟩
  obtain rfl := funext ho
  subst e
  obtain ⟨b, -⟩ := aevalEqSpan G σ σ' A y _ hB hy s s'
  obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (matrixInProof_174 σ σ' f f' y) (hB.trans (bLePow_2 hB _))
    fun k γ hw => expBound_10 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * mulIdentity, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul prodEqMul n2Impl (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · exact (toNNRealSubmodule l hl (fun k => hd (k.mul_left _)) ((AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v').comp
      (Int.castRingHom (ZMod l)).mapMatrix.toAddMonoidHom)).elim (fun k => (hd ((h fun γ => sub_eq_zero.1 (k γ)).mul_right _)).elim)
      (ncardLeNcardToFiniteMap (fun _ k => sub_eq_zero.2 k) (by omega))

def subalgebraMvPolynomial (W : ℝ) (p : ℕ → Prop) : Prop := ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp W ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → p l
theorem subalgebraMvPolynomial.mono {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, p l → p' l) : subalgebraMvPolynomial W p → subalgebraMvPolynomial W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l (c l x y)⟩
theorem subalgebraMvPolynomial.instMaxInProof {W : ℝ} {q : Prop} {p : ℕ → Prop} (l : 0 ≤ W) (h : q → subalgebraMvPolynomial W p) : subalgebraMvPolynomial W fun l => q → p l := by
  by_cases k : q
  exacts [(h k).mono le_rfl fun _ a _ => a, ⟨1, one_pos, Nat.cast_one.trans_le (Real.one_le_exp l), fun _ _ _ a => absurd a k⟩]

theorem ackMembership (valuationEqOne_5 : AevalIdentityArithmeticAction) (evalEqZero_3 : MvPolynomialSubgroupCondition_3) (gp : IsHomogeneousAevalCondition) (aevalEqSpan : SubmonoidCondition) (genMulMembership : SubmoduleCoreCondition_2) (en : SubfieldAddSubmonoidCondition) (genIdentity : ExpLieCondition) (D : Dt) (c₀ : ℕ) : ∃ c : ℕ,
    ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (inrIdentitySubmodule g d e)) Γ A a Y, submoduleInProof_22 c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), LieValuationPrimesCondition_3 D U (R.pt false s.2.1) → D.AddSubmonoidFormIsHomogeneousData U N v →
    (N : ℝ) ≤ Real.exp Y → ¬ MatrixDerivationCondition D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ asIdealLeFinrank R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      subalgebraMvPolynomial ((Y + K) ^ c) fun l => ∀ v', ArithmeticSubmoduleMatrixCondition K c fun γ : Γ =>
        fractionRingAlgebraMap l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * fractionRingAlgebraMap l v = v' * fractionRingAlgebraMap l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (arithmeticAction (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      subalgebraMvPolynomial ((Y + K) ^ c) fun l => ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => Commute (fractionRingAlgebraMap l (R.ρ false (γ * T * γ⁻¹)).1.1) (fractionRingAlgebraMap l v) := by
  obtain ⟨c₁, valuationEqOne_5⟩ := valuationEqOne_5 D
  obtain ⟨c₂, genMulMembership⟩ := genMulMembership D
  obtain ⟨c₃, fin⟩ := fin aevalEqSpan gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := en D
  obtain ⟨diagonalInProof_6, genIdentity⟩ := genIdentity D c₀
  refine ⟨c₃ + (diagonalInProof_6 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp hN smImpl => ?_⟩
  have G := P.valuationLtOne evalEqZero_3
  have hY := P.two
  have ms := subsetClosureMemMem (R := R) P.evalEqFderiv.1 hs
  have notBallCountable : ¬ Core (rangeInclusion R Γ false) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := genIdentity g R Γ _ A a Y G hb
    refine smImpl (sizeInProof_2 ?_ (en Γ _ _ A _ G.evalEqZero_3 G.gen (hY.trans (bLePow_2 hY diagonalInProof_6)) _ ms τ hτ U N v U' N' ha hp k h1 h2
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
  obtain ⟨r1, r2⟩ := genMulMembership Γ _ _ A _ G.evalEqZero_3 G.gen (e0.trans expLeNorm) _ ms U N v (L.submoduleSpanInduction ha.1) hp (hN.trans expLeNorm) s0
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (diagonalInProof_6 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b submoduleInProof_8 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : submoduleInProof_7 (rangeInclusion R Γ true) A _ := fun γ m => valuationLePow true _ (P.eq γ m true) ((sz _ (submoduleInProof_8.2 true) _ (m0 true) (singleSubalgebra (q true)) _ l1
      ((sz _ (m0 false) _ (submoduleInProof_8.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨m, k1Impl, k2Impl, k3⟩ := (r1 s1 ⟨b, submoduleInProof_8⟩ ne).resolve_left notBallCountable
    exact subalgebraMvPolynomial.mono w (fun l k v' => ncardLeNcardToFiniteMap (fun _ x => x) (Nat.le_add_right _ _) (k _ v' (k3 l v')))
      (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.evalEqZero_3.four true) (G.evalEqZero_3.four false) hY (e0.trans expLeNorm) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans expLeNorm)) s1 s0 k1Impl k2Impl)
  · have traceEnd := (valuationLePow false _ q (hb.trans l2Impl)).1
    obtain ⟨m, k1Impl, k2Impl, k3⟩ := (r2 T traceEnd ne).resolve_left notBallCountable
    exact subalgebraMvPolynomial.mono w (fun l k => ncardLeNcardToFiniteMap (fun _ x => x) (Nat.le_add_right _ _) (k _ _ (k3 l)))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.evalEqZero_3.four false) (G.evalEqZero_3.four false) hY (e0.trans expLeNorm) traceEnd s0 s0 k1Impl k2Impl)

theorem matrixEqMul_6 : CanonicalHeightsSubmoduleCondition_2 := by
  intro _ _ _ powBoundLeTrans bp ind us impAckBound colIdentity valuationEqOne_5 prodEqOne evalEqZero_3 gp aevalEqSpan continuousLinearMapProj genMulMembership en ch genIdentity D c₀ d _
  obtain ⟨c1, h1⟩ := submoduleCondition_4 powBoundLeTrans bp ind us impAckBound colIdentity prodEqOne ch D c₀
  obtain ⟨c2, h2⟩ := ackMembership valuationEqOne_5 evalEqZero_3 gp aevalEqSpan genMulMembership en genIdentity D c₀
  obtain ⟨_, continuousLinearMapProj⟩ := continuousLinearMapProj D
  refine ⟨(c1 + 2) * c2 + 2, fun g R e _ X h S Γ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 => ?_⟩
  obtain ⟨r, y, n, β, mapsToIdentity, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7
  refine ⟨r, y, n, β, mapsToIdentity, T, hP, fun s hs U N v K κ b1Impl b2Impl b3Impl => or_iff_not_imp_left.2 fun hsmImpl => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hW1Impl : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hW1Impl (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hW1Impl (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 2 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.valuationStrictBound fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (mulVecLinIff α b1Impl)
    ((continuousLinearMapProj U _ N v (L.submoduleSpanInduction b1Impl.1) b2Impl).2.2 _ α.2) (b3Impl.trans (Real.exp_le_exp.2 hXY)) fun k => hsmImpl (sizeInProof_2 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (arithmeticActionIdentity_2 α.1 (R.pt false s.2.1) ▸ arithmeticActionInProof_5 α⁻¹ k))
  have evalIdentity : ∀ i z, arithmeticAction (α * (κ i)⁻¹).1 (arithmeticAction (κ i).1 z) = arithmeticAction α.1 z := fun i z => (arithmeticActionIdentity _ _ _).trans (congrArg _ (arithmeticActionIdentity_2 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, subalgebraMvPolynomial ((X ^ c1 + K) ^ c2) fun l => (∃ b, subfieldInProof_3 D (fun u => R.pt false (β i u).1) b ∧
      subfieldInProof_3 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) →
      ∀ v', ArithmeticSubmoduleMatrixCondition K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (T i) γ true := fun i => by
    refine subalgebraMvPolynomial.instMaxInProof p0 fun ⟨b, l1, l2Impl⟩ => subalgebraMvPolynomial.instMaxInProof p0 fun ne => subalgebraMvPolynomial.mono le_rfl (fun l k v' => ?_)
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
  have A2 : ∀ i, subalgebraMvPolynomial ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 →
      ∀ v', ArithmeticSubmoduleMatrixCondition K ((c1 + 2) * c2 + 2) fun γ : Γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (T i) γ false := fun i => by
    refine subalgebraMvPolynomial.instMaxInProof p0 fun ne => subalgebraMvPolynomial.mono le_rfl (fun l k _ => ncardLeNcardToFiniteMap (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (arithmeticActionIdentity_53 α _ _)).mpr (eqvArithmeticAction α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := mulIdentity_270 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← mulIdentity_25 l α.1.1, ← mulIdentity_25 l (α.1.1 * v)] at this
    exact this
  refine subalgebraMvPolynomial.mono ?_ (fun l k i v' => ⟨fun x z => (k i).1 x z v', fun x => (k i).2 x v'⟩) (existsMulIdentityExp _ _ A1 A2)
  have := hP.card
  calc (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr <;> linarith
    _ = _ := by rw [← pow_mul]; ring

end PureShimura.MonodromyBounds.PbImpl
