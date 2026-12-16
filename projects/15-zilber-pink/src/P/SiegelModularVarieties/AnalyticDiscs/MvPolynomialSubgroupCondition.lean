import P.PureShimuraVarieties.SiegelSets.EqvBij
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv iMembership powBoundInProof_229)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
variable {D : Dt} {g : MatrixMvPolynomialMatrixZeroLocus} {d e : Type} [Fintype d] [Fintype e]

structure submoduleInProof_22 (c₀ : ℕ) (R : PrImpl D g) (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) (A : Set Γ) (a : AnalyticOnNhdBallMapsToKroneckerData g)
    (Y : ℝ) : Prop where
  two : 2 ≤ Y
  evalEqFderiv : MvPolynomialSubgroupMemZeroLocusData h S Γ ∧ IsConnected S
  four : ∀ γ ∈ Γ, ∀ j, expSym 4 (R.ρ j γ).1.1 1
  gen : Submonoid.closure A = ⊤
  base : a.subalgebraSubring ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, ∃ p ∈ S, p.2.1 = a.β t
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, BoundCondition InrInlCondition_2 k a (a.valuationStrictBound γ.1)
  eq : ∀ γ ∈ A, ∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) (arithmeticAction (R.ρ j γ).1 (R.pt j (a.β 0)))
  evalMemMul : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.EncArrTopEncData (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀

theorem arithmeticActionIdentity_53 (α γ : D.subMembership 3) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (α * γ * α⁻¹).1 (arithmeticAction α.1 y) = arithmeticAction α.1 (arithmeticAction γ.1 y) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, arithmeticActionIdentity, arithmeticActionIdentity, Subgroup.coe_inv, arithmeticActionIdentity_2]
theorem subgroupEquiv_2 (γ : D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ.1 := (((L.canonicalHeights D 3).1 γ.1).1 γ.2).1

def elimCardLam (α : Bool → D.subMembership 3) (R : PrImpl D g) : PrImpl D g where
  pt j v := arithmeticAction (α j).1 (R.pt j v)
  ρ j := (MulAut.conj (α j)).toMonoidHom.comp (R.ρ j)
  mem j v h := ⟨arithmeticActionMembership _ (R.mem j v h).1, fun γ => by rw [(R.mem j v h).2]; exact (arithmeticActionIdentity_53 _ _ _).symm⟩
  analyticAtGtPolynomial j := by
    obtain ⟨c⟩ := subringInProof_26 D
    obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
    refine AnalyticOnNhd.congr g.op (fun v h => (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval c.B.mulVecLin _).comp ((c.differentiableAtGtTop _ (subgroupEquiv_2 (α j)) _
      (c.bij.2 _ (R.mem j v h).1).1).comp_of_eq ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval F _).comp (R.analyticAtGtPolynomial j v h)) (hF _ (R.mem j v h).1))) fun v h => ?_
    simp only [Function.comp_apply, hF _ (R.mem j v h).1, (c.bij.2 _ (R.mem j v h).1).2.1]
    exact (c.bij.2 _ (arithmeticActionMembership _ (R.mem j v h).1)).2.2

theorem expSymIffAdd {n : ℕ} {x : FlipCondition n ℤ} : expSym 4 x 1 ↔ ∃ z : FlipCondition n ℤ, x = 1 + 4 • z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i j => ⟨z i j, by rw [e, add_sub_cancel_left]; simp⟩⟩
  choose z hz using h
  exact ⟨of z, eq_add_of_sub_eq' (Matrix.ext fun a b => by rw [hz]; simp)⟩

variable {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {Y : ℝ}
theorem mulVecLinArithmeticAction (γ : D.subMembership 3) (h : D.SubSubmoduleCondition U y) : D.SubSubmoduleCondition (U.map (algebraMapIffMul γ.1).mulVecLin) (arithmeticAction γ.1 y) ∧
    D.subDep (arithmeticAction γ.1 y) = (D.subDep y).map (algebraMapIffMul γ.1).mulVecLin ∧ (D.valuationPrimes U y → D.valuationPrimes (U.map (algebraMapIffMul γ.1).mulVecLin) (arithmeticAction γ.1 y)) := by
  have := L.injMatrix D D _ U y ((L.canonicalHeights D 3).2 _ (subgroupEquiv_2 γ)) h
  rw [TorCondition.matrixEqArithmeticAction] at this
  exact ⟨this.1, this.2.2.2⟩
theorem mulVecLinIff (γ : D.subMembership 3) (h : LieValuationPrimesCondition_3 D U y) : LieValuationPrimesCondition_3 D (U.map (algebraMapIffMul γ.1).mulVecLin) (arithmeticAction γ.1 y) := by
  obtain ⟨a, b, -⟩ := mulVecLinArithmeticAction γ (L.submoduleSpanInduction h.1)
  refine ⟨⟨a.1, a.2.1, TorCondition.arithmeticActionMemSubmodule h.1.2.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact b ▸ ⟨_, h.2 x hx x' hx', L.MvPolynomialIsHomogeneousCondition.colIdentity (L.idealIdentityIdentity_3 (subgroupEquiv_2 γ)) x x'⟩
theorem arithmeticActionInProof_5 (γ : D.subMembership 3) : MatrixDerivationCondition D y Y → MatrixDerivationCondition D (arithmeticAction γ.1 y) Y := fun ⟨U, X, h1, h2, h3, h4, h5⟩ =>
  let ⟨_, b, c⟩ := mulVecLinArithmeticAction γ h2.1
  ⟨_, X, fun e => h1 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have := congrArg (L.idealIdentity ℚ γ.1⁻¹ *ᵥ ·) (show L.idealIdentity ℚ γ.1 *ᵥ x = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩)
    simpa only [mulVec_mulVec, (L.idealIdentityIdentity γ.1).2, one_mulVec, mulVec_zero] using this), c h2, b ▸ Submodule.map_mono h3,
    TorCondition.mulVecLinInProof (subgroupEquiv_2 γ) h4, h5⟩

variable {c₀ : ℕ} {R : PrImpl D g} {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule g d e)} {Γ : Subgroup (submoduleAddSubmonoid g)} {A : Set Γ} {a : AnalyticOnNhdBallMapsToKroneckerData g}
theorem submoduleInProof_22.valuationStrictBound (P : submoduleInProof_22 c₀ R h S Γ A a Y) (α : Bool → D.subMembership 3) : submoduleInProof_22 c₀ (elimCardLam α R) h S Γ A a Y :=
  ⟨P.two, P.evalEqFderiv, fun γ m j => (expSymIffAdd.1 (P.four γ m j)).elim fun z e => expSymIffAdd.2 ⟨(α j).1.1 * z * (α j).1⁻¹.1,
      (congrArg ((α j).1.1 * · * (α j).1⁻¹.1) e).trans (by
        simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc])⟩,
    P.gen, P.base, P.ch, fun γ m j => (congrArg (Eqv D _ _) (arithmeticActionIdentity_53 _ _ _)).mpr (eqvArithmeticAction (α j) (P.eq γ m j)),
    fun m Q a1 a2 a3 => (P.evalMemMul m Q a1 a2 a3).imp fun _ ⟨⟨_, b1Impl, b2Impl, b3Impl⟩, b4Impl⟩ =>
      ⟨⟨_, (mulVecLinIff (α false) ⟨b1Impl, b2Impl⟩).1, (mulVecLinIff (α false) ⟨b1Impl, b2Impl⟩).2, TorCondition.mulVecLinInProof (subgroupEquiv_2 _) b3Impl⟩, b4Impl⟩⟩
theorem subsetClosureMemMem (c : MvPolynomialSubgroupMemZeroLocusData h S Γ) {p : inrIdentitySubmodule g d e} (m : p ∈ S) : (R.pt · p.2.1) ∈ asIdealLeFinrank R S :=
  ⟨subset_closure ⟨p, m, rfl⟩, fun j => (R.mem j _ (memOneMem c p m)).1⟩
theorem submoduleInProof_22.valuationLtOne (P : submoduleInProof_22 c₀ R h S Γ A a Y) (evalEqZero_3 : MvPolynomialSubgroupCondition_3) : TwoFamGenSymData c₀ R Γ (asIdealLeFinrank R S) A a Y :=
  ⟨P.two, evalEqZero_3 D g R d e h S Γ P.evalEqFderiv.1 P.evalEqFderiv.2 P.four, P.gen, ⟨P.base.1, P.base.2.1, P.base.2.2.1, fun t m =>
    let ⟨_, a, b⟩ := P.base.2.2.2 t m; b ▸ subsetClosureMemMem P.evalEqFderiv.1 a⟩, P.ch, P.evalMemMul⟩

theorem isOpenMemTarget (c : MvPolynomialSubgroupMemZeroLocusData h S Γ) {b : d → ℂ} (hb : eval b h ≠ 0) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ (q' : ZModTailDistSigData g e) (a : AnalyticOnNhdBallMapsToKroneckerData g), (b, q') ∈ S ∧ a.subalgebraSubring ∧ a.β a.c = q'.1 ∧ ∃ t ∈ closedBall a.c (a.R / 2), a.β t = q.1 := by
  obtain ⟨r, hr, h1⟩ := analyticOnNhdIdentity c (memOneMem c) hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, hinImpl, e0⟩ := h1 _ hq (ball_subset_ball (by linarith) hw)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  exact ⟨σ b, ⟨0, 2, fun t => (σ (b + t • (w - b))).1⟩, hinImpl b (mem_ball_self hr), ⟨two_pos, analyticOnNhdGt_2 (han.comp
    (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl), fun t ht => memOneMem c _ (hinImpl _ (hl t ht))⟩,
    by simp, 1, by simp, by simpa using congrArg Prod.fst e0⟩

theorem powLeExp_5 {x V : ℝ} {n : ℕ} (x0 : 0 ≤ x) (h : n * x ≤ V) : (x + 1) ^ n ≤ Real.exp V :=
  (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h)

def MvPolynomialSubgroupCondition_36 : Prop := ∀ (D : Dt) (c₀ : ℕ), ∃ c : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule g (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid g)), 2 ≤ X → CardNatAbsCondition X h →
  MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, expSym 4 (R.ρ j γ).1.1 1) → CardInrIdentityCondition X S Γ →
  LieSymCondition R c₀ X S → ∃ r y n β mapsToIdentity T A a, MvPolynomialSubgroupIndKroneckerData R (mvPolynomialInProof_16 h) S Γ X r y n β mapsToIdentity T ∧ submoduleInProof_22 c₀ R (mvPolynomialInProof_16 h) S Γ A a (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : D.subMembership 3, ‖arithmeticAction α.1 (R.pt false (a.β 0))‖ ≤ Real.exp (X ^ c)) ∧
    ∀ i j, Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) (arithmeticAction (R.ρ j (T i)).1 (R.pt j (a.β 0))) ∧
      ∀ b, subfieldInProof_3 D (fun u => R.pt j (β i u).1) b → Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) b

theorem submoduleCondition_4 (powBoundLeTrans : MonodromyFramework.MatrixIntermediateFieldCondition_3) (bp : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialBallCondition) (ind : SiegelModularVarieties.GaloisOrbitLemmas.BallAlgebraicIndependentCondition) (us : supportMonomialSubalgebraCondition) (impAckBound : MvPolynomialSubgroupCondition_31) (colIdentity : submoduleInProof_70) (prodEqOne : AnalyticOnNhdMapsToCondition_3) (ch : EqvSymCondition) : MvPolynomialSubgroupCondition_36 := by
  classical
  intro D c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := impAckBound
  obtain ⟨c₂, ch⟩ := ch D
  obtain ⟨c₃, hf⟩ := mulMemOfReal us D
  obtain ⟨c₄, prodEqOne⟩ := prodEqOne D
  obtain ⟨c, hc⟩ := powBoundInProof_229 c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀
  refine ⟨c, fun g R d e _ _ X h S Γ hX heightLeFinrank hz hS hcon h4 hO hA => ?_⟩
  have hH := memOneMem hS
  obtain ⟨n1, n2Impl⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, hNeInProof, hD, ho, hfin, hnon, hcard, hsep, logHeightLeNum⟩ :=
    bp d h X hX heightLeFinrank (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hNeInProof a (mem_ball_self hε) I iMembership
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hHahnSeriesIdentity : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, hok, hc0, hR, hk, hLogBound_36, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hHahnSeriesIdentity))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (powBoundLeTrans _ _ e _ S Γ hS hcon.nonempty _ hb)
  have hLamIdentity_3 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, hVLeK, hV2, hV4, hIndepEqMono⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at hLamIdentity_3 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have p3Impl : 0 ≤ c₄ * (2 * Z) := by positivity
    have primrecGtPair : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 n2Impl ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hExpEqBy_25 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hk3 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact powLeExp_5 zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (submoduleInProof_13 γ p.2.1) = arithmeticAction (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', BoundCondition InrInlCondition_2 k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ hok).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ hok).1 a' s).1.1).le) j
  obtain ⟨mvPolynomialInProof_1018, h₀⟩ := hLogBound_36 0 (mem_ball_self hok.1)
  obtain ⟨ε', hε', valuationAlgebraMap_5⟩ := isOpenMemTarget hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hBallSubsetBallIdentity := hNeInProof y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : mvPolynomialEqLam r y I ∈ ball (mvPolynomialEqLam r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hFieldTermLeMul, hbrImpl⟩ := colIdentity _ d e _ S Γ X r y hS hO hBallSubsetBallIdentity
  obtain ⟨T₀, hT₀, hTS, hAInProof_3⟩ := hO (mvPolynomialEqLam r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y β ∧ β I = inrIdentity γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', b1Impl, b2Impl, t, b3Impl, b4Impl⟩ := valuationAlgebraMap_5 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hFieldTermLeMul I iMembership _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have e4 := eqvArithmeticAction (R.ρ j γ) (hf g R a'' b1Impl t b3Impl j)
    rw [b2Impl, b4Impl, ← hact _ hq', ← hact _ hq, ← e0] at e4
    rw [e1]
    exact eqvInProof_4 (hm _ h₀ j) (hm _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq) j) hk3 (eqvY (by positivity) (by positivity) e2 e4)
  choose β γ hγ hβ hWeightNotMem hNotMemEraseIdentity using h1
  have h2 := fun i => (hbrImpl _ (hβ i)).2
  choose mapsToIdentity T hT hp0 hpX hper using h2
  have hM := fun i j => prodEqOne (mapsToIdentity i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.analyticAtGtPolynomial j).comp (analyticOnNhdGt_2 (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, mapsToIdentity, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, hBallSubsetBallIdentity, hT₀, hβ, fun β' hβ' => ?_, hFieldTermLeMul, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨hok, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (hLogBound_36 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ hMLeIntermediateField hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I iMembership
    obtain ⟨δ, hδ, hmem⟩ := hAInProof_3 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hbrImpl _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hWeightNotMem, Equiv.symm_apply_apply, ← colIdentityIdentity _ _ _ (hH _ hq), inrIdentityEqQ _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (submoduleInProof_13 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact eqvInProof_4 (hs₀ j) (arithmeticActionMembership _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (hk3.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := hLogBound_36 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (logHeightLeNum m Q hQ hMLeIntermediateField)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := logHeightLeNum 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 n2Impl)⟩
  · have hsIImpl := hm _ ((hβ i).2 I iMembership) j
    have hp : ((mapsToIdentity i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact powLeExp_5 (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨eqvInProof_4 (hs₀ j) (arithmeticActionMembership _ (hs₀ j)) hVW (eqvY (by positivity) hV0 (eqvY hV0 hV0 (hNotMemEraseIdentity i j) (eqvInProof_4 hsIImpl
      (arithmeticActionMembership _ hsIImpl) hp (hM i j).2.2.2.1)) (eqvArithmeticAction _ (singleSubalgebra (hNotMemEraseIdentity i j)))), fun b hb => eqvInProof_4 (hs₀ j) hb.1 hExpEqBy_25
      (eqvY hV0 hV0 (hNotMemEraseIdentity i j) (eqvInProof_4 hsIImpl hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩

end PureShimura.MonodromyBounds.PbImpl
