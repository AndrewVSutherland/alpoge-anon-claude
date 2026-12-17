import P.SiegelModularVarieties.AnalyticDiscs.HballSym
import P.SiegelModularVarieties.AnalyticDiscs.CoeffIdentity
import P.SiegelModularVarieties.AnalyticDiscs.MatrixEqArithmeticAction
import P.SiegelModularVarieties.AnalyticDiscs.PropGramCard
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G

def BoundaryStabilizerBlock (γ : submoduleAddSubmonoid (g + r)) (γ₀ : submoduleAddSubmonoid g) : Prop := baseVarInProof γ ∧ γ₀.1 = coeffMembership γ.1
section
variable (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) {γ δ : submoduleAddSubmonoid (g + r)} {γ₀ δ₀ : submoduleAddSubmonoid g}
include prodEqMul
theorem BoundaryStabilizerBlock.mulEqSubring (h : BoundaryStabilizerBlock γ γ₀) : ∃ b c, c.IsSymm ∧ derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) b c := by
  obtain ⟨γ', h1, b, c, hc, e⟩ := (((prodEqMul g r).1 ℚ).1 _).1 ((prodEqMul g r).2.2.1 γ h.1).1
  have e1 : derivationInProof γ₀.1 = γ' := by
    rw [h.2, ← (((prodEqMul g r).1 ℚ).2.2 γ' h1 b c).1, ← e]
    rfl
  exact ⟨b, c, hc, e1 ▸ e⟩
theorem existsSubmoduleSystem_3 (h : baseVarInProof γ) : ∃ γ₀, BoundaryStabilizerBlock γ γ₀ :=
  let ⟨_, γ₀, _, _, e, _⟩ := (prodEqMul g r).2.2.1 γ h
  ⟨γ₀, h, e⟩
include l2Impl
theorem BoundaryStabilizerBlock.mul (h : BoundaryStabilizerBlock γ γ₀) (h' : BoundaryStabilizerBlock δ δ₀) : BoundaryStabilizerBlock (γ * δ) (γ₀ * δ₀) := by
  obtain ⟨P, hP⟩ := (prodEqMul g r).2.1
  refine ⟨(hP _).1 (P.mul_mem ((hP _).2 h.1) ((hP _).2 h'.1)), Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  obtain ⟨b, c, -, e⟩ := h.mulEqSubring prodEqMul
  obtain ⟨b', c', -, e'⟩ := h'.mulEqSubring prodEqMul
  change derivationInProof (γ₀ * δ₀).1 = coeffMembership (derivationInProof (γ * δ).1)
  rw [OptimalSubvarieties.mulIdentity_12, OptimalSubvarieties.mulIdentity_12, e, e', (((prodEqMul g r).1 ℚ).2.2 _ ((l2Impl g).2.1 γ₀).1 b c).2.1,
    (((prodEqMul g r).1 ℚ).2.2 _ (mul_mem ((l2Impl g).2.1 γ₀).1 ((l2Impl g).2.1 δ₀).1) _ _).1]
theorem BoundaryStabilizerBlock.fderivIdentity (h : BoundaryStabilizerBlock γ γ₀) : BoundaryStabilizerBlock γ⁻¹ γ₀⁻¹ := by
  obtain ⟨P, hP⟩ := (prodEqMul g r).2.1
  obtain ⟨γ', h'⟩ := existsSubmoduleSystem_3 prodEqMul ((hP _).1 (P.inv_mem ((hP _).2 h.1)))
  have e := (h'.mul l2Impl prodEqMul h).2
  rw [inv_mul_cancel] at e
  have e1 : γ' * γ₀ = 1 := Subtype.ext (e.trans
    (Matrix.submatrix_one _ ((Fin.castAdd_injective g r).sumMap (Fin.castAdd_injective g r))))
  rwa [← eq_inv_of_mul_eq_one_left e1]
theorem BoundaryStabilizerBlock.rankLeMinpoly (maxLeMaxRightMap : MorGtIsSymmCondition) (h : BoundaryStabilizerBlock γ γ₀) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    OptimalSubvarieties.rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (OptimalSubvarieties.rankLeMinpoly T) := by
  obtain ⟨b, c, hc, e⟩ := h.mulEqSubring prodEqMul
  obtain ⟨z0, logDetEqMax, -⟩ := (maxLeMaxRightMap g r).1 T hT
  have e1 := ((maxLeMaxRightMap g r).2.1 (OptimalSubvarieties.rankLeMinpoly T) hT.2 (morGt T) _ logDetEqMax).2.2.2.2 _ ((l2Impl g).2.1 γ₀).1 b c hc
  rw [z0, ← e, ← (l2Impl (g + r)).1, ← (l2Impl g).1] at e1
  rw [e1]
  ext i j
  simp [OptimalSubvarieties.rankLeMinpoly, mvPolynomialEqAeval]
theorem arithmeticActionIdentity_52 (modelInProof : DetMatrixCondition) (h : baseVarInProof γ) (h' : baseVarInProof δ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    arithmeticActionImpl δ.1 T ∈ detEqUniv g r ∧ arithmeticActionImpl (γ * δ).1 T = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 T) := by
  obtain ⟨a, -, b⟩ := (modelInProof g r T hT).2.2.2 _ ((prodEqMul g r).2.2.1 δ h').1
  rw [(l2Impl (g + r)).1, (l2Impl (g + r)).1, (l2Impl (g + r)).1, OptimalSubvarieties.mulIdentity_12]
  exact ⟨a, b _ ((prodEqMul g r).2.2.1 γ h).1⟩
theorem arithmeticActionInProof_12 (modelInProof_3 : SubDerivationCondition) (h : baseVarInProof γ) {𝔩 lieInProof_138 : Lie (g + r)} (c : SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) {T : Pt (g + r)} (a : OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T) :
    OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_138 (arithmeticActionImpl γ.1 T) := by
  rw [(l2Impl (g + r)).1]
  exact (((modelInProof_3 g r _ ((prodEqMul g r).2.2.1 γ h).1).2.2.2 _ _ c).2.2 T a.1).2.1 a
end

theorem expBound_145 (C n W Y : ℝ) (c k N : ℕ) (hC : 1 ≤ C) (hn : 0 ≤ n) (hW : 0 ≤ W) (hY : 2 ≤ Y)
    (hk : (2 : ℝ) ^ k ≤ Real.exp ((2 * c + 3) * Y)) (hN : (N : ℝ) ≤ Real.exp W) {B : ℝ}
    (hB : B = Real.exp (2 * (W + (C + n + 2 * c + 8) * Y))) :
    2 ≤ B ∧ C ≤ B ∧ Real.exp Y ≤ B ∧ N ≤ B ∧ 3 * 2 ^ k * (n * (n * (N * Real.exp Y) * N)) ≤ B := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a1 : 0 ≤ c * Y := by positivity
  have a2 : C ≤ C * Y := by nlinarith
  have a3 : n ≤ n * Y := by nlinarith
  subst hB
  refine ⟨(GaloisOrbitLemmas.AddValuationCondition.xLeExp_5 2).trans (Real.exp_le_exp.2 (by linarith)), (GaloisOrbitLemmas.AddValuationCondition.xLeExp_5 C).trans (Real.exp_le_exp.2 (by linarith)),
    Real.exp_le_exp.2 (by linarith), hN.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  calc _ ≤ Real.exp 3 * Real.exp ((2 * c + 3) * Y) * (Real.exp n * (Real.exp n * (Real.exp W * Real.exp Y) * Real.exp W)) := by
        gcongr <;> exact GaloisOrbitLemmas.AddValuationCondition.xLeExp_5 _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

theorem hEExpBound (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (valuationEqOne_5 : GaloisOrbitLemmas.AevalIdentityArithmeticAction) (ch : GaloisOrbitLemmas.EqvSymCondition) (prop : GaloisOrbitLemmas.DifferentiableBoundCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition)
    (modelInProof : DetMatrixCondition) (modelInProof_3 : SubDerivationCondition) (subSubmodule : SubmoduleSubmoduleLieCondition_2) (logHeightBound : IsAlgClosedMvPolynomialCondition) (fix : CharZeroIsAlgClosedCondition) (adm : SubringSubalgebraCondition_7) (c1 : MvPolynomialAlgebraicNumbers) (c2 : C2Impl) (redMulBound : LieIntegralBoundCondition_3) (lamPowBound : submonoidSubgroupSubalgebra) :
    ArtinLSeriesCarrier_2 := by
  intro g r c₀
  obtain ⟨C, hC, hE⟩ := valuationEqOne_5 g
  obtain ⟨_, -, hEImpl⟩ := valuationEqOne_5 (g + r)
  obtain ⟨cBImpl, hB⟩ := logHeightBound g r
  obtain ⟨c₁, h₁⟩ := c1 g r
  obtain ⟨c₂, h₂⟩ := c2 g r
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := redMulBound g r c₀
  obtain ⟨c, hc⟩ := GaloisOrbitLemmas.AddValuationCondition.expBound_124 (((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by positivity) (by positivity) isAdicCompleteIdeal_2
  refine ⟨c * isAdicCompleteIdeal_2, fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  have hY := D.two
  obtain ⟨algebraMapInProof_154, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, hallImpl⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb algebraMapInProof_154
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, hHballHN, N, N', γ, hN, hN', hLogLeZ, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := hallImpl t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], hLogLeZ, hHballHN ▸ hSp,
    lamPowBound g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨hok, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have hAddLePmin : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (GaloisOrbitLemmas.AddValuationCondition.powLeExp_4 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ isAdicCompleteIdeal_2 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ isAdicCompleteIdeal_2 + (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := expBound_145 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY hAddLePmin hN' eB
  obtain ⟨n, n1, n2Impl⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (cBImpl + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ isAdicCompleteIdeal_2 + (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ isAdicCompleteIdeal_2 + (C + Fintype.card (idealMvPowerSeries_2 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le hAddLePmin (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (cBImpl + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (cBImpl + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum hAddLePmin hN' hW hP
  have x1 : B ≤ B ^ (cBImpl + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have x2Impl : C * B ^ cBImpl * 1 ≤ B ^ (cBImpl + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right b2Impl (by positivity)
  have powBoundInProof_2 : B ^ cBImpl ≤ B ^ (cBImpl + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have smImpl : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (cBImpl + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans n2Impl
  obtain ⟨γ₀, p0⟩ := existsSubmoduleSystem_3 prodEqMul hγ
  obtain ⟨δ₀, p1⟩ := existsSubmoduleSystem_3 prodEqMul hδ
  have pp := p0.mul l2Impl prodEqMul p1
  have addBoundSel : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ submoduleInProof_11 (g + r) := fun t ht =>
    hok.2.2 (closedBall_subset_ball (by linarith [hok.1]) ht)
  have finsuppStrictBound := hok.2.2 (mem_ball_self hok.1)
  have hJImpl : Bd (Fintype.card (idealMvPowerSeries_2 (g + r)) * (Fintype.card (idealMvPowerSeries_2 (g + r)) * (N' * Real.exp Y) * N'))
      (castAddNatAdd (submoduleInProof_13 (γ * δ) (a.β a.c))) := by
    rw [((j2Impl _).2.2.2 δ _ finsuppStrictBound).2.2.2 γ, ((hValuationSubringGtPowerSeries _).2.2 γ).2 _ ((j2Impl _).2.2.2 δ _ finsuppStrictBound).2.1, hc0]
    exact cardInProof_3 (cardInProof_3 (iffCast.2 g1) hb) (iffCast.2 g2)
  have z0 : ∀ t ∈ P, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (arithmeticActionImpl (γ * δ).1 (tLeNatAbs lam (a.β t₀)))) (arithmeticActionImpl (γ * δ).1 (tLeNatAbs lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := hallImpl t ht
    obtain ⟨a3, a4Impl⟩ := arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof hγ hδ (D.mem a1)
    obtain ⟨ackBound_2, ackBound_3⟩ := arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof hγ hδ (D.mem hT₀)
    rw [a4Impl, ackBound_3]
    exact arithmeticActionInProof_12 l2Impl prodEqMul modelInProof_3 hγ ((subSubmodule g r _ ackBound_2).2.2.2 γ hγ) (by rw [hHballHN, ← a2]; exact (subSubmodule g r _ a3).1)
  rw [← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp hJImpl z0 hG
  generalize γ₀ * δ₀ = infinitePlaceInProof at pp
  have pc : ∀ ω, BoundaryStabilizerBlock (mulAutConj κ ρ ω) (mulAutConj infinitePlaceInProof π ω) := fun ω => (pp.mul l2Impl prodEqMul (D.baseVarInProof_4 ω)).mul l2Impl prodEqMul (pp.fderivIdentity l2Impl prodEqMul)
  have singleIdentity : ∀ ω, arithmeticActionImpl (mulAutConj κ ρ ω).1 (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀))) = arithmeticActionImpl κ.1 (arithmeticActionImpl (ρ ω).1 (tLeNatAbs lam (a.β t₀))) := fun ω => by
    rw [← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof (pc ω).1 pp.1 (D.mem hT₀)).2, ← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof pp.1 (D.baseVarInProof_4 ω).1 (D.mem hT₀)).2,
      GaloisOrbitLemmas.mulIdentity_386, inv_mul_cancel_right]
  have frameInProof_8 : ∀ w ∈ submoduleInProof_11 (g + r), Eqv (3 * 2 ^ k') (sym (submoduleInProof_13 κ (a.β a.c))) (sym w) → MvPowerSeriesMonomialCondition (B ^ cBImpl) (tLeNatAbs lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B b1Impl (D.sz.trans b3Impl) (xLePow
      ((((hEImpl _ ((j2Impl _).2.2.2 κ _ finsuppStrictBound).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ hJImpl) pointSubmoduleLePow)⟩
  have up : ∀ T : Pt (g + r), MvPowerSeriesMonomialCondition (B ^ cBImpl) T → MvPowerSeriesMonomialCondition (B ^ (cBImpl + 1)) T := fun T h =>
    ⟨h.1, xLePow h.2.1 powBoundInProof_2, xLePow h.2.2.1 powBoundInProof_2, xLePow h.2.2.2.1 powBoundInProof_2, xLePow h.2.2.2.2 powBoundInProof_2⟩
  have hDifferentiableIdentity_3 : ∀ i j, Differentiable ℂ fun w : submoduleInProof_9 (g + r) => tLeNatAbs lam w i j := fun i j => by
    have : Differentiable ℂ fun w : submoduleInProof_9 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have valuationBound_4 : ∀ ω, SubGenBotBotMemCases A (c₁ + 1) ω → MvPowerSeriesMonomialCondition (B ^ cBImpl) (arithmeticActionImpl (mulAutConj κ ρ ω).1 (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀)))) ∧
      AevalNormCondition (closedBallMembership ⊥ (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀)))) (B ^ (cBImpl + 1)) ((1 / 4) ^ n)
        (arithmeticActionImpl (mulAutConj κ ρ ω).1 (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a hok).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, s3Impl⟩ := ((ch _ k' a hok).1 _ s1).2.2 _ _ ((hValuationSubringGtPowerSeries _).2.2 κ).1 fun v hvImpl => ((j2Impl _).2.2.2 κ v hvImpl).2.1
    have w1Impl := ((j2Impl _).2.2.2 (ρ ω) _ (addBoundSel t₀ hball)).2.1
    rw [singleIdentity, ← (hB lam _ (addBoundSel t₀ hball)).2.1 _ (D.baseVarInProof_4 ω).1, ← (hB lam _ w1Impl).2.1 κ pp.1]
    have s4Impl := frameInProof_8 _ ((j2Impl _).2.2.2 κ _ w1Impl).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) s3Impl
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨s4Impl, up _ s4Impl, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (tLeNatAbs lam w)) M P s2 (hF _ hDifferentiableIdentity_3) s3Impl
      (fun w hw he => hM _ (up _ (frameInProof_8 w hw he))) (fun t ht => ⟨(hallImpl t ht).1, h0 _ (by
        rw [GaloisOrbitLemmas.arithmeticActionEq, (hB lam _ (addBoundSel t (hallImpl t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, SubGenBotBotMemCases A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (valuationBound_4 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, arithmeticActionEqEval] at v1
  have s0 : OptimalSubvarieties.rankLeMinpoly (arithmeticActionImpl κ.1 (tLeNatAbs lam (a.β t₀))) ∈ pNeEval g := v1.1.right
  have F := GaloisOrbitLemmas.famGt_5 l2Impl D.pure fun _ => infinitePlaceInProof
  have hm : ∀ T ∈ 𝒯, (fun _ => OptimalSubvarieties.rankLeMinpoly (arithmeticActionImpl κ.1 T)) ∈ GaloisOrbitLemmas.valuationStrictBound (fun _ => infinitePlaceInProof) '' ((fun T _ => OptimalSubvarieties.rankLeMinpoly T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.rankLeMinpoly l2Impl prodEqMul maxLeMaxRightMap (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (mulAutConj κ ρ) (mulAutConj infinitePlaceInProof π) _ A _ _ N' 𝔥 _ _ F D.gen (b1Impl.trans x1) (b4Impl.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (valuationBound_4 ω (wd ω hω)).1
      have a3 : OptimalSubvarieties.rankLeMinpoly _ ∈ pNeEval g := a1.2
      rw [(pc ω).rankLeMinpoly l2Impl prodEqMul maxLeMaxRightMap v1.1] at a2 a3
      have a4Impl := (hE _ s0).1 (mulAutConj infinitePlaceInProof π ω)
      exact ⟨iffCast.1 (xLePow (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (a4Impl x).le) x2Impl),
        iffCast.1 (xLePow (((hE _ a3).2.2.2 _ s0).1 _ 1 (castMatrix ℝ (mulAutConj infinitePlaceInProof π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← a4Impl, Matrix.mulVec_mulVec, castMatrixEqOne_4, Matrix.one_mulVec]) x2Impl)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).rankLeMinpoly l2Impl prodEqMul maxLeMaxRightMap v1.1) (fun ω ⟨L, a1, a2⟩ => (valuationBound_4 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (smImpl _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (b1Impl.trans x1) (b4Impl.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (valuationBound_4 ω (wd ω hω)).2
    (by rw [singleIdentity]; exact pu _ (hm _ (D.adjoinLeSubmodule ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.adjoinLeSubmodule ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact mulIdentity_32 hx (pu τ hτ).2.2) (by positivity) (smImpl _ (Nat.le_add_left _ _))
  have a2 := arithmeticActionInProof_12 l2Impl prodEqMul modelInProof_3 (pp.fderivIdentity l2Impl prodEqMul).1 (derivationInProof_5 κ ((subSubmodule g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [singleIdentity, ← (arithmeticActionIdentity_52 l2Impl prodEqMul modelInProof (pp.fderivIdentity l2Impl prodEqMul).1 pp.1 (D.mem (D.adjoinLeSubmodule ω _ hT₀))).2, inv_mul_cancel, arithmeticActionEqEval] at a2

end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
