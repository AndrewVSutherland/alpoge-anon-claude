import P.ResidueGeometry.ModuleRealizations.Matrix2
import P.ResidueGeometry.ModuleRealizations.LamFull
import P.ResidueGeometry.ModuleRealizations.Matrix3
import P.ResidueGeometry.ModuleRealizations.ExtIff
import P.ResidueGeometry.ModuleRealizations.AddEqMin
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
import P.ResidueGeometry.PrimeErrorTerms.DistLeMul

namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm

theorem lamFull_2 : LamGamCondition_2 :=
  lamFull_3 pullSubmoduleZMod hruleOfForall subfieldFrobeniusEquiv lamToNat
      lamGam
    lamFull

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

namespace Arithmetic.AllDegreesForm

theorem hunitDistKeyMatrix : PrimeNeZeroCondition_50 :=
  ModFibreTransportBotData.InnerProductAndFibreBounds.hunitDist ModFibreTransportBotData.InnerProductAndFibreBounds.isUnitNeg ModFibreTransportBotData.InnerProductAndFibreBounds.keyMatrix
      ModFibreTransportBotData.InnerProductAndFibreBounds.distDistTriangle
    ModFibreTransportBotData.InnerProductAndFibreBounds.injInjective_3 ModFibreTransportBotData.InnerProductAndFibreBounds.injectiveZMod_4

end Arithmetic.AllDegreesForm

section

open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry Core)

namespace PrimeNeZeroCondition_63
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (c : Core W) {n : ℕ}

theorem torInProof_7 : FiniteMassSubmoduleSystem.SubAppCondition c.φ := c.logLeNatAbs

theorem torIdentity_8 (N : MatrixZModCondition c.W'.M) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (x : c.W'.M.F) :
    c.evalEqZero_2 (subgroupSub (N.tor p D t) • x) = subgroupSub ((N.map (torInProof_7 c)).tor p D t) • c.evalEqZero_2 x := by
  rw [← N.unitsEqTor (torInProof_7 c)]
  exact isHomogeneousEqSubgroupSub (torInProof_7 c) _ x

theorem iffTor {x y : c.W'.M.F} {δ : ℝ} : CondSuccCondition (c.evalEqZero_2 x) (c.evalEqZero_2 y) δ ↔ CondSuccCondition x y δ :=
  isHomogeneousIff (torInProof_7 c)

theorem coneInProof_29 (N : MatrixZModCondition c.W'.M) {x : c.W'.M.F} (h : N.DifferentiableOnIccCondition x) :
    (N.map (torInProof_7 c)).DifferentiableOnIccCondition (c.evalEqZero_2 x) :=
  (ResidueGeometry.coneInProof_4 c.φ ((torInProof_7 c) Unit)).2 h

theorem coneMonoGt {ζ : BotStepLinesCases c.W' n} {ξ : SubmoduleZModCarrier c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)} {l : A} {N : MatrixZModCondition c.W'.M} (h : MatrixSubfieldCondition ζ ξ Z l N) :
    MatrixSubfieldCondition (backInProof c ζ) (fun Z w a => c.evalEqZero_2 (ξ Z w a)) Z l (N.map (torInProof_7 c)) := by
  refine ⟨fun a => coneInProof_29 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← torIdentity_8]
  exact (iffTor c).2 hD

variable [NeZero p]

theorem basePullGt {ζ : BotStepLinesCases c.W' n} {ξ : SubmoduleZModCarrier c.W' n} (h : BaseSubmoduleZModRuleData ζ ξ) :
    BaseSubmoduleZModRuleData (backInProof c ζ) fun Z w a => c.evalEqZero_2 (ξ Z w a) where
  base E a hE := congrArg c.evalEqZero_2 (h.base E a hE)
  pull Z L w a hZImpl hL hw := congrArg c.evalEqZero_2 (h.pull Z L w a hZImpl hL hw)
  zMod_5 Z w a g hZImpl hw := (c.submoduleLocEq g _).symm.trans (congrArg c.evalEqZero_2 (h.zMod_5 Z w a g hZImpl hw))
  congr Z w w' a hZImpl hw hd := congrArg c.evalEqZero_2 (h.congr Z w w' a hZImpl hw hd)
  submoduleLeSum Z l hZImpl := by
    obtain ⟨_, hN⟩ := h.submoduleLeSum Z l hZImpl
    exact ⟨_, coneMonoGt c hN⟩
  indepFunGt := by
    intro _ B _ _ _ _ Z Z' hZImpl hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.indepFunGt (B := B) Z Z' hZImpl hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, coneMonoGt c k, coneMonoGt c k'⟩
  mvPolynomialDvdAeval E a α γ i χ ne hE hl := congrArg c.evalEqZero_2 (h.mvPolynomialDvdAeval E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem coneIdentity_21 {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom c.W'.M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition φ)
    (x : Ω.F) :
    FiniteMassSubmoduleSystem.mapFiltration (c.φ.comp φ) (h.comp (torInProof_7 c) Unit) x = c.evalEqZero_2 (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x) :=
        L2Filtration.ext rfl

def supportIdentityHN {ζ : BotStepLinesCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}
    (b : SubmoduleZModSubfieldModulesData ζ κ j E) : SubmoduleZModSubfieldModulesData (backInProof c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logLeNatAbs β := (b.logLeNatAbs β).comp (torInProof_7 c)
  supportIdentity β β' N N' ne hN hN' := by
    rw [coneIdentity_21 c (b.logLeNatAbs β), coneIdentity_21 c (b.logLeNatAbs β'), (c.isometryDistEqEq_2 _ _).1,
        b.supportIdentity β β' N N' ne hN hN']
  zMod_27 β y i hi := by rw [coneIdentity_21 c (b.logLeNatAbs β), b.zMod_27 β y i hi]; rfl
  pairInProof β i hi := by rw [coneIdentity_21 c (b.logLeNatAbs β), b.pairInProof β i hi]; rfl

theorem monoKeyGt {ζ : BotStepLinesCases c.W' n} {ξ : SubmoduleZModCarrier c.W' n} {κ : ℝ}
    (h : SubmoduleZModCondition_8 ζ ξ κ) :
    SubmoduleZModCondition_8 (backInProof c ζ) (fun Z w a => c.evalEqZero_2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨supportIdentityHN c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (isHomogeneousIff (torInProof_7 c)).2 (hD x hx)
  rw [isHomogeneousEqSubgroupSub (torInProof_7 c), unitsIdentity _ _ (torInProof_7 c)] at key
  exact key

end PrimeNeZeroCondition_63

theorem torInProof_2 : PrimeNeZeroCondition_63 := fun _ _ _ _ c _ _ _ _ =>
  ⟨PrimeNeZeroCondition_63.basePullGt c, PrimeNeZeroCondition_63.monoKeyGt c⟩

end Arithmetic.AllDegreesForm

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules RadialMetricAction ResidueGeometry

private def towerImpl {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {n : ℕ} {η l : ℝ}
    (T : SubReadSurjReadData D n η l) (h : ResidueGeometry.IsAdmissibleWindow p η l) : TowerConstantsImpl W n l η where
  G := T.G
  q := T.q
  f := T.f
  valueEqZero_21 E _ := T.valueEqZero_21 E
  eqvReflSubmoduleMatrix := T.eqvReflSubmoduleMatrix
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mulIdentity_30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt_2
  hPowEqMul j hj E hE := ⟨(T.matrixEqMul_2 j hj E hE).2, SrcSubMembershipConstSrcData.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt_2 j hj α hα := by
    simpa only [SrcSubMembershipConstSrcData.toNNRealIdentity_4 _ _ hα.1] using (T.zModGt_2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSubMembershipConstSrcData.toNNRealIdentity_4 _ _ hα.1] using (T.zModGt_2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSubMembershipConstSrcData.toNNRealEqPow T hj h hα hE
  hLtInProof_2 := T.hLtInProof_2
  diagonalLePow := T.diagonalLePow
  hLamBound := T.hLamBound
  eqvReflInd := T.eqvReflInd
  valuationLeOne_2 := T.eqvReflEqv
  hPowEqLog := T.hPowEqLog
  lamInProof_12 j hj E₁ E₂ hE := (T.spanGtIndicatorIdentity j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDivisibility j hj _ _ _ _ hE hs := SrcSubMembershipConstSrcData.OnePointCondition.stepShiftZModEq (y := PrimePowerFiltrationRule.mul (hiEndNNReal η l) (T.G j))
      (T.hLtInProof_3 j hj) hE hs
  toNNRealSubmodule_4 _ hj _ hr _ _ hE := SrcSubMembershipConstSrcData.toNNRealSubmodule_4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE,
      (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lamInProof_13 j hj ϱ hLamBound_3 E E' hE := by
    have line : ResidueGeometry.isHomogeneousMemAlgebraMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [ResidueGeometry.isHomogeneousMemAlgebraMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBound_3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSubMembershipConstSrcData.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul_6 _ hj _ _ s _ _ hk hc hE := SrcSubMembershipConstSrcData.distLeMul_6 T hj hE hk hc s

section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def submoduleInProof_132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l

private theorem isOpenSubmodule : IsOpen (submoduleInProof_132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem submoduleInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : submoduleInProof_132 η Λ ⊆ windowRange p :=
  Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem valuePos_55 (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hNeInProof : Λ.Nonempty) : 0 < zetaInProof η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeInProof
  obtain ⟨-, hValuePos_3, hLtInProof, l2Impl, -⟩ := h.par l hl
  have valuePos_9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem gamSubmodule (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hNeInProof : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SubringLamCondition p (gam (submoduleInProof_132 η Λ)) lam where
  pf := filterGam isOpenSubmodule.measurableSet (submoduleInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmoduleIdentity_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmoduleIdentity_14))
  pos := (measurePrimeIdentity_4 h hl).1 ▸ valuePos_55 h hNeInProof

omit [NeZero p] in
private theorem gamIdentity_33 (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    weightInner p (gam (submoduleInProof_132 η Λ)) (gam (submoduleInProof_132 η Λ)) = zetaInProof η Λ ∧ weightMass p (gam (submoduleInProof_132 η Λ)) = zetaInProof_2 η Λ :=
  ⟨(measurePrimeIdentity_4 h hl).1, (measurePrimeIdentity_4 h hl).2.1⟩

open Classical in
private theorem distLeLam_9 [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ)
    (L : ∀ l : Λ, GoodRuleTower D η l) (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0} (ok : SubringLamCondition p (gam (submoduleInProof_132 η Λ)) lam)
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : IsUniformLocal (fun ω α => E α ω)) :
    dist (S.gramEqDet (gam (submoduleInProof_132 η Λ)) n E a) (Ultralimits.tendstoGtElimDistinct 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * windowMass η)) := by
  obtain ⟨-, -, isOpenMemTarget⟩ := measurePrimeIdentity_4 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrimeCharPCondition_3.polynomialIdentity_4 j.2 hE)).symm
  have steps : IsWindowRangeWeight p (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) :=
      IsWindowRangeWeight.mprInProof fun l hl => (filterIndicatorBase (hI l hl)).smul _
  rw [S.toNNRealIdentity_5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left isOpenMemTarget (by positivity))

end Windows

open Classical in
theorem coreExpBound : ArithmeticAllDegreesFormCondition_71 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := coreInProof_6 (existsAlgebraicClosureZMod p) W
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := c.W')
  obtain ⟨S⟩ := nonempty_primePowerFiltrationSystem_of_seven_le D hp
  have h : ∀ l ∈ Λ, ResidueGeometry.IsAdmissibleWindow p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodRuleTower D η l := fun l => (strictMonoEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => existsZeta (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zetaInProof_4, hK', e'⟩ := c.zModEqComb 𝒥 hK
  have hw : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ := ⟨h, hd⟩
  refine ⟨zetaInProof_4, ⟨hK', fun hNeInProof hI lam hlam => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.logLeNatAbs Unit, c.g, c.F, towerImpl (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.evalEqZero_2 (e l j E hE))⟩⟩
  have ok := gamSubmodule hw hNeInProof hI hlam
  obtain ⟨ξ, hξ⟩ := sc p W c D S (submoduleInProof_132 η Λ) lam m isOpenSubmodule (submoduleInclusion hI) ok
  obtain ⟨zilberPinkHeightsIdentity, subringMembership_3⟩ := gamIdentity_33 hw hlam
  have zeta := S.lamInProof_3 (n := m + 1) ok.pf ok.le
  rw [zilberPinkHeightsIdentity, subringMembership_3] at zeta
  rw [zilberPinkHeightsIdentity] at hξ
  refine ⟨backInProof c (S.gramEqDet (gam (submoduleInProof_132 η Λ)) (m + 1)), ξ, smulGram c zeta, hξ, fun E a hE => ?_⟩
  have tendstoGtElimDistinct : Ultralimits.tendstoGtElimDistinct zetaInProof_4 E a = c.evalEqZero_2 (Ultralimits.tendstoGtElimDistinct 𝒥 E a) := e' _ _
  rw [tendstoGtElimDistinct]
  exact (congrArg (· ^ 2) (c.isometryInProof.dist_eq _ _)).trans_le
    (distLeLam_9 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hlam E a hE)

end Arithmetic.AllDegreesForm

end

end
