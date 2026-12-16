module
public import P.ResidueGeometry.PrimeErrorTerms.Exact
public import P.ResidueGeometry.PrimeErrorTerms.ResAtTop
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TowerConstants
import P.ResidueGeometry.LiftingModels.PrimeLeIcc
import P.ResidueGeometry.PrimeErrorTerms.ExistsAlgebraicClosureZMod
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import P.ResidueGeometry.PrimeErrorTerms.DistLeMul
import P.ResidueGeometry.PrimeErrorTerms.UnusedSectionVars
import P.ResidueGeometry.ScaleRegimes.HbaseHr
import all P.ResidueGeometry.PrimeErrorTerms.ToNNRealLeOneLine
import all P.ResidueGeometry.PrimeErrorTerms.LeOfLtFilterUpwards
@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry

def zetaInProof (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hiEnd η l ^ 2 - lo η l ^ 2) / 2
def zetaInProof_2 (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hiEnd η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def LamSubmoduleCondition (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, window η l ⊆ windowRange p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, hiEnd η l ≤ lam) →
    ∃ ζ : Ultralimits.BotStepLinesCases W n,
    Ultralimits.SubmoduleZModSmulOnePointData ζ (zetaInProof η Λ) (zetaInProof_2 η Λ) lam ∧ ValuationSubringMvPolynomial ζ (zetaInProof η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n))
      (a : σ × Fin n → ℝ≥0),
      IsUniformLocal (fun ω α => E α ω) →
      dist (ζ E a) (Ultralimits.tendstoGtElimDistinct 𝒥 E a) ^ 2 ≤
        n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * windowMass η))

theorem existsZeta [W.IsDense] {D : PrimeDigitModel W} {l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l)
    (L : GoodRuleTower D η l) (n : ℕ) :
    ∃ T : SubReadSurjReadData D n η l, ∀ j, T.G j = (L.G j).up n :=
  SrcSubMembershipConstSrcData.primeLeIcc h L n

private def submoduleInProof_132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l

private theorem isOpenSubmodule : IsOpen (submoduleInProof_132 η Λ) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem powPos_14 {l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) :
    0 < (hiEnd η l ^ 2 - lo η l ^ 2) / 2 := by
  have analyticAtInProof : (0 : ℝ) < l := by linarith [h.expLeY]
  rw [hiEnd, lo]; nlinarith [mul_pos (mul_pos analyticAtInProof analyticAtInProof) h.eta_pos, sq_nonneg (l * η)]

omit [NeZero p] in
private theorem gamSubmodule (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hNeInProof : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    SubringLamCondition p (gam (submoduleInProof_132 η Λ)) lam := by
  refine ⟨filterGam isOpenSubmodule.measurableSet (Set.iUnion₂_subset hI), fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ submoduleInProof_132 η Λ
    · obtain ⟨l, hl', hEraseLeadNatDegreeLe⟩ := Set.mem_iUnion₂.1 hμ
      rw [gam, Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe]
      exact hEraseLeadNatDegreeLe.2.le.trans (hl l hl')
    · rw [gam, Set.indicator_of_notMem hμ]; exact zero_le
  · have k : weightInner p (gam (submoduleInProof_132 η Λ)) (gam (submoduleInProof_132 η Λ)) = _ := (measurePrimeIdentity_4 h hl).1
    rw [k]
    exact Finset.sum_pos (fun l hl' => powPos_14 (h.par l hl')) hNeInProof

open Classical in
private theorem lamGamSubmodule [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
    (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (L : ∀ l : Λ, GoodRuleTower D η l) (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        ((L l).G (j + 1)).up n E) :
    LamSubmoduleCondition 𝒥 := by
  intro hNeInProof hI lam hl
  have ok := gamSubmodule h hNeInProof hI hl
  obtain ⟨k, k₁, detBound⟩ := measurePrimeIdentity_4 h hl
  refine ⟨S.gramEqDet (gam (submoduleInProof_132 η Λ)) n, by rw [zetaInProof, zetaInProof_2, ← k, ← k₁]; exact S.lamInProof_3 ok.pf ok.le,
    by rw [zetaInProof, ← k]; exact S.exact isOpenSubmodule (Set.iUnion₂_subset hI) ok n, fun E a hE => ?_⟩
  rw [S.toNNRealIdentity_5 hI 𝒥 (fun l j E hE => (e l j E hE).trans (S.link η l (h.par l l.2) (hI l l.2)
    (L l) (j + 1) _ (PrimeCharPCondition_3.polynomialIdentity_4 (Nat.succ_le_of_lt j.2) hE)).symm) hE a]
  exact (S.distLeSum ok.pf (IsWindowRangeWeight.mprInProof fun l hl => (filterIndicatorBase (hI l hl)).smul _) hE a).trans
    (mul_le_mul_of_nonneg_left detBound (by positivity))

private theorem LamSubmoduleCondition.evalEqZero_2 (c : Core W) {𝒥 : ExpSymSubmoduleValuationSubringData c.W' n η Λ} (h : LamSubmoduleCondition 𝒥)
    {zetaInProof_4 : ExpSymSubmoduleValuationSubringData W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
      zetaInProof_4.comb E a = c.evalEqZero_2 (𝒥.comb E a)) :
    LamSubmoduleCondition zetaInProof_4 := by
  intro hNeInProof hI lam hl
  obtain ⟨ζ, hz, hx, hd⟩ := h hNeInProof hI lam hl
  refine ⟨backInProof c ζ, smulGram c hz, ValuationSubringMvPolynomial.evalEqZero_2 c hx, fun E a hE => ?_⟩
  rw [Ultralimits.tendstoGtElimDistinct, e]
  exact (c.isometryInProof.dist_eq _ _).symm ▸ hd E a hE

open Classical in
theorem combEqAdd_3 (W : ResidueGaussianGeometry p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η)
    (h4 : η < 1 / 4) (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p)
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ, (𝒥.SubmoduleZModCondition_2 ∧ LamSubmoduleCondition 𝒥) ∧ ∀ l : Λ, ∃ S : LamDenseIsDenseLamData W n l η,
      ∀ (j : Fin n) E, IsUniformLocal E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        S.evalEqZero_2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := coreInProof_6 (existsAlgebraicClosureZMod p) W
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := c.W')
  obtain ⟨S⟩ := nonempty_primePowerFiltrationSystem_of_seven_le D hp
  have par : ∀ l ∈ Λ, ResidueGeometry.IsAdmissibleWindow p η l := fun l hl' =>
    ResidueGeometry.IsAdmissibleWindow.baseUnfold hp h0 h4 (hl l hl').1 (hl l hl').2
  let L : ∀ l : Λ, GoodRuleTower D η l := fun l => (strictMonoEqUniv (par l l.2)).some
  choose T hT using fun l : Λ => existsZeta (par l l.2) (L l) n
  obtain ⟨𝒥, dualInProof_3, unit⟩ := combEqAdd par hd T hp ⟨h0, h4⟩
  obtain ⟨zetaInProof_4, hDual_34, he⟩ := c.zModEqComb 𝒥 dualInProof_3
  refine ⟨zetaInProof_4, ⟨hDual_34, LamSubmoduleCondition.evalEqZero_2 c (lamGamSubmodule S ⟨par, hd⟩ L 𝒥
    fun l j E hE => (unit l j E hE).trans (by rw [hT l])) he⟩, fun l => ?_⟩
  let site : LamDenseIsDenseLamData W n l η :=
    { W := c.W'
      φ := c.φ
      logLeNatAbs := c.logLeNatAbs Unit
      submoduleLocEq := c.g
      hConeEqSubmodule := c.F
      T := towerImpl (T l) (par l l.2) }
  refine ⟨site, fun j E hE => ?_⟩
  rw [he]
  exact congrArg c.evalEqZero_2 (unit l j E hE)

end Prime

theorem andLamBoundGt {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C} (h : d.NumberFieldAlgebraMapCondition C) :
    resAtTop d fun p _ _ _ 𝒥 => LamSubmoduleCondition (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := zLeValuationIdentity (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := existsAtTopLog (hc.and ((mulLePow_2 n (by omega : 1 ≤ C₀)).and (lamBound 2 1)))
  refine ⟨max b₀ 2, fun b hb' => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b (le_of_max_le_left hb'), eventually_ge_atTop 7,
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with J hJImpl hPowEqBy_15 oneLeLog_6 Λ hΛ hdisj
  set η := (Real.log J)⁻¹ ^ 2 with hη
  have b2Impl : 2 ≤ b := le_of_max_le_right hb'
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have powLeAdd_4 : 9 ≤ Real.log J ^ b := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) b2Impl)
  have hLtInProof : η < 1 / 4 := by
    rw [hη, inv_pow]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; nlinarith)
  have hl2Impl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ J := fun l hl => by
    have := (hJImpl l (hΛ l hl).1 (hΛ l hl).2).2.2
    rw [pow_one] at this
    exact ⟨by linarith [(hΛ l hl).1], this⟩
  have ex := fun (p : Nat.Primes) (hp : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (A.res p) n η Λ (by positivity) hLtInProof
      (fun l hl => ⟨(hl2Impl l hl).1, (hl2Impl l hl).2.trans (hJC.trans hp)⟩) hdisj
      (by exact_mod_cast (show (7 : ℝ) ≤ (p : ℕ) by linarith))
  choose 𝒥 measurableSetInProof_35 site hPolynomialBound using ex
  refine ⟨𝒥, fun p h h' => measurableSetInProof_35 p h h', fun l j z L hz hz' hL => ?_⟩
  have P := hJImpl l (hΛ l l.2).1 (hΛ l l.2).2
  let 𝒮 : FamImpl A n C₀ ⟨J, l⟩ := fun q => site q.1 q.2.1 q.2.2 l
  have hMulEqBy_2 : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    have h4 : Sc.logSubIff ⟨J, l⟩ n C₀ ≤ ((n + 4) * C₀ + 21) * Real.log J := P.2.1.2.1
    have := mul_le_mul_of_nonneg_right (show (10 * ((n + 4) * C₀ + 21) : ℝ) ≤
      (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) by exact_mod_cast le_max_right _ _)
      (show 0 ≤ Real.log J by linarith)
    linarith
  obtain ⟨y, hy, hlift⟩ := P.1 j 𝒮 z hMulEqBy_2 hz' L hL
  obtain ⟨supportLeLog, hcard, hgood⟩ := hlift
  have hAlgebraMapNeZero : 0 ≤ (l : ℝ) := by linarith [(hΛ l l.2).1]
  refine ⟨y, supportLeLog, hy.fin, hy.mean, ?_, ?_, ?_, hcard, fun p h h' hp E I hE dependsOnInProof_18 coeFinsetProd_2 hpr => ?_⟩
  · exact hy.range.2 _ (by simp only [Sc.t]; linarith)
  · exact (hy.range.mono (show (⟨J, l⟩ : Sc).t + 1 ≤ Real.log J + 2 by
      simp only [Sc.t]; linarith)).1
  · refine hy.ht.trans ?_
    have e : Sc.valuationIdentity_5 ⟨J, l⟩ * (((j : ℕ) + 1 : ℕ) : ℝ) * z =
        (1 + 3 / √(Real.log J)) * (j + 1) * lo η l * windowMass η * z := by
      simp only [Sc.valuationIdentity_5, Sc.t, Sc.subringMembership]; push_cast; ring
    rw [e]
    gcongr
    calc (l : ℝ) ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ hAlgebraMapNeZero (hΛ l l.2).2 c
      _ = Real.log J ^ (b * c) := (pow_mul _ _ _).symm
      _ ≤ Real.log J ^ _ := pow_le_pow_right₀ (by linarith) (by exact_mod_cast le_max_left _ _)
  · have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) (I : Set MixedAlphabetIndex) :=
      fun ω ω' e => by simp only [dependsOnIffElimInr.2 dependsOnInProof_18 e, dependsOnIffElimInr.2 coeFinsetProd_2 e]
    have hat : FilterPrimesPrimesCondition ⟨J, l⟩ E L := ⟨hE, by
      simpa [submoduleInProof_2, submoduleSizeUnivEq dep] using hpr⟩
    rw [hPolynomialBound p h h' l j E hE]
    refine (hgood ⟨p, h, h'⟩ hp E hat).trans ?_
    simp only [Sc.erImpl, Sc.t]
    linarith [show (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 by positivity]

end ArithmeticProofFramework.PrimePowerModules
