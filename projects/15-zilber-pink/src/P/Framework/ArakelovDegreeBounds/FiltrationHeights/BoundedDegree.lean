module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Drop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ZeroNeTopSupMemTheory
namespace ClosedSubmoduleSystem
variable (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ]

def limUnderAtTop_2 (S : T.toSubmoduleSystem.Sub ι) (n : T.toSubmoduleSystem.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S

def BoundedDegreeImpl (n : T.toSubmoduleSystem.Sub Unit) (φ : ℝ) : Prop := T.scale φ T.o ≤ n ∧ n ≤ T.scale (-φ) T.o

variable {T} {S S' : T.toSubmoduleSystem.Sub ι} {n n' : T.toSubmoduleSystem.Sub Unit}

theorem monotoneGtComapDistinct (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S := fun _ _ h =>
  comapDistinctBound_2 (inf_le_inf_left _ (subAddCancelSubNonnegLe (neg_le_neg h) hS.1)) (relDistinct_9 hS hn _)
    (relDistinct_8 hS inf_le_right)

theorem tendstoGtComapDistinct (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S) atTop (𝓝 (T.limUnderAtTop_2 S n)) := by
  have mono := monotoneGtComapDistinct hS hn
  have h := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.2 fun φ =>
    (mono (le_max_left φ 0)).trans (comapDistinctLeRel hS hn (le_max_right φ 0))⟩
  rwa [limUnderAtTop_2, h.limUnder_eq]

private theorem tendstoGtRel_18 (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.localRank S - (T.rel (T.scale (-φ) S) (n.pow ι)).toReal) atTop
      (𝓝 (T.limUnderAtTop_2 S n)) :=
  (tendstoGtComapDistinct hS hn).congr fun φ => comapDistinctEqRel_3 hS hn φ

theorem comapDistinctEqIntegralIdentity_2 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι ∧ T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S =
      T.toLatticeSystem.logIndex (n.pow ι) - T.toLatticeSystem.logIndex (n.pow ι ⊔ T.scale (-φ) S) + φ * T.localRank S := by
  have hN := subUnivIdentityMem (ι := ι) hn
  have mem : n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι :=
    (relIff ((T.C ι).sup_mem (T.L_le_C ι hN) (T.scale_mem_C _ S hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ hN).2 (T.toMeasuredSubmoduleSystem.relBound _ le_sup_left))
  have e := comapDistinctEqIntegralIdentity mem hN
  rw [comapDistinctEqRel le_sup_left, T.toMeasuredSubmoduleSystem.relIdentity_7] at e
  exact ⟨mem, by rw [comapDistinctEqRel_3 hS hn]; linarith⟩

theorem comapDistinctIdentity (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.scale (-φ) T.o) :
    T.limUnderAtTop_2 S n = T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S :=
  tendsto_nhds_unique (tendstoGtComapDistinct hS hn) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop φ).mono fun _ hψ => (congrArg (T.comapDistinct · S) (iocIdentity hS h hψ)).symm))

theorem comapDistinctBound (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toSubmoduleSystem.Sub ι}
    (h₁ : X ≤ n.pow ι) (h₂ : X ≤ T.scale (-φ) S) (hX : T.rel S X ≠ ∞) : T.comapDistinct X S ≤ T.limUnderAtTop_2 S n :=
  (comapDistinctBound_2 (le_inf h₁ h₂) hX (relDistinct_8 hS inf_le_right)).trans
    ((monotoneGtComapDistinct hS hn).ge_of_tendsto (tendstoGtComapDistinct hS hn) φ)

theorem valueEqZero_163 (hS : T.IsPure S) : T.limUnderAtTop_2 S T.o = 0 := by
  rw [comapDistinctIdentity hS submoduleSystemSubMem_2 (φ := 0) (le_of_eq (by rw [neg_zero, sIdentity (T.L_le_C _ submoduleSystemSubMem_2)])),
    neg_zero, sIdentity hS.1, inf_eq_right.2 hS.2.1, comapDistinctEqZero]

theorem subEqZero_2 (hn : n ∈ T.L Unit) : T.limUnderAtTop_2 (⊥ : T.toSubmoduleSystem.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendstoGtComapDistinct subEqZero_3.1 hn)
    (tendsto_const_nhds.congr fun φ => by rw [subEqBot_4, inf_bot_eq, comapDistinctEqZero])

theorem cardIdentity_6 (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 (T.o.pow ι) n = Fintype.card ι * T.toLatticeSystem.logIndex n := by
  have hN := subUnivIdentityMem (ι := ι) hn
  have hO := cardIdentity_5 (T := T) (ι := ι)
  have e : T.toLatticeSystem.logIndex (n.pow ι) = Fintype.card ι * T.toLatticeSystem.logIndex n := by
    simp only [LatticeSystem.logIndex, T.toMeasuredSubmoduleSystem.relEqCard, nIdentity, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    ring
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN)
    (fun _ => zero_le) fun _ => le_self_add
  have t0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_sub
    (T.toLatticeSystem.logIndex (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero, e] at t0
  refine tendsto_nhds_unique (tendstoGtComapDistinct hO.1 hn) (t0.congr fun φ => ?_)
  obtain ⟨mem, h⟩ := comapDistinctEqIntegralIdentity_2 hO.1 hn φ
  have e2 := comapDistinctEqIntegralIdentity mem (hSTendstoMem (-φ) (T.pow_mem ι))
  rw [comapDistinctEqRel le_sup_right, T.toMeasuredSubmoduleSystem.relIdentity, integralIdentityIdentity_6 _ (T.pow_mem ι), LatticeSystem.integralIdentityEqZero] at e2
  rw [h, hO.2, Function.comp_apply]
  linarith

theorem addIdentity_30 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.limUnderAtTop_2 S (T.scale (-ϑ) n) = T.limUnderAtTop_2 S n + ϑ * T.localRank S := by
  refine tendsto_nhds_unique (tendstoGtRel_18 hS (hSTendstoMem _ hn)) ((((tendstoGtRel_18 hS hn).comp
    (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.localRank S)).congr fun φ => ?_)
  rw [Function.comp_apply, id, ← univIdentitySupIdentityEq _ (T.L_le_C _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring,
    singleEqMul _ _ hS.1, relEqENNReal _ (T.scale_mem_C _ _ hS.1) (comapLinearMap (T.L_le_C _ hn))]
  ring

theorem directSumSubmodulesEqAdd_3 {S' : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S) (hS' : T.IsPure S') (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 (S.directSum S') n = T.limUnderAtTop_2 S n + T.limUnderAtTop_2 S' n :=
  tendsto_nhds_unique (tendstoGtRel_18 (hS.directSumSubmodules hS').1 hn)
    (((tendstoGtRel_18 hS hn).add (tendstoGtRel_18 hS' hn)).congr fun φ => by
      rw [(hS.directSumSubmodules hS').2, directSumSubmodulesIdentity_7 _ hS.1 hS'.1, SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, T.toMeasuredSubmoduleSystem.relIdentity_13,
        ENNReal.toReal_add (relDistinct_14 hS hn _) (relDistinct_14 hS' hn _)]
      ring)

theorem subLeCard_3 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.limUnderAtTop_2 S n - T.limUnderAtTop_2 S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendstoGtRel_18 hS hn).sub (tendstoGtRel_18 hS hn')) fun φ => ?_
  have ha := relDistinct_14 hS hn (-φ)
  have hb := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
    (ZeroNeTopSupMemTheory.relDistinct (T.L_le_C _ hn) hn')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩)
    (T.toMeasuredSubmoduleSystem.relEqCard ι n n' ▸ T.toMeasuredSubmoduleSystem.relBound_2 (T.scale (-φ) S) (n.pow ι) (n'.pow ι))
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem subLeMul_2 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BoundedDegreeImpl n φ) : |T.limUnderAtTop_2 S' n - T.limUnderAtTop_2 S n| ≤ φ * (T.localRank S' - T.localRank S) := by
  have hφ := valueNonneg_80 (hb.1.trans hb.2)
  have hr := hSLe hS' h
  have ha := relDistinct_14 hS hn (-φ)
  rw [comapDistinctIdentity hS hn hb.2, comapDistinctIdentity hS' hn hb.2, comapDistinctEqRel_3 hS hn, comapDistinctEqRel_3 hS' hn]
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ha⟩)
    (relLeENNReal_6 hS hS' h hφ hb.1)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le hφ) (sub_nonneg.2 hr))] at up
  have lo := ENNReal.toReal_mono (relDistinct_14 hS' hn _)
    (T.toMeasuredSubmoduleSystem.relBound_3 ((monotoneInProof (-φ) hS.1 hS'.1).2 h) (n.pow ι))
  rw [abs_le]
  constructor <;> linarith

theorem relLeS {S'' : T.toSubmoduleSystem.Sub ι} (hS : T.IsPure S) (hS' : T.IsPure S') (hS'' : T.IsPure S'')
    (h : S ⊔ S' ≤ S'') (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 S n + T.limUnderAtTop_2 S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.limUnderAtTop_2 S'' n + T.limUnderAtTop_2 (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendstoGtRel_18 hS hn).add (tendstoGtRel_18 hS' hn)).sub_const _)
    ((tendstoGtRel_18 hS'' hn).add (tendstoGtRel_18 (hS.degreeOfLeN hS') hn))
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have sub := T.toMeasuredSubmoduleSystem.relBound_19 (T.scale (-φ) S) (T.scale (-φ) S') (n.pow ι)
  rw [← supMemHSEq _ hS.1 hS'.1, ← infMemHSEq _ hS.1 hS'.1] at sub
  have triImpl := T.toMeasuredSubmoduleSystem.relBound_2 (T.scale (-φ) S'') (T.scale (-φ) (S ⊔ S')) (n.pow ι)
  rw [relEqENNReal _ hS''.1 ((T.C ι).sup_mem hS.1 hS'.1)] at triImpl
  have ha := relDistinct_14 hS hn (-φ)
  have hb := relDistinct_14 hS' hn (-φ)
  have key := calc T.rel (T.scale (-φ) S'') (n.pow ι) + T.rel (T.scale (-φ) (S ⊓ S')) (n.pow ι)
      _ ≤ T.rel S'' (S ⊔ S') + T.rel (T.scale (-φ) (S ⊔ S')) (n.pow ι) +
          T.rel (T.scale (-φ) (S ⊓ S')) (n.pow ι) :=
        add_le_add triImpl le_rfl
      _ ≤ T.rel S'' (S ⊔ S') +
          (T.rel (T.scale (-φ) S) (n.pow ι) + T.rel (T.scale (-φ) S') (n.pow ι)) := by
        rw [add_assoc]
        exact add_le_add le_rfl sub
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.add_ne_top.2 ⟨ha, hb⟩⟩) key
  rw [ENNReal.toReal_add hfin (ENNReal.add_ne_top.2 ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (relDistinct_14 hS'' hn _) (relDistinct_14 (hS.degreeOfLeN hS') hn _)] at this
  beta_reduce
  nlinarith [addLeS hS hS' hS'' h]

theorem submoduleSystemBound_2 (t : Matrix κ ι ℤ) {S' : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S)
    (hK : T.IsPure (S ⊓ SubmoduleSystem.Sub.comap t ⊥))
    (hS' : T.IsPure S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 S n ≤ T.limUnderAtTop_2 (S ⊓ SubmoduleSystem.Sub.comap t ⊥) n + T.limUnderAtTop_2 S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendstoGtRel_18 hS hn)
    (((tendstoGtRel_18 hK hn).add (tendstoGtRel_18 hS' hn)).add_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hRelBoundIdentity_3 := T.toMeasuredSubmoduleSystem.relBound_37 t (T.scale (-φ) S) (SubmoduleSystem.Sub.arithmeticActionSumMemLe t n)
  rw [← mapMatrixEqUnits _ t hS.1, ← subEqBot_4 (-φ), ← comapSubmoduleIdentity_8 _ t hS.1 (T.bot_mem' κ)] at hRelBoundIdentity_3
  have triImpl := T.toMeasuredSubmoduleSystem.relBound_2 (T.scale (-φ) S') (T.scale (-φ) (S.map t)) (n.pow κ)
  rw [relEqENNReal _ hS'.1 (T.map_mem_C t S hS.1)] at triImpl
  have ha := relDistinct_14 hS' hn (-φ)
  have hb := relDistinct_14 hK hn (-φ)
  have key := calc T.rel (T.scale (-φ) S') (n.pow κ) + T.rel (T.scale (-φ) (S ⊓ SubmoduleSystem.Sub.comap t ⊥)) (n.pow ι)
      _ ≤ T.rel S' (S.map t) + T.rel (T.scale (-φ) (S.map t)) (n.pow κ) +
          T.rel (T.scale (-φ) (S ⊓ SubmoduleSystem.Sub.comap t ⊥)) (n.pow ι) := add_le_add triImpl le_rfl
      _ ≤ T.rel S' (S.map t) + T.rel (T.scale (-φ) S) (n.pow ι) := by
        rw [add_assoc]
        exact add_le_add le_rfl hRelBoundIdentity_3
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, relDistinct_14 hS hn _⟩) key
  rw [ENNReal.toReal_add hfin (relDistinct_14 hS hn _), ENNReal.toReal_add ha hb] at this
  beta_reduce
  nlinarith [comapSubmoduleBound_3 t hS hK hS' h]

theorem limUnderEqInfCommEq [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (hS : T.IsPure S) (hn : n ∈ T.L Unit) : T.limUnderAtTop_2 (S.map t) n = T.limUnderAtTop_2 S n := by
  unfold limUnderAtTop_2
  congr 1
  funext φ
  rw [mapMatrixEqUnits _ t hS.1, inf_comm, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapSubmoduleIdentity_16 h, ClosedSubmoduleSystem.comapDistinct,
    ClosedSubmoduleSystem.comapDistinct, T.toMeasuredSubmoduleSystem.relIdentity_10 h, T.toMeasuredSubmoduleSystem.relIdentity_10 h, inf_comm (T.scale (-φ) S)]

theorem tendstoIdentity_3 (x : T.toLatticeSystem.X) : ∃ tr : ℕ → T.toLatticeSystem.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨ZeroNeTopSupMemTheory.trunc x, ZeroNeTopSupMemTheory.truncIdentity_8 x, ZeroNeTopSupMemTheory.tendstoTrunc x, ZeroNeTopSupMemTheory.tendstoGtRel_6 x⟩

theorem mvPolynomialIdentity_10 (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.BoundedDegreeImpl n φ) :
    ∃ x : T.toLatticeSystem.X, x.pt.1 = n :=
  ⟨ZeroNeTopSupMemTheory.valuationIdentity_4 hn hb.1 hb.2, rfl⟩

theorem relLeDist_2 (x x' : T.toLatticeSystem.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' :=
  ZeroNeTopSupMemTheory.relLeDist_2 x x'

theorem distLeRel (x x' : T.toLatticeSystem.X) {φ : ℝ} (h : T.BoundedDegreeImpl x.pt.1 φ)
    (h' : T.BoundedDegreeImpl x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  ZeroNeTopSupMemTheory.onePointLeCard x x' h.1 h.2 h'.1 h'.2

end ClosedSubmoduleSystem
end ArithmeticProofFramework
