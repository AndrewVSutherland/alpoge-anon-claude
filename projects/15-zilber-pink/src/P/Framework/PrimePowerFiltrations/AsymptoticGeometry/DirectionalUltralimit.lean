module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ExistsSubfieldOnePoint
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.FilterEqIdealInclusion
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.UltrafilterOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

def UnifSqIntegrableDiff (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure (x d) (V d) ≤ ε

structure DirectionalUltralimit (a : Action Γ M) (V : ℕ → M.F) where
  N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)
  mass : N.mass = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  embed : FiniteMassSubmoduleSystem.LaxHom M N
  low : (ℕ → M.F) → N.F
  dist_low : ∀ x y, UnifSqIntegrableDiff V x → UnifSqIntegrableDiff V y →
    dist (low x) (low y) = ultralimit U fun d => asymptoticDist (V d) (x d) (y d)
  embed_eq_low : ∀ u, embed.mapFiltration u = low fun d => u ⊞₂ V d
  b : Action Γ N
  act_low : ∀ g x, UnifSqIntegrableDiff V x → b.smul g (low x) = low fun d => a.smul g (x d)
  act_embed : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (embed.app ι S) = embed.app ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, conePairing (V d) (fibZMod p C z s) ≤ ∑ v ∈ C, conePairing (V d) (z v)) →
    embed.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => embed.mapFiltration (z v)) s

theorem subgroupMulAction (hM : M.mass = 1) (a : Action Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.smul g (V d) = V d) : Nonempty (DirectionalUltralimit a V) := by
  let H : ℕ → Subgroup Γ := fun d =>
    @MulAction.stabilizer Γ M.F _ (IntegralMonoUltrafilterTheory.toF a).mulActionInProof (V d)
  choose N grImpl V' b filterInProof_3 fix zMod_5 bot using fun d =>
    existsSubfieldSub (a.comp (H d).subtype) (V d) fun g => g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteMassSubmoduleSystem.subGt 𝒰 N M.mass fun d => (grImpl d).eNNRealLeMetric.le
  obtain ⟨B, π, hπ, hB⟩ :=
    IntegralMonoUltrafilterTheory.filterEqIdealInclusion U H (fun g => h𝒰 (h g)) fun d => IntegralMonoUltrafilterTheory.toF (b d)
  have lamGt : ∀ x, UnifSqIntegrableDiff V x → L2Filtration.FilterDistCondition 𝒰 fun d => (grImpl d).mapFiltration (x d) ⊞₂ V' d := fun x hx ε hε => by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [L2Filtration.distEqMax, IntegralMonoUltrafilterTheory.measureIdentity_29 (filterInProof_3 d)]
    exact (integral_mono (IntegralMonoUltrafilterTheory.integrableGtMax (IntegralMonoUltrafilterTheory.memLpGt _ _) _)
      (IntegralMonoUltrafilterTheory.integrableGtMax (IntegralMonoUltrafilterTheory.memLpGt _ _) A) fun t =>
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [Real.le_coe_toNNReal A]) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.tendstoGtLam_4
              (tendsto_const_nhds.congr fun d => ((grImpl d).eNNRealLeMetric.trans hM).symm)
            U := 𝒰, hU := h𝒰, embed := U.valueNonnegPolynomialLe grImpl
            low := fun x => U.mvPolynomialIffHyperfilter fun d => (grImpl d).mapFiltration (x d) ⊞₂ V' d
            dist_low := fun x y hx hy => ((((U.subInProof_35 Unit).tendstoGtDist (lamGt x hx) (lamGt y hy)).congr
              fun d => IntegralMonoUltrafilterTheory.distEqMul_2 (filterInProof_3 d) (x d) (y d)).limUnder_eq).symm
            embed_eq_low := fun u => (U.appGt grImpl u).trans
              (congrArg U.mvPolynomialIffHyperfilter (funext fun d => (IntegralMonoUltrafilterTheory.lowIdentity_6 (filterInProof_3 d) u).symm))
            b := ⟨B.toAction, B.logLeNatAbs⟩
            act_low := fun g x hx => ?_
            act_embed := fun g ι _ S => ?_
            bot := fun C z s hV => IntegralMonoUltrafilterTheory.appGtInvFunGt C z s U grImpl
              (h𝒰 (hV.mono fun d hd => bot d C z s hd)) }⟩
  · refine (U.srcEqLim (b := B) (φ := fun d => (b d).hom (π g d)) (fun d => (b d).rank_hom_app _)
      (hB g Unit) (lamGt x hx)).trans
        ((U.subInProof_35 Unit).limsupCongrMonoEq ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    rw [FiniteMassSubmoduleSystem.coneIdentity]
    exact congrArg₂ (· ⊞₂ ·) (L2Filtration.ext (funext fun c => zMod_5 d k Unit _)) (fix d k)
  · rw [U.idealInclusionIdentity_8, U.idealInclusionIdentity_8]
    refine (hB g ι _).trans (U.clsIdentity ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    exact zMod_5 d k ι S

theorem eventuallyLeConstMono {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, differenceMeasure (x d) (V d) = differenceMeasure y y') : UnifSqIntegrableDiff V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((IntegralMonoUltrafilterTheory.tendstoGtDist_3 (IntegralMonoUltrafilterTheory.memLpGt y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd => hd ▸ hA⟩

theorem ofForallAtTopGt (V : ℕ → M.F) (u : M.F) : UnifSqIntegrableDiff V fun d => u ⊞₂ V d :=
  eventuallyLeConstMono (Eventually.of_forall fun d => IntegralMonoUltrafilterTheory.xIdentityEq (V d) u)

theorem UnifSqIntegrableDiff.congr {V x y : ℕ → M.F} (h : UnifSqIntegrableDiff V x) (e : ∀ᶠ d in atTop, x d = y d) : UnifSqIntegrableDiff V y :=
  fun ε hε => (h ε hε).imp fun _ hA => (hA.and e).mono fun _ ⟨hd, hxy⟩ => hxy ▸ hd

namespace DirectionalUltralimit

variable {a : Action Γ M} {V : ℕ → M.F} (T : DirectionalUltralimit a V)

private theorem atTopLeC {x : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.mass, hA.mono fun d hd => ?_⟩
  nlinarith [IntegralMonoUltrafilterTheory.distLeMax (x d) (V d) A, sq_nonneg (dist (x d) (V d) - 1)]

private theorem tendstoGtDistMeasure {x y : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) :
    Tendsto (fun d => asymptoticDist (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := atTopLeC hx
  obtain ⟨C', hC'⟩ := atTopLeC hy
  rw [T.dist_low x y hx hy]
  refine tendstoTendstoGt T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd => ?_))
  rw [abs_of_nonneg (distMeasureNonneg _ _ _)]
  exact (distMeasureBound _ _ _ _).trans (add_le_add ((distMeasureLeDist _ _ _).trans hd.1)
    ((distMeasureLeDist _ _ _).trans (by rw [dist_comm]; exact hd.2)))

theorem lowEqZero : T.low V = 0 := by
  simpa only [xIdentity, FiniteMassSubmoduleSystem.LaxHom.valueEqZero_66] using (T.embed_eq_low 0).symm

private theorem tendstoGtDist_16 {x : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (radius (T.low x))) := by
  have e := tendstoGtDistMeasure T hx
    ((ofForallAtTopGt V 0).congr (.of_forall fun d => xIdentity (V d)))
  rw [T.lowEqZero] at e
  simpa only [IntegralMonoUltrafilterTheory.distIdentity_66 (IntegralMonoUltrafilterTheory.matrixIdentity_31 _ _), radius] using e

private theorem tendstoGtDist_17 {x : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + radius u ^ 2 - asymptoticDist (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (conePairing (T.low x) (T.embed.mapFiltration u))) := by
  rw [conePairing, FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3, T.embed_eq_low u]
  exact ((((tendstoGtDist_16 T hx).pow 2).add_const _).sub
    ((tendstoGtDistMeasure T hx (ofForallAtTopGt V u)).pow 2)).div_const 2

theorem stepEq (g : Γ) (u : M.F) : T.b.smul g (T.embed.mapFiltration u) = T.embed.mapFiltration (a.smul g u) :=
  L2Filtration.ext (funext fun t => T.act_embed g Unit (u.step t))

theorem powEqFinrank_2 {x : ℕ → M.F} (h : UnifSqIntegrableDiff V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    radius (T.low x) = r :=
  tendsto_nhds_unique (tendstoGtDist_16 T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd => hd.symm))

theorem rLeMatrix {x : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ conePairing (x d) u - conePairing (V d) u) : r ≤ conePairing (T.low x) (T.embed.mapFiltration u) :=
  ge_of_tendsto (tendstoGtDist_17 T hx u)
    ((h.filter_mono T.hU).mono fun d hd => hd.trans (IntegralMonoUltrafilterTheory.matrixLeDist_4 (V d) (x d) u))

theorem lowEqR {x : ℕ → M.F} (h : UnifSqIntegrableDiff V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).firstMoment - (V d).firstMoment = r) : (T.low x).firstMoment = r := by
  have k : ∀ c : ℝ, T.embed.mapFiltration (L2Filtration.const c) = L2Filtration.const c := fun c => L2Filtration.constIdentity_6 _ _ _ c
  have contDiffAtGtMatrix : ∀ (z : M.F) (c : ℝ), conePairing z (L2Filtration.const c) = c * z.firstMoment := fun z c => by
    rw [matrixIdentity, L2Filtration.matrixEqMul]
  have a1 := T.rLeMatrix h (L2Filtration.const 1) (r := r) (e.mono fun d hd => by rw [contDiffAtGtMatrix, contDiffAtGtMatrix]; linarith)
  have a2 :=
    T.rLeMatrix h (L2Filtration.const (-1)) (r := -r) (e.mono fun d hd => by rw [contDiffAtGtMatrix, contDiffAtGtMatrix]; linarith)
  rw [k, matrixIdentity, L2Filtration.matrixEqMul] at a1 a2
  linarith

theorem distIdentity_27 {u u' : M.F} (h : ∀ᶠ d in atTop, conePairing (V d) (u ⊞₂ u') = conePairing (V d) u + conePairing (V d) u') :
    dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' ∧
      T.embed.mapFiltration (u ⊞₂ u') = T.embed.mapFiltration u ⊞₂ T.embed.mapFiltration u' := by
  have d1 : dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' := by
    rw [T.embed_eq_low u, T.embed_eq_low u']
    exact tendsto_nhds_unique (tendstoGtDistMeasure T (ofForallAtTopGt V u) (ofForallAtTopGt V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd => (IntegralMonoUltrafilterTheory.distIdentity_83 hd).symm))
  exact ⟨d1, T.embed.continuousContinuousEq (by simp only [conePairing, FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3, d1])⟩

theorem huMatrixEq (c : ℝ≥0) (u : M.F) : T.embed.mapFiltration (c • u) = c • T.embed.mapFiltration u := T.embed.continuousContinuousEq_2 c u

theorem distEqMul_2 {x y : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      conePairing (V d) (x d ⊞₂ y d) = conePairing (V d) (x d) + conePairing (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (tendstoGtDistMeasure T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd => ((IntegralMonoUltrafilterTheory.distIdentity_66 hd.1).trans hd.2).symm))

theorem distLeR_4 {x y : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (tendstoGtDistMeasure T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd => (distMeasureLeDist _ _ _).trans hd)

theorem lowIdentity_2 {x y : ℕ → M.F} (h : UnifSqIntegrableDiff V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.distLeR_4 h (h.congr e) (e.mono fun d hd => by rw [hd, dist_self]))

theorem lowIdentity_6 {x y z : ℕ → M.F} (hx : UnifSqIntegrableDiff V x) (hy : UnifSqIntegrableDiff V y) (hz : UnifSqIntegrableDiff V z)
    (h : ∀ᶠ d in atTop,
      conePairing (V d) (x d ⊞₂ y d) = conePairing (V d) (x d) + conePairing (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := tendstoGtDist_16 T hx
  have tb := tendstoGtDist_16 T hy
  have ev := h.filter_mono T.hU
  have hz2 : radius (T.low z) ^ 2 =
      2 * radius (T.low x) ^ 2 + 2 * radius (T.low y) ^ 2 - dist (T.low x) (T.low y) ^ 2 :=
    tendsto_nhds_unique ((tendstoGtDist_16 T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((tendstoGtDistMeasure T hx hy).pow 2) |>.congr' (ev.mono fun d hd => by
          dsimp only; rw [IntegralMonoUltrafilterTheory.distIdentity_66 hd.1, IntegralMonoUltrafilterTheory.distIdentity_68 hd.1 hd.2]))
  have hn : radius (T.low x ⊞₂ T.low y) ^ 2 = radius (T.low z) ^ 2 := by rw [powEqMatrix, hz2, conePairing]; ring
  have d1 : dist (T.low z) (T.low x) ≤ radius (T.low y) :=
    le_of_tendsto_of_tendsto (tendstoGtDistMeasure T hz hx) tb
      (ev.mono fun d hd => IntegralMonoUltrafilterTheory.distBound_128 hd.2)
  have d2 : dist (T.low z) (T.low y) ≤ radius (T.low x) :=
    le_of_tendsto_of_tendsto (tendstoGtDistMeasure T hz hy) ta
      (ev.mono fun d hd => IntegralMonoUltrafilterTheory.distBound_128 ((boxMidIdentityEq _ _).trans hd.2))
  refine (wIdentity ((pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, conePairing, conePairing]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2]

theorem lowIdentity_5 {x : ℕ → M.F} {u : M.F} (hx : UnifSqIntegrableDiff V x) (hz : UnifSqIntegrableDiff V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, conePairing (V d) (x d ⊞₂ u) = conePairing (V d) (x d) + conePairing (V d) u) :
    T.low x ⊞₂ T.embed.mapFiltration u = T.low fun d => x d ⊞₂ u := by
  rw [T.embed_eq_low u]
  refine T.lowIdentity_6 hx (ofForallAtTopGt V u) hz (h.mono fun d hd => ?_)
  have r := addIdentity_130 (V d) (x d) u hd 0 1
  simp only [RadialMetricAction.valueEqZero_3, one_smul, boxEqTop, zero_add] at r
  refine ⟨?_, r⟩
  rw [r, IntegralMonoUltrafilterTheory.matrixIdentity_31, hd, IntegralMonoUltrafilterTheory.matrixIdentity_31]
  ring

theorem atTopLow {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hk : ∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps n n' (V d)) :
    L2Filtration.IsOpposite (T.embed.mapFiltration n) (T.embed.mapFiltration n') ∧
    (∀ u, L2Filtration.PairingsCancelOnSteps n n' u → L2Filtration.PairingsCancelOnSteps (T.embed.mapFiltration n) (T.embed.mapFiltration n') (T.embed.mapFiltration u)) ∧
    ∀ x, UnifSqIntegrableDiff V x → (∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps n n' (x d)) →
      L2Filtration.PairingsCancelOnSteps (T.embed.mapFiltration n) (T.embed.mapFiltration n') (T.low x) := by
  have h0 : n ⊞₂ n' = 0 := h
  have topInProof : L2Filtration.IsOpposite (T.embed.mapFiltration n) (T.embed.mapFiltration n') := by
    have g := (T.distIdentity_27 (u := n) (u' := n') (hk.mono fun d hd => ?_)).2
    · show T.embed.mapFiltration n ⊞₂ T.embed.mapFiltration n' = 0
      rw [← g, h0, FiniteMassSubmoduleSystem.LaxHom.valueEqZero_66]
    · rw [h0, (h.sEqStep (V d)).1 hd]; simp [conePairing, radius]
  have low : ∀ x, UnifSqIntegrableDiff V x → (∀ᶠ d in atTop, L2Filtration.PairingsCancelOnSteps n n' (x d)) →
      L2Filtration.PairingsCancelOnSteps (T.embed.mapFiltration n) (T.embed.mapFiltration n') (T.low x) := fun x hx hxk => by
    rw [topInProof.sEqStep]
    refine le_antisymm (matrixNonpos_2 topInProof _)
      (ge_of_tendsto ((tendstoGtDist_17 T hx n).add (tendstoGtDist_17 T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd => ?_))
    linarith [IntegralMonoUltrafilterTheory.matrixLeDist_4 (V d) (x d) n, IntegralMonoUltrafilterTheory.matrixLeDist_4 (V d) (x d) n',
      (h.sEqStep _).1 hd.1, (h.sEqStep _).1 hd.2]
  refine ⟨topInProof, fun u hu => ?_, low⟩
  rw [T.embed_eq_low u]
  exact low _ (ofForallAtTopGt V u) (hk.mono fun d hd => h.stepInProof hu hd)

end DirectionalUltralimit

end ArithmeticProofFramework.ResidueGeometry
