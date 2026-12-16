module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.TendstoFinsetSumOnePoint
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => Frobenius.ofPerfectRing K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → OneCoordFiltration M) (s : OnePoint K)

private theorem onePointIdentity_53 (f : ℕ) : tendstoFinsetSum Λ nd y s f =
    ((Λ).Q f)⁻¹ • dualNumber_5 (nd.trans (onePoint_14 Λ f)) (fun v => (Λ).Q f • y v) (f * (Λ).q ^ f) ((Λ).down f s) := rfl

private theorem xIdentity_198 {x : OneCoordFiltration M} (h : Tendsto (tendstoFinsetSum Λ nd y s) atTop (𝓝 x)) : haveILimUnder_2 p nd y s = x :=
  tendsto_nhds_unique (tendstoAtTop_7 p nd y s) h

theorem powIdentityPowZeroEq {R : ℕ} (h : ∀ v, IsIntegerStepWithin (y v) R) : haveILimUnder_2 p nd y s = dualNumber_5 nd y R s := by
  have hQ : (Λ).Q 0 = 1 := by simp [Frobenius.Q]
  have hr : ∀ t, (Λ).down 0 t = t := fun t => by simp [Frobenius.down]
  rw [distLeZeroDistBoundEq nd s (f := 0) fun v => by rw [hQ, one_smul]; exact h v]
  simp only [existsNumberFieldFinrank, hQ, hr, inv_one, one_smul, show nd.trans (onePoint_14 Λ 0) = nd from Function.Embedding.ext fun v => hr _]

theorem levelEq {aEqZero_2 : Fin k' ↪ OnePoint K} {y' : Fin k' → OneCoordFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, aEqZero_2 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : haveILimUnder_2 p aEqZero_2 y' s = haveILimUnder_2 p nd y s := by
  refine xIdentity_198 p aEqZero_2 y' s ((tendstoAtTop_7 p nd y s).congr fun f => ?_)
  rw [onePointIdentity_53, onePointIdentity_53, zIdentityOneNeZeroEq (nd.trans (onePoint_14 Λ f)) (fun v => (Λ).Q f • y v) _ _ e
    (y' := fun v => (Λ).Q f • y' v) (fun v => by simp [hn]) (fun v => by simp [hy]) fun w hw => by simp [h0 w hw]]

theorem matrixBound_92 (u : OneCoordFiltration M) : ∑ v, conePairing (y v) u ≤ conePairing (haveILimUnder_2 p nd y s) u := by
  have hip : ∀ {x : ℕ → OneCoordFiltration M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => conePairing (x f) u) atTop (𝓝 (conePairing x₀ u)) :=
    fun {_ x₀} hx => by
      simpa only [Function.comp_def] using ((RadialMetricAction.continuousGtMatrix (X := OneCoordFiltration M)).tendsto (x₀, u)).comp
        (hx.prodMk_nhds tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => hip (tendstoGtLab p (y v)))
    (hip (tendstoAtTop_7 p nd y s)) fun f => ?_
  simp only [onePointIdentity_53, lab, matrixIdentity_4, ← Finset.mul_sum]
  gcongr
  exact matrixBound_90 _ _ _ _ u

theorem sumIdentity_157 : (haveILimUnder_2 p nd y s).firstMoment = ∑ v, (y v).firstMoment := by
  refine tendsto_nhds_unique ((L2Filtration.continuousInProof_7.tendsto _).comp (tendstoAtTop_7 p nd y s)) ?_
  refine (tendsto_finsetSum _ fun v _ => (L2Filtration.continuousInProof_7.tendsto _).comp (tendstoGtLab p (y v))).congr fun f => ?_
  simp only [Function.comp_apply, onePointIdentity_53, lab, L2Filtration.mulIdentity_2, zIdentityIdentity_2, Finset.mul_sum]

theorem stepBoundInvNeZeroEq (s' : OnePoint K) : (haveILimUnder_2 p nd y s).rankMeasure = (haveILimUnder_2 p nd y s').rankMeasure :=
  L2Filtration.leAntisymmStepBoundEq (tendstoAtTop_7 p nd y s) (tendstoAtTop_7 p nd y s') fun f a => by
    rw [onePointIdentity_53, onePointIdentity_53, L2Filtration.stepBoundInProof (inv_ne_zero (valueNeZero_77 _ f)), L2Filtration.stepBoundInProof (inv_ne_zero (valueNeZero_77 _ f)),
      stepIdentity_38]

theorem memOfTendstoProdMkNhdsLe (h : ∀ v, y v ≤ y' v) : haveILimUnder_2 p nd y s ≤ haveILimUnder_2 p nd y' s :=
  L2Filtration.isClosedBound.mem_of_tendsto ((tendstoAtTop_7 p nd y s).prodMk_nhds (tendstoAtTop_7 p nd y' s)) <|
    .of_forall fun f => by
      simp only [Set.mem_ofPred_eq, onePointIdentity_53]
      exact L2Filtration.exactsLeRflLe _ (stepBoundLe _ _ _ _ _ fun v => L2Filtration.exactsLeRflLe _ (h v))

omit [Infinite K] in
private theorem zIdentityEqX {x : OneCoordFiltration M} {R R' : ℕ} (h : IsIntegerStepWithin x R) (hR : R ≤ R') : roundedTruncation R' x = x := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, NNReal.coe_natCast, sub_zero, div_one, one_mul, zero_add]
  rw [h.1 a]
  split_ifs with h1 h2
  · have : (R : ℝ) ≤ R' := mod_cast hR
    exact (top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith)))).symm
  · rfl
  · have : (R' : ℤ) < ⌈a⌉ := by exact_mod_cast not_le.1 h2
    exact (le_bot_iff.1 ((x.anti (by exact_mod_cast (by omega : (R : ℤ) + 1 ≤ ⌈a⌉))).trans h.2.2.le)).symm

omit [Infinite K] in
private theorem natAbsInProof_19 {x : OneCoordFiltration M} {R R' : ℕ} (h : IsIntegerStepWithin x R) (q : ℤ) (hR : R + q.natAbs ≤ R') :
    IsIntegerStepWithin (x.shift q) R' := by
  have hq : (R : ℝ) + |(q : ℝ)| ≤ R' := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [L2Filtration.natAbsEqStep]
  · rw [h.1, Int.ceil_sub_intCast, Int.cast_sub]
  · exact top_le_iff.1 (h.2.1.symm.le.trans (x.anti (by linarith [neg_abs_le (q : ℝ)])))
  · exact le_bot_iff.1 ((x.anti (by linarith [le_abs_self (q : ℝ)])).trans h.2.2.le)

theorem natAbsIdentity_28 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (q : Fin k → ℤ) :
    haveILimUnder_2 p nd (fun v => (w v).shift (q v / (Λ).Q f)) s = (haveILimUnder_2 p nd w s).shift (∑ v, q v / (Λ).Q f) := by
  have hQ := valueNeZero_77 Λ f
  have sh : ∀ v, (Λ).Q f • (w v).shift (q v / (Λ).Q f) = ((Λ).Q f • w v).shift (q v) := fun v => by
    rw [L2Filtration.natAbsIdentity_15 hQ, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hQ)]
  have hl : ∀ v, IsIntegerStepWithin ((Λ).Q f • (w v).shift (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [sh]
    exact natAbsInProof_19 (h v) _
      (by simpa using Finset.single_le_sum (fun v _ => (q v).natAbs.zero_le) (Finset.mem_univ v))
  have key := natAbsIdentity_14 (nd.trans (onePoint_14 Λ f)) (fun v => (Λ).Q f • w v)
    (fun v => (Λ).Q f • (w v).shift (q v / (Λ).Q f)) R _ ((Λ).down f s) q fun v => by
      rw [zIdentityEqX (h v) le_rfl, zIdentityEqX (hl v) le_rfl, sh]
  rw [distLeZeroDistBoundEq nd s h, distLeZeroDistBoundEq nd s (w := fun v => (w v).shift _) hl, existsNumberFieldFinrank, existsNumberFieldFinrank, key,
    L2Filtration.natAbsIdentity_15 (inv_ne_zero hQ)]
  simp [Finset.mul_sum, div_eq_inv_mul]

private theorem tendstoGtAtTop_54 (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have A : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_atTop_zero (a := c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' A tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    linarith [Int.sub_one_lt_floor (c * x)]
  · rw [div_le_iff₀ hx]
    exact Int.floor_le _

theorem natAbsIdentity_17 (c : Fin k → ℝ) :
    haveILimUnder_2 p nd (fun v => (y v).shift (c v)) s = (haveILimUnder_2 p nd y s).shift (∑ v, c v) := by
  have hc : ∀ v, Tendsto (fun f => ((⌊c v * (Λ).Q f⌋ : ℤ) : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) :=
    fun v => (tendstoGtAtTop_54 (c v)).comp (tendstoGtAtTop_46 p)
  refine tendsto_nhds_unique (tendstoGt_24 p nd s fun v => L2Filtration.tendstoGtNatAbs (tendstoGtLab p (y v)) (hc v)) ?_
  refine (L2Filtration.tendstoGtNatAbs (tendstoGt_24 p nd s fun v => tendstoGtLab p (y v))
    (tendsto_finsetSum _ fun v _ => hc v)).congr fun f => ?_
  exact (natAbsIdentity_28 p nd s (labGt_4 _ f y) _).symm

theorem tendstoNhdsUniqueContinuousGtEq (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → OneCoordFiltration M) : haveILimUnder_2 p nd y s = y 0 ⊞₂ y 1 :=
  xIdentity_198 p nd y s <| ((continuousGt.tendsto _).comp
    ((tendstoGtLab p (y 0)).prodMk_nhds (tendstoGtLab p (y 1)))).congr fun f => by
      simp only [Function.comp_apply, onePointIdentity_53, zIdentityIdentity_3, boxIdentity, lab]

theorem tendstoNhdsUniqueLabEq (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → OneCoordFiltration M) : haveILimUnder_2 p nd y s = y 0 :=
  xIdentity_198 p nd y s <| (tendstoGtLab p (y 0)).congr fun f => by rw [onePointIdentity_53, zIdentityIdentity_4]; rfl

theorem valueEqZero_315 (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → OneCoordFiltration M) : haveILimUnder_2 p nd y s = 0 :=
  xIdentity_198 p nd y s <| tendsto_const_nhds.congr fun f => by rw [onePointIdentity_53, dualNumberEqZero, RadialMetricAction.valueEqZero_10]

theorem onePointIdentity_38 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (e : ℕ) :
    haveILimUnder_2 p (nd.trans (onePoint_14 Λ e)) (fun v => (Λ).Q e • w v) ((Λ).down e s) = (Λ).Q e • haveILimUnder_2 p nd w s := by
  have hQ : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [smul_smul, addEqMul_16, mul_comm]
  have hnd : (nd.trans (onePoint_14 Λ e)).trans (onePoint_14 Λ f) = nd.trans (onePoint_14 Λ (f + e)) :=
    Function.Embedding.ext fun v => (addIdentity_219 _ f e _).symm
  rw [distLeZeroDistBoundEq _ _ (R := p ^ e * R) fun v => by rw [hQ]; exact h.lift e v, distLeZeroDistBoundEq nd s h,
    ← powIdentity_120 nd s h e]
  simp only [existsNumberFieldFinrank, hQ, hnd, ← addIdentity_219, smul_smul, addEqMul_16, mul_inv, ← mul_assoc, mul_inv_cancel₀ (valueNeZero_77 _ e), one_mul]

theorem onePointIdentity_27 (e : ℕ) :
    haveILimUnder_2 p (nd.trans (onePoint_14 Λ e)) (fun v => (Λ).Q e • y v) ((Λ).down e s) = (Λ).Q e • haveILimUnder_2 p nd y s := by
  have hs : ∀ {x : ℕ → OneCoordFiltration M} {x₀}, Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun f => (Λ).Q e • x f) atTop (𝓝 ((Λ).Q e • x₀)) :=
    fun hx => (RadialMetricAction.continuousGe.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hx)
  refine tendsto_nhds_unique (tendstoGt_24 p _ _ fun v => hs (tendstoGtLab p (y v))) ?_
  exact (hs (tendstoGt_24 p nd s fun v => tendstoGtLab p (y v))).congr fun f =>
    (onePointIdentity_38 p nd s (labGt_4 _ f y) e).symm

omit [Infinite K] in
theorem onePointIdentity_29 (f : ℕ) : (Λ).down f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := rfl

theorem levelRootEq [DecidableEq K] (γ : GL (Fin 2) K) {aEqZero_2 : Fin k ↪ OnePoint K} (h : ∀ v, aEqZero_2 v = γ • nd v) :
    haveILimUnder_2 p aEqZero_2 y (γ • s) = haveILimUnder_2 p nd y s := by
  have hr : ∀ f t, (Λ).down f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).down f t := fun f t => by
    rw [onePointIdentity_29, OnePoint.map_smul]
  refine xIdentity_198 p aEqZero_2 y (γ • s) ((tendstoAtTop_7 p nd y s).congr fun f => ?_)
  rw [onePointIdentity_53, onePointIdentity_53, hr, moveAddIdentityEq (nd.trans (onePoint_14 Λ f)) _ _ _ _ (aEqZero_2 := aEqZero_2.trans (onePoint_14 Λ f)) fun v => by
    change (Λ).down f (aEqZero_2 v) = _ • (Λ).down f (nd v); rw [h, hr]]

theorem appCone_3 {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    haveILimUnder_2 p nd (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (y v)) s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (haveILimUnder_2 p nd y s) :=
  xIdentity_198 p nd _ s <| ((FiniteMassSubmoduleSystem.isometryCone φ hφ).continuous.tendsto _ |>.comp (tendstoAtTop_7 p nd y s)).congr
    fun f => by simp only [Function.comp_apply, onePointIdentity_53, FiniteMassSubmoduleSystem.coneIdentity_2, ← appCone_4]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
