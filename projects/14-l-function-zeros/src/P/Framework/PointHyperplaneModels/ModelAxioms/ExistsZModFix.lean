module

public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLe
public import P.Framework.PointHyperplaneModels.ModelAxioms.Const

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {G : Type} [Group G]

private theorem tendstoGtMatrix_27 {M : FiniteMassSubmoduleSystem.{0} K} {y u : ℕ → M.F} {v : M.F} {B : ℝ}
    (hy : ∀ n, radius (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => conePairing (y n) (u n) - conePairing (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := matrixLeDist_3 (y n) 0 (u n) v
  have h₂ := matrixLeDist_3 (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [matrixEqZero_2, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section StepLogCondition
variable {M : FiniteMassSubmoduleSystem.{0} K} {b b' : M.F} {c : ℕ → BinaryForms.TopIntSmulSubData M}
  (hc : ∀ n, ZIdentityComapBoundClipData b b' (n + 1) (c n))
include hc
theorem tendstoGtDist_13 :
    Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have matrixEqFinitePlace := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.mass)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((L2Filtration.tendstoGeAtTop b).comp matrixEqFinitePlace))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).filterLeDist n.succ_ne_zero) lim
theorem tendstoGtAtTop_72 (h : L2Filtration.IsOpposite b b') (x : M.F) :
    Tendsto (fun n => conePairing ((c n).valueNonnegPolynomialLe.mapFiltration x) b) atTop (𝓝 (conePairing x b)) ∧
      Tendsto (fun n => conePairing ((c n).valueNonnegPolynomialLe.mapFiltration x) b') atTop (𝓝 (-conePairing x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (tendstoGtDist_13 hc)
  have hw' : Tendsto (fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z') atTop (𝓝 b') :=
    tendsto_iff_dist_tendsto_zero.2 ((tendstoGtDist_13 hc).congr fun n => ((hc n).dist_le' h).symm)
  have valuationLePow n : radius ((c n).valueNonnegPolynomialLe.mapFiltration x) ≤ radius x := ((c n).valueNonnegPolynomialLe.matrixIdentityEq_3 x).le
  have sum n := ((c n).topInProof.sEqStep _).1 (sIdentity_31 (c n) x)
  have isOpenMemTarget := (tendstoGtMatrix_27 (y := fun _ => x) (fun _ => le_rfl) hw).add_const (conePairing x b)
  simp only [sub_add_cancel, zero_add] at isOpenMemTarget
  have l₁ := isOpenMemTarget.sub (tendstoGtMatrix_27 valuationLePow hw)
  have l₂ := isOpenMemTarget.neg.sub (tendstoGtMatrix_27 valuationLePow hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n => ?_, l₂.congr fun n => ?_⟩ <;>
    simp only [matrixIdentity_2, eq_neg_of_add_eq_zero_right (sum n), (c n).lawEq] <;> ring
theorem distBound_216 (h : L2Filtration.IsOpposite b b') {N : FiniteMassSubmoduleSystem.{0} K} {g : FiniteMassSubmoduleSystem.LaxHom M N} {V' : N.F}
    (hg : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe g b V') (n : ℕ) (x y : M.F) :
    dist (g.mapFiltration x) (g.mapFiltration y) ≤ dist ((c n).valueNonnegPolynomialLe.mapFiltration x) ((c n).valueNonnegPolynomialLe.mapFiltration y) := by
  have topInProof := matrixIdentity_124 g h (by rw [matrixIdentity, hg.lowIdentity, matrixIdentity])
  have statement_eq_proof_type z : g.mapFiltration ((c n).valueNonnegPolynomialLe.mapFiltration z) = g.mapFiltration z := (hc n).clipStepConditionEq n.succ_ne_zero g topInProof
    (hg.lowIdentity z).le (wIdentity_10 hg.topInProof topInProof (hg.comapBound b') ▸ hg.comapBound z)
  simpa [statement_eq_proof_type] using g.lipschitzWithInProof_2.dist_le_mul ((c n).valueNonnegPolynomialLe.mapFiltration x) ((c n).valueNonnegPolynomialLe.mapFiltration y)

end StepLogCondition

theorem topComapBound_2 {M N P : FiniteMassSubmoduleSystem.{0} K} {g : FiniteMassSubmoduleSystem.LaxHom M N} {D : FiniteMassSubmoduleSystem.LaxHom M P}
    {V : M.F} {V' : N.F} {W : P.F} (hg : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe g V V') (topInProof : L2Filtration.IsOpposite (D.mapFiltration V) W)
    (comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps (D.mapFiltration V) W (D.mapFiltration x)) (lowIdentity : ∀ x, conePairing (D.mapFiltration x) (D.mapFiltration V) = conePairing x V)
    (le : ∀ x y, dist (g.mapFiltration x) (g.mapFiltration y) ≤ dist (D.mapFiltration x) (D.mapFiltration y)) :
    FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe D V W := by
  have shift (t : ℝ≥0) z : D.mapFiltration (z ⊞₂ t • V) = D.mapFiltration z ⊞₂ t • D.mapFiltration V := by
    rw [D.continuousContinuousEq, D.continuousContinuousEq_2]
    rw [D.continuousContinuousEq_2, matrixIdentity_2, matrixIdentity_2, lowIdentity]
  have ge x y : dist (D.mapFiltration x) (D.mapFiltration y) ≤ dist (g.mapFiltration x) (g.mapFiltration y) := by
    refine hg.distIdentity_59 x y ▸ le_ciInf fun t => ?_
    rw [← (topInProof.smul t).distBound (topInProof.smulStepCondition (comapBound x) t) (topInProof.smulStepCondition (comapBound y) t),
      ← shift, ← shift]
    simpa using D.lipschitzWithInProof_2.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨topInProof, comapBound, lowIdentity, fun x y => le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
theorem existsExtSrc (S : MetricSpaceCountablePolynomialDep K G) (b b' : S.src.M.F) (h : L2Filtration.IsOpposite (S.d.linearMapIff b) (S.d.linearMapIff b'))
    (hb : ∀ g, S.src.a.smul g b = b) (hb' : ∀ g, S.src.a.smul g b' = b') :
    ∃ (T : MetricSpaceCountablePolynomialDep K G) (E : Ext S T) (c : ZModSubAppLeComapData S.src.a T.src.a),
      FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom b (E.i.linearMapIff b') ∧ (∀ x, L2Filtration.PairingsCancelOnSteps b b' x → c.linearMapIff x = E.i.linearMapIff x) ∧
      ∀ x, conePairing (S.d.linearMapIff x) (S.d.linearMapIff b) ≤ conePairing x b → L2Filtration.PairingsCancelOnSteps (S.d.linearMapIff b) (S.d.linearMapIff b') (S.d.linearMapIff x) →
        T.d.linearMapIff (c.linearMapIff x) = E.i'.linearMapIff (S.d.linearMapIff x) := by
  have hopImpl := matrixIdentityMatrixBound S.d.toLaxHom h
  choose c hc using fun n : ℕ => existsComapBoundInvInv hopImpl n.succ_ne_zero
  have mLeN_3 := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.mass = 1 := fun _ => S.src.one
  obtain ⟨D, hgr, hfil⟩ := E.U.clsIdentity_2 one Set.univ univ_mem fun n _ => (c n).valueNonnegPolynomialLe
  have lim x := hfil x _ fun _ _ => rfl
  have comapBoundZeroLeOneLe x (hx : L2Filtration.PairingsCancelOnSteps b b' x) : D.mapFiltration x = E.i.linearMapIff x := by
    rw [(lim x).2, E.limIdentity_6]
    exact congrArg _ (funext fun n => xIdentity_69 (c n) ((hc n).comapBound x hx))
  have hConstSmulIdentity := comapBoundZeroLeOneLe b hopImpl.constSmul
  have matrixEqStar_2 x : conePairing (D.mapFiltration x) (E.i.linearMapIff b) = conePairing x b ∧ conePairing (D.mapFiltration x) (E.i.linearMapIff b') = -conePairing x b := by
    have l := tendstoGtAtTop_72 hc hopImpl x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left mLeN_3),
      tendsto_nhds_unique ?_ (l.2.mono_left mLeN_3)⟩ <;>
      rw [(lim x).2, E.limIdentity_6] <;> exact E.U.tendstoGtLim one (lim x).1 (valuationPrimes.const _)
  obtain ⟨N, g, V', hg⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv S.src.M b
  have topInProof : L2Filtration.IsOpposite (D.mapFiltration b) (E.i.linearMapIff b') := hConstSmulIdentity ▸ (coneInProof_5 _ _).2 hopImpl
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A => ?_⟩,
    topComapBound_2 hg topInProof (fun x => (topInProof.sEqStep _).2 ?_) (fun x => hConstSmulIdentity ▸ (matrixEqStar_2 x).1)
      (fun x y => ?_), comapBoundZeroLeOneLe, fun x hip hk => ?_⟩
  · rw [hgr ι _ _ fun _ _ => rfl, hgr ι A _ fun _ _ => rfl, E.act]
    refine congrArg _ (funext fun n => ?_)
    have fix := (hc n).isLocalRingIdentity hopImpl _ g (hb g) (hb' g)
    exact appIdentity_33 _ _ g fix.1 fix.2 ι A
  · rw [hConstSmulIdentity, (matrixEqStar_2 x).1, (matrixEqStar_2 x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.tendstoGtDist one (lim x).1 (lim y).1)
      (.of_forall fun n => distBound_216 hc hopImpl hg n x y)
  · show T.d.linearMapIff (D.mapFiltration x) = _
    rw [(lim x).2, E.limIdentity_5 (lim x).1, E.limIdentity_4]
    exact congrArg _ (funext fun n => (hc n).clipStepConditionEq n.succ_ne_zero S.d.toLaxHom h hip hk)
theorem existsZModFix (O : FamIsClosedIInterData K G) (V : O.M.F) (hV : ∀ g, O.a.smul g V = V) :
    ∃ (O' : FamIsClosedIInterData K G) (c : ZModSubAppLeComapData O.a O'.a) (V' : O'.M.F),
      FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom V V' ∧ ∀ g, O'.a.smul g V' = V' := by
  obtain ⟨N, d, V', a', grImpl, zMod_5, fix, -⟩ := FiniteMassSubmoduleSystem.existsSub O.M V ⟨O.a.toAction, O.a.rank_hom_app⟩ hV
  exact ⟨⟨N, ⟨a'.toAction, a'.logLeNatAbs⟩, (subAppEq_2 d).trans O.one⟩, ⟨d, zMod_5⟩, V', grImpl, fix⟩

end ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
