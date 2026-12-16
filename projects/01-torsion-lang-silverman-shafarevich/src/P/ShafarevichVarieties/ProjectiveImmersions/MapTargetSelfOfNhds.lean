import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
import P.ShafarevichVarieties.ProjectiveImmersions.StarFderiv
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
namespace hMap_28
variable {n N d : ℕ} {J : Type} {G ξ : J → addSubmonoidInProof N}
theorem evalIffFilter {p : E n → E N} {y : E n} (h : AnalyticAtFderivCondition_2 p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem degreeEqValuation (fl : PosDefMatrixCondition) {p : E n → E N} {y : E n} (h : AnalyticAtFderivCondition_2 p y) (Y Y' : E n → E N) (a b : ℂ) (u : E n) (e : Y' y = b • Y y + a • p y + fderiv ℂ p y u) :
    evalEqZero_12 p Y' y = b • evalEqZero_12 p Y y + u := by
  refine ((fl n N p Y' y h).2.2.2.2.1 _).2 fun v => ?_
  have k : Y' y - fderiv ℂ p y (b • evalEqZero_12 p Y y + u) = b • (Y y - fderiv ℂ p y (evalEqZero_12 p Y y)) + a • p y := by
    rw [e, map_add, map_smul, smul_sub]
    abel
  rw [k]
  exact (starIdentity (evalIffFilter h) _ _ a b).trans (mul_eq_zero_of_right _ (((fl n N p Y y h).2.2.2.2.1 _).1 rfl v))
theorem subIdentity_93 (x u v : E N) (j : J) : instLogDetMax G x (u - v) j = instLogDetMax G x u j - instLogDetMax G x v j := by
  simp only [instLogDetMax, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Z : submonoidInProof_2 n} {ε : Z.M → FlipCondition N} {w : Z.M → E n} {f : Z.M → ℂ} {c c' : EtaleCoordinates n Z.M} {p p' : E n → E N} {m : Z.M} {v v' : E N}
variable (G ξ w f c p) in
def T (y : E n) (v : E N) : Prop := (∀ j, instLogDetMax G (p y) v j = eval (p y) (ξ j)) ∧ matrixInProof (p y) v = f (c.symm y) * matrixInProof (p y) (p y) ∧ evalEqZero_12 p (fun _ => v) y = chartAtEtaleCoordinates w c y
theorem submoduleEqM (fl : PosDefMatrixCondition) (h : IdealIndRenameBindData G ε c p m) (t : T G ξ w f c p (c m) v) (t' : T G ξ w f c p (c m) v') : v = v' := by
  obtain ⟨i, -, -, k⟩ := h.2.self_of_nhds
  obtain ⟨a, u, e⟩ := (k (v - v')).1 (_root_.funext fun j => (subIdentity_93 _ _ _ j).trans (sub_eq_zero.2 ((t.1 j).trans (t'.1 j).symm)))
  have s := degreeEqValuation fl i (fun _ => v') (fun _ => v) a 1 u (by rw [one_smul, add_assoc, ← e, add_sub_cancel])
  rw [t.2.2, t'.2.2, one_smul, left_eq_add] at s
  rw [s, map_zero, add_zero] at e
  have q : a * matrixInProof (p (c m)) (p (c m)) = 0 := (dotProduct_smul a _ _).symm.trans ((congrArg (matrixInProof (p (c m))) e.symm).trans
    ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 (t.2.1.trans t'.2.1.symm))))
  rwa [(mul_eq_zero.1 q).resolve_right (nz (evalIffFilter i)), zero_smul, sub_eq_zero] at e
theorem evalIff (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (a : ℂ) (h : ∀ j, instLogDetMax G x v j = eval x (ξ j)) (j : J) :
    instLogDetMax G (a • x) (a • v) j = eval (a • x) (ξ j) := (evalIdentity_144 (hG j) a x v).trans ((congrArg _ (h j)).trans (hom (hξ j) a x).symm)
theorem pullIdentity (fl : PosDefMatrixCondition) (pt : TopologicalSpaceAddSubmonoid) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : SourceChartAtCondition c) (h : IdealIndRenameBindData G ε c p m) (h' : IdealIndRenameBindData G ε c' p' m)
    (t : T G ξ w f c p (c m) v) : ∃ s : ℂ, p' (c' m) = s • p (c m) ∧ T G ξ w f c' p' (c' m) (s • v) := by
  obtain ⟨-, analyticAtInProof_75, s, as, hs⟩ := (pt n N d J Z.M G ε c c' p p' m).2 ((pt n N d J Z.M G ε c c' p p' m).1 h).1 ((pt n N d J Z.M G ε c' c p' p m).1 h').1
  have e : (c' ∘ c.symm) (c m) = c' m := congrArg c' (c.left_inv h.1)
  have q : p' (c' m) = s (c m) • p (c m) := (congrArg p' e).symm.trans hs.self_of_nhds.2
  have k := ((fl n N p (fun _ => v) (c m) h.2.self_of_nhds.1).2.2.2.2.2.2.2 p' (fun _ => s (c m) • v) (c' ∘ c.symm) s 0
    ((congrArg (AnalyticAtFderivCondition_2 p') e).mpr h'.2.self_of_nhds.1) analyticAtInProof_75 as (hs.mono fun _ k => k.2)).2 (by rw [zero_smul, add_zero])
  refine ⟨s (c m), q, ?_, ?_, ?_⟩
  · rw [q]
    exact evalIff hG hξ _ t.1
  · have := t.2.1
    rw [c.left_inv h.1] at this
    rw [q, c'.left_inv h'.1]
    exact (linearIndependentGtSubmodule _ _ _).trans ((congrArg _ this).trans ((mul_left_comm _ _ _).trans (congrArg _ (linearIndependentGtSubmodule _ _ _).symm)))
  · rw [e, t.2.2] at k
    rw [k]
    simp only [chartAtEtaleCoordinates, chartAtInProof, algebraicIndependentEqZero, c.left_inv h.1, c'.left_inv h'.1]
    exact differentialEqAevalAeval _ c c' (mem_chart_source _ m) h.1 (hc m m ⟨h.1, mem_chart_source _ m⟩).2 analyticAtInProof_75.differentiableAt _
theorem detLog (analyticAtGtPolynomial : NormedAddCommGroupNormedSpace_13) (fl : PosDefMatrixCondition) {μ : Z.M → E n →L[ℝ] E n} (pr : AddSubmonoidFormIsHomogeneousData d G Z ε) (lieLeNorm : IsHomogeneousEtaleCoordinates d G ξ ε μ) (hc : SourceChartAtCondition c) (h : IdealIndRenameBindData G ε c p m)
    (hw : ∀ x ∈ c.source, AbsoluteValueCastCondition μ c (chartAtEtaleCoordinates w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, isPullbackSpec l (f ∘ c.symm) (c x) = ∑ j, chartAtEtaleCoordinates w c (c x) j * pullToP Z.g c (c x) j l) :
    ∃ V, AnalyticAt ℂ V (c m) ∧ ∀ᶠ y in 𝓝 (c m), T G ξ w f c p y (V y) := by
  obtain ⟨Y, L⟩ := lieLeNorm.2.1 c p m hc h
  obtain ⟨H, hH⟩ : ∃ H, H = -evalEqZero_12 p Y - chartAtEtaleCoordinates w c := ⟨_, rfl⟩
  have aH : AnalyticAt ℂ H (c m) := analyticAtGtPolynomial n _ H _ (((lieLeNorm.2.2 c p Y m L).2.2.and (hw m h.1).1.2.2).mono fun y k => hH ▸
    differentiableAtInProof_3 (k.1.1.differentiableAt (by simp)) (k.2.1.differentiableAt (by simp)) fun u =>
      smul_right_injective (E n) (by norm_num : (1 / 2 : ℝ) ≠ 0) (DFunLike.congr_fun (k.1.2.symm.trans k.2.2) u))
  have ap := h.2.self_of_nhds.1.1
  obtain ⟨W, hW⟩ : ∃ W : E n → E N, W = Y + fun z => fderiv ℂ p z (H z) := ⟨_, rfl⟩
  have artinLSeriesCutOutInWeight_3 : AnalyticAt ℂ W (c m) := hW ▸ L.2.2.1.add (eNNRealIdentity ap aH)
  have eW : ∀ y, W y = Y y + fderiv ℂ p y (H y) := congrFun hW
  have logInProof_5 : ∀ y, H y = -evalEqZero_12 p Y y - chartAtEtaleCoordinates w c y := congrFun hH
  have hAnalyticAtIdentity_7 : AnalyticAt ℂ ((fun z => matrixInProof (p z) (W z) / matrixInProof (p z) (p z)) + f ∘ c.symm) (c m) := analyticAtGtPolynomial n _ _ _ (by
    filter_upwards [h.2, artinLSeriesCutOutInWeight_3.eventually_analyticAt, c.open_target.mem_nhds (c.map_source h.1), pr.metric c p m hc h] with y i a o g
    obtain ⟨-, s, q⟩ := hw _ (c.map_target o)
    rw [c.right_inv o] at s q
    refine differentiableAtInProof_13 (isHomogeneousEqEval i.1.1 a (evalIffFilter i.1)) (s.differentiableAt (by simp)) fun l => (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).1 ((smul_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (((fl n N p W y i.1).2.2.2.2.2.2.1 a).1 l) (q l)).trans ?_
    rw [degreeEqValuation fl i.1 Y W 0 1 (H y) (by rw [eW, one_smul, zero_smul, add_zero]), g, logInProof_5, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring)
  refine ⟨_, (hAnalyticAtIdentity_7.smul ap).sub artinLSeriesCutOutInWeight_3, ?_⟩
  filter_upwards [h.2, L.2.2.2] with y i k
  obtain ⟨a, ha⟩ : ∃ a, a = matrixInProof (p y) (W y) / matrixInProof (p y) (p y) + f (c.symm y) := ⟨_, rfl⟩
  refine (congrArg (fun a : ℂ => T G ξ w f c p y (a • p y - W y)) ha).mp ⟨fun j => ?_, ?_, ?_⟩
  · rw [show a • p y - W y = a • p y + fderiv ℂ p y (-H y) - Y y by rw [eW, map_neg]; abel, subIdentity_93, (i.2.2.2 _).2 ⟨_, _, rfl⟩, Pi.zero_apply]
    linear_combination -k j
  · have z : matrixInProof (p y) (p y) ≠ 0 := nz (evalIffFilter i.1)
    have : matrixInProof (p y) (a • p y - W y) = a * matrixInProof (p y) (p y) - matrixInProof (p y) (W y) := (dotProduct_sub _ _ _).trans (congrArg (· - _) (dotProduct_smul a _ _))
    rw [this, ha, add_mul, div_mul_cancel₀ _ z, add_sub_cancel_left]
  · rw [degreeEqValuation fl i.1 Y _ a (-1) (-H y) (show a • p y - W y = _ by rw [eW, map_neg, neg_one_smul]; abel), logInProof_5, neg_one_smul]
    abel
variable (G ξ ε w f) in
def S (x v : E N) : Prop := ∃ (c : EtaleCoordinates n Z.M) (p : E n → E N) (m : Z.M) (a : ℂ) (u : E N), a ≠ 0 ∧ SourceChartAtCondition c ∧ IdealIndRenameBindData G ε c p m ∧ x = a • p (c m) ∧ v = a • u ∧ T G ξ w f c p (c m) u
theorem S.submoduleEqM (fl : PosDefMatrixCondition) (pt : TopologicalSpaceAddSubmonoid) (pr : AddSubmonoidFormIsHomogeneousData d G Z ε) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (s : S G ξ ε w f x v) (s' : S G ξ ε w f x v') : v = v' := by
  obtain ⟨c, p, m, a, u, a0, hc, h, e, rfl, t⟩ := s
  obtain ⟨c', p', m', a', u', hRootIdentity, -, h', e', rfl, t'⟩ := s'
  have k : ∀ {c : EtaleCoordinates n Z.M} {p m} {a : ℂ}, a ≠ 0 → IdealIndRenameBindData G ε c p m → continuousLinearMapProj (a • p (c m)) = ε m := fun {c p m a} a0 h =>
    (Matrix.ext fun i j => asIdealLeFinrank _ a0 i j).trans (h.2.self_of_nhds.2.2.1.trans (congrArg ε (c.left_inv h.1)))
  obtain rfl : m = m' := pr.lines.1.injective ((k a0 h).symm.trans ((congrArg continuousLinearMapProj (e.symm.trans e')).trans (k hRootIdentity h')))
  obtain ⟨s, q, r⟩ := pullIdentity fl pt pr.form hξ hc h h' t
  rw [q, smul_smul, e] at e'
  rw [← hMap_28.submoduleEqM fl h' r t', smul_smul, smul_left_injective ℂ (evalIffFilter h.2.self_of_nhds.1) e']
end hMap_28
open hMap_28 in
theorem coneSmulNeZeroMap : NormedAddCommGroupNormedSpace_13 → PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidProjectiveVarieties → AddSubmonoidIsOpenCondition → fractionRingSubalgebraOpens_2 := by
  intro analyticAtGtPolynomial fl pt ge gc n N k d a b J _ U G Z ε evalEqZero_3 continuousLinearMapProj t ht ξ μ w f lieLeNorm hw
  have pr := continuousLinearMapProj t ht
  have cs : ∀ x ∈ coneImpl (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ coneImpl (G t) := fun x h a n => ⟨smul_ne_zero n h.1, fun j => (hom (pr.form j) a x).trans (mul_eq_zero_of_right _ (h.2 j))⟩
  have key : ∀ x ∈ coneImpl (G t), ∃ F : E N → E N, (∀ i, AnalyticAt ℂ (F · i) x) ∧ ∀ᶠ z in 𝓝 x, z ∈ coneImpl (G t) → S (G t) ξ (ε t) w f z (F z) := fun x hx => by
    obtain ⟨Ω, D, O, l, L, P, g, algebraMapInProof_198, evalAtomInProof, -, lx⟩ := ge n N k d a b J U G evalEqZero_3 t ht x hx
    have subfieldInProof_10 := (g.gEqInl t evalAtomInProof x ⟨hx, algebraMapInProof_198⟩ lx).1
    obtain ⟨A, -, φ, -, q⟩ := gc n N k d J G Ω D O l L P g ⟨_, subfieldInProof_10⟩
    obtain ⟨c, rfl, -, r⟩ := q t evalAtomInProof pr.form _ _ pr.lines
    have hc : SourceChartAtCondition c := (pr.differentiableAtGtTop c).2 fun m o => ⟨_, (r m o).2.2⟩
    obtain ⟨V, zMod_34, hV⟩ := detLog analyticAtGtPolynomial fl pr lieLeNorm hc (r _ (c.map_target subfieldInProof_10)).2.2 fun m o => hw c m hc o
    rw [c.right_inv subfieldInProof_10] at zMod_34 hV
    obtain ⟨e1, e2, e3Impl⟩ := hMap_28.ext l x L lx zMod_34
    refine ⟨_, e1, ?_⟩
    filter_upwards [e3Impl, e2.eventually (g.opensImpl.1.mem_nhds algebraMapInProof_198), ((L.continuous.tendsto x).comp e2).eventually hV] with z z0 hBijIdentity s hz
    obtain ⟨o, e⟩ := g.gEqInl t evalAtomInProof _ ⟨cs z hz _ (inv_ne_zero z0), hBijIdentity⟩ ((dotProduct_smul _ _ _).trans (inv_mul_cancel₀ z0))
    refine ⟨c, _, _, _, _, z0, hc, (r _ (c.map_target o)).2.2, ?_, rfl, ?_⟩
    · rw [c.right_inv o, e, smul_inv_smul₀ z0]
    · rw [c.right_inv o]
      exact s
  choose! F relIntermediateField hF using key
  have sF := fun x hx => (hF x hx).self_of_nhds hx
  refine ⟨fun i x => F x x i, fun i x hx => ⟨_, relIntermediateField x hx i, ?_⟩, fun x hx => ⟨fun i s s0 => ?_, fun j => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (hF x hx).filter_mono nhdsWithin_le_nhds] with z hz s
    exact congrFun ((sF z hz).submoduleEqM fl pt pr lieLeNorm.1 (s hz)) i
  · obtain ⟨c, p, m, a, u, a0, hc, h, e, e', r⟩ := sF x hx
    exact congrFun ((sF _ (cs x hx s s0)).submoduleEqM fl pt pr lieLeNorm.1 (v' := s • F x x)
      ⟨c, p, m, s * a, u, mul_ne_zero s0 a0, hc, h, (congrArg _ e).trans (smul_smul _ _ _), (congrArg _ e').trans (smul_smul _ _ _), r⟩) i
  · obtain ⟨c, p, m, a, u, -, -, -, e, e', r⟩ := sF x hx
    have := evalIff pr.form lieLeNorm.1 a r.1 j
    rwa [← e, ← e'] at this
end ProjectiveVarieties.Hodge
