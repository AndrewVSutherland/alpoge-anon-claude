module

public import P.Framework.PointHyperplaneModels.ModelConstruction.SigTail

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action G M}

theorem Action.matrixIdentity_111 (a : Action G M) (g : G) (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y :=
  matrixIdentity_20 _ _ x y

theorem Action.matrixIdentity_807 {u : M.F} (hu : ∀ g, a.smul g u = u) (g : G) (x : M.F) :
    conePairing (a.smul g x) u = conePairing x u := by
  rw [← a.matrixIdentity_111 g x u, hu]

theorem SublatticeMemMemIsComplData.lamEqFinrankIdentity (hc : SublatticeMemMemIsComplData a) {u : M.F} (hu : ∀ g, a.smul g u = u) :
    ∃ (N : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) (n n' : N.F),
      L2Filtration.IsOpposite n n' ∧ radius n = radius u ∧ (∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x)) ∧
        ∀ x, conePairing (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x) n = -conePairing x u := by
  obtain ⟨N, φ, h, v, hvImpl, hk⟩ := hc u hu
  refine ⟨N, φ, h, v, FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) u, hvImpl.symm, ?_, fun x => (hk x).symm, fun x => ?_⟩
  · rw [(matrixIdentity_21 hvImpl).1, coneIdentity_4]
  · linarith [(hvImpl.sEqStep _).1 (hk x), matrixIdentity_20 φ (h Unit) x u]

theorem SublatticeMemMemIsComplData.matrixBound_140 (hc : SublatticeMemMemIsComplData a) {u : M.F} (hu : ∀ g, a.smul g u = u) (x y : M.F) :
    conePairing (x ⊞₂ y) u ≤ conePairing x u + conePairing y u := by
  obtain ⟨N, φ, h, n, n', hn, -, hk, hip⟩ := hc.lamEqFinrankIdentity hu
  have hs := hn.matrixIdentity_15 (hk x) (hk y)
  simp only [← coneIdentity, matrixIdentity n, hip] at hs
  linarith

theorem SublatticeMemMemIsComplData.matrixBound_211 (hc : SublatticeMemMemIsComplData a) {u : M.F} (hu : ∀ g, a.smul g u = u) {t : ℝ}
    (ht : 0 ≤ t) : IsClosedConvexNonempty {x | conePairing x u ≤ t} := by
  refine ⟨isClosed_le (by unfold conePairing radius; fun_prop) continuous_const, fun x hx y hy s hs => ?_,
    ⟨0, by simpa using ht⟩⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [toNNRealIdentity_2 x y hs]
  refine (hc.matrixBound_140 hu _ _).trans ?_
  rw [matrixIdentity_4, matrixIdentity_4, Real.coe_toNNReal _ (by linarith [hs.2]),
    Real.coe_toNNReal _ hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1]

end Central

section IntermediateFieldAlgebraicClosure
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem equivSwapApplyLeftEq_3 (i j : ℕ) : (subgroupZMod_5 p i j).1 (e p i) = e p j := by
  simp [subgroupZMod_5]

theorem equivSwapApplyLeftEq_4 (i j : ℕ) : toLinearMapOnePoint (subgroupZMod_5 p i j) (coordFunctional p i) = coordFunctional p j := by
  simp [subgroupZMod_5]

theorem PointHyperplaneModel.equivIdentity_2 (X : PointHyperplaneModel a) (n : ℕ) : a.smul (subgroupZMod_5 p 0 n) (X.f 0) = X.f n := by
  rw [X.smul_F _ _ (valueNeZero_3 0), equivSwapApplyLeftEq_3]

theorem PointHyperplaneModel.equivIdentity_3 (X : PointHyperplaneModel a) (n : ℕ) : a.smul (subgroupZMod_5 p 0 n) (X.h 0) = X.h n :=
  (X.smul_H _ _ (eventuallyGtAtTopMono 0)).trans (congrArg X.H (equivSwapApplyLeftEq_4 0 n))

theorem eventuallyFixingGL.uIdentity_9 {v : FpSpace p} (hvImpl : v ≠ 0) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, hd⟩ := ringHomEqLamSubmodule (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 hvImpl)
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (fun _ : Fin 1 => v) φ hφ hd
  exact ⟨g, by simpa using (hg 0).1⟩

theorem PointHyperplaneModel.matrixNonpos_7 (X : PointHyperplaneModel a) {u : M.F} (hu : ∀ g, a.smul g u = u) :
    (∀ v ≠ 0, conePairing (X.F v) u ≤ 0) ∧ conePairing (X.h 0) u ≤ 0 := by
  have hF : ∀ v ≠ 0, conePairing (X.F v) u = conePairing (X.f 0) u := fun v hvImpl => by
    obtain ⟨g, rfl⟩ := eventuallyFixingGL.uIdentity_9 hvImpl
    rw [← X.smul_F g _ (valueNeZero_3 0), Action.matrixIdentity_807 hu]
  have hf := tNonpos (fun n => (X.powIdentity_44 (Function.Embedding.refl ℕ) n).1.le)
    fun i => (hF _ (valueNeZero_3 _)).ge
  refine ⟨fun v hvImpl => (hF v hvImpl).trans_le hf, tNonpos (ξ := u)
    (fun n => (X.powIdentity_44 (Function.Embedding.refl ℕ) n).2.le) fun i => ?_⟩
  change _ ≤ conePairing (X.h i) u
  rw [← X.equivIdentity_3 i, Action.matrixIdentity_807 hu]

variable {w : M.F} (hw : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) w = w)
include hw

theorem symmApplyEqLinearMapEq {g : eventuallyFixingGL p} {n : ℕ} (h : g.1 (e p 0) = e p n)
    (h' : toLinearMapOnePoint g (coordFunctional p 0) = coordFunctional p n) : a.smul g w = a.smul (subgroupZMod_5 p 0 n) w := by
  have fix : ∀ k : eventuallyFixingGL p, k.1 (e p 0) = e p 0 → toLinearMapOnePoint k (coordFunctional p 0) = coordFunctional p 0 →
      a.smul k w = w := fun k h₁ h₂ => (gIdentity_12 k h₁ h₂).elim fun k' hk => hk ▸ hw k'
  have hs := fix (subgroupZMod_5 p 0 n * subgroupZMod_5 p 0 n) (by simp [subgroupZMod_5, LinearEquiv.mul_apply])
    (by change toLinearMapOnePoint (subgroupZMod_5 p 0 n) (toLinearMapOnePoint (subgroupZMod_5 p 0 n) (coordFunctional p 0)) = _; simp [subgroupZMod_5])
  have hg := fix (subgroupZMod_5 p 0 n * g) (by simp [subgroupZMod_5, LinearEquiv.mul_apply, h])
    (by change toLinearMapOnePoint (subgroupZMod_5 p 0 n) (toLinearMapOnePoint g (coordFunctional p 0)) = _; rw [h']; simp [subgroupZMod_5])
  rw [Action.mulIdentity_47] at hs hg
  exact (isometryCone_2 _ _).injective (hg.trans hs.symm)

theorem subgroupZModIdentity_5 {g : eventuallyFixingGL p} {m n : ℕ} (h : g.1 (e p m) = e p n)
    (h' : toLinearMapOnePoint g (coordFunctional p m) = coordFunctional p n) :
    a.smul g (a.smul (subgroupZMod_5 p 0 m) w) = a.smul (subgroupZMod_5 p 0 n) w := by
  rw [← Action.mulIdentity_47]
  exact symmApplyEqLinearMapEq hw (by simp [subgroupZMod_5, LinearEquiv.mul_apply, h])
    (by change toLinearMapOnePoint g (toLinearMapOnePoint (subgroupZMod_5 p 0 m) (coordFunctional p 0)) = _; simp [subgroupZMod_5, h'])

theorem subgroupZModGt : IsometryEquivCondition fun n => a.smul (subgroupZMod_5 p 0 n) w := fun i j =>
  ⟨a.smul (subgroupZMod_5 p i j), isometryCone_2 _ _, coneIdentity_2 _ _,
    fun _ => subgroupZModIdentity_5 hw (by simp [subgroupZMod_5]) (by simp [subgroupZMod_5])⟩

theorem filterUpwardsGt (g : eventuallyFixingGL p) :
    a.smul g (trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) w) = trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) w := by
  refine (subgroupZModGt hw).isometryEquivEq (isometryCone_2 _ _) ?_
  filter_upwards [g.2, eventuallyFixingGL.finsuppLapplyIdentity_4 g] with n h₁ h₂
  exact subgroupZModIdentity_5 hw h₁ h₂

theorem matrixBound_99 {z : M.F} (hz : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) z = z) :
    conePairing z (a.smul (subgroupZMod_5 p 0 1) w) ≤ conePairing z (trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) w) := by
  rw [matrixIdentity, matrixIdentity z]
  refine (subgroupZModGt hw).tLeMatrix (eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : a.smul (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 k)) (a.smul (subgroupZMod_5 p 0 1) w) =
      a.smul (subgroupZMod_5 p 0 (k + 1)) w :=
    subgroupZModIdentity_5 hw (by rw [subgroupZModIdentity]; simp [subgroupZMod_5]) (by rw [subgroupZModIdentity]; simp [subgroupZMod_5])
  change _ = conePairing (a.smul (subgroupZMod_5 p 0 (k + 1)) w) z
  rw [← hk, ← Action.matrixIdentity_111 a (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 k)) (a.smul (subgroupZMod_5 p 0 1) w) z, hz]

end IntermediateFieldAlgebraicClosure

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {ε : ℝ} (Φ : ZModTailDistSigData X ε)

theorem ZModTailDistSigData.matrixLeMul_6 (hc : SublatticeMemMemIsComplData a) (hΦ : Φ.DerivationIntermediateFieldCondition ε) {u : M.F}
    (hu : ∀ g, a.smul g u = u) : conePairing Φ.fromBlocksIdentity u ≤ ε * radius u := by
  obtain ⟨N, φ, h, n, n', hn, hnuImpl, hk, hip⟩ := hc.lamEqFinrankIdentity hu
  have hX := X.matrixNonpos_7 hu
  have st := hΦ N φ h n n' hn hk
  simp only [hip, hnuImpl, Finset.sum_neg_distrib] at st
  have hsum : ∑ s, conePairing (X.F (pointVector s)) u ≤ 0 :=
    Finset.sum_nonpos fun s _ => hX.1 _ (valueNeZero_5 s)
  have hm : ∀ m, conePairing (Φ.H (e p m)) u ≤ ε * radius u := fun m => by
    rw [← equivSwapApplyLeftEq_3 0 m, ← Φ.hToLinearMapIdentity _ _ (valueNeZero_3 0), Action.matrixIdentity_807 hu]
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans Φ.norm
  have hb : conePairing Φ.b u ≤ ε * radius u :=
    Φ.elimNeZero.cMembership_2 (hc.matrixBound_211 hu (mul_nonneg hε (valueNonneg u))) (Eventually.of_forall hm)
  refine (hc.matrixBound_140 hu _ _).trans ?_
  rw [matrixIdentity_4]
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hX.2]

theorem ZModTailDistSigData.rangeEqEq {ε' : ℝ} (Ψ : ZModTailDistSigData X.evalIdentity_3 ε') (g : eventuallyFixingGL p) :
    a.smul (valuationEqOne_7 p succSuccInjective g) Ψ.fromBlocksIdentity = Ψ.fromBlocksIdentity := by
  have hΨ := Ψ.isAlgClosedUnusedSectionVarsEq (rankLeMinpoly p g)
  rwa [Action.subAppEq, rangeEq, starEqV] at hΨ

end ArithmeticProofFramework.ResidueGeometry
