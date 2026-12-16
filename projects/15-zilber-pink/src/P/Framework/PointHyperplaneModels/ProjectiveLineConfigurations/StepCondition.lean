module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
open RadialMetricAction IsCompleteCAT0

section Lattice
variable {L : Type*} [CompleteRankLattice L]

def StepCondition_7 (z b : L2Filtration L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem stepCondition_12 (A : ℝ≥0) (x : L2Filtration L) : StepCondition_7 (x.truncate A) x := by
  intro a; rw [L2Filtration.stepIdentity]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem StepCondition_7.comapBound {z b n n' : L2Filtration L} (h : StepCondition_7 z b) (hn : L2Filtration.IsOpposite n n')
    (hb : L2Filtration.PairingsCancelOnSteps n n' b) : L2Filtration.PairingsCancelOnSteps n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.supClosedInclusion
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

theorem infEqLeftSupEqLeft {z z' : L2Filtration L} (h : L2Filtration.IsOpposite z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : L2Filtration.PairingsCancelAt z z' A := by
  refine (h.sEqStep_2 A).2 fun a ha => ?_
  have c := h.isComplLinearMap ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (RealValuedLattice.aEqB_3 (sup_le l inf_le_left) ?_).symm
  have m₁ := RealValuedLattice.val_sup_add_val_inf (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, CompleteRankLattice.val_bot] at m₁
  have m₂ := RealValuedLattice.val_sup_add_val_inf (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, CompleteRankLattice.val_bot] at m₂
  linarith [RealValuedLattice.val_sup_add_val_inf A (z'.step (-a)), RealValuedLattice.strictMonotoneLe (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

theorem stepBoundInProof_22 {x : L2Filtration L} {B : ℝ} (hx : L2Filtration.LowStepFtopData x B) (y : L2Filtration L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, L2Filtration.stepBoundInProof_5 (z := y.shift B) (fun a b => ?_) s⟩
  · have e := L2Filtration.stepBoundInProof_3 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [L2Filtration.natAbsEqStep]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

theorem wIdentity_10 {z z' w : L2Filtration L} (h : L2Filtration.IsOpposite z z') (hw : L2Filtration.IsOpposite z w) (hk : L2Filtration.PairingsCancelOnSteps z z' w) :
    w = z' := h.equivEqZero hk h.constSmulConst (Eq.trans hw.symm (Eq.symm h.symm))

theorem distIdentity_75 {b b' z z' : L2Filtration L} (hb : L2Filtration.IsOpposite b b') (hz : L2Filtration.IsOpposite z z') (h : L2Filtration.PairingsCancelOnSteps b b' z')
    (h' : L2Filtration.PairingsCancelOnSteps z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.sEqStep z').1 h; have e₂ := (hz.sEqStep b).1 h'
  obtain ⟨n₁, -, -⟩ := matrixIdentity_21 hb; obtain ⟨n₂, -, -⟩ := matrixIdentity_21 hz
  simp only [conePairing, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem mulIdentity_191 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : L2Filtration L) :
    (k • x).truncate (k * A) = k • x.truncate A := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine L2Filtration.ext (funext fun a => ?_)
  simp only [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

theorem StepCondition_7.lawEq (d : FiniteMassSubmoduleSystem.LaxHom M N) {x b z : M.F} (h : StepCondition_7 z b)
    (hx : conePairing (d.mapFiltration x) (d.mapFiltration b) ≤ conePairing x b) : conePairing (d.mapFiltration x) (d.mapFiltration z) = conePairing x z := by
  have l := L2Filtration.distEq _ _ _ hx
  rw [L2Filtration.lowIdentity, L2Filtration.lowIdentity, L2Filtration.measureIdentity x z (μ := L2Filtration.jointRankMeasure (d.mapFiltration x) (d.mapFiltration z)) fun s t => ?_]
  simp only [L2Filtration.jointRankMeasure_Ici_prod_Ici, FiniteMassSubmoduleSystem.LaxHom.stepEqApp]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.app_top, inf_top_eq]; exact d.rank_app Unit _
  · simp only [d.subEqBot_9, inf_bot_eq, CompleteRankLattice.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [L2Filtration.jointRankMeasure_Ici_prod_Ici] at this; exact this

theorem StepCondition_7.valueNonnegPolynomialLe (d : FiniteMassSubmoduleSystem.LaxHom M N) {b z : M.F} (h : StepCondition_7 z b) :
    StepCondition_7 (d.mapFiltration z) (d.mapFiltration b) := by
  intro a; simp only [FiniteMassSubmoduleSystem.LaxHom.stepEqApp]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.app_top Unit), .inr (.inl d.subEqBot_9), .inr (.inr ⟨t, rfl⟩)]

theorem matrixIdentity_124 (d : FiniteMassSubmoduleSystem.LaxHom M N) {x x' : M.F} (h : L2Filtration.IsOpposite x x')
    (e : conePairing (d.mapFiltration x) (d.mapFiltration x') ≤ conePairing x x') : L2Filtration.IsOpposite (d.mapFiltration x) (d.mapFiltration x') := by
  rw [L2Filtration.IsOpposite, ← antisymmMatrixBoundEq d e, h, d.valueEqZero_66]

section StepSubmoduleSystemCondition
variable {c : FiniteMassSubmoduleSystem.LaxHom M N} {V : M.F} {V' : N.F} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c V V')
include h

theorem topDistIdentity {x x' : M.F} (ho : L2Filtration.IsOpposite x x') (hk : L2Filtration.PairingsCancelOnSteps x x' V) :
    L2Filtration.IsOpposite (c.mapFiltration x) (c.mapFiltration x') ∧ L2Filtration.PairingsCancelOnSteps (c.mapFiltration x) (c.mapFiltration x') (c.mapFiltration V) ∧
      L2Filtration.PairingsCancelOnSteps (c.mapFiltration x) (c.mapFiltration x') V' := by
  have o : L2Filtration.IsOpposite (c.mapFiltration x) (c.mapFiltration x') := c.supComm ho (h.distIdentity_6 (by
    rw [show x ⊞₂ x' = 0 from ho, matrixEqZero, (ho.sEqStep V).1 hk]))
  have k := (matrixIdentity_36 c o hk).1
  have e₁ := (h.topInProof.sEqStep _).1 (h.comapBound x); have e₂ := (h.topInProof.sEqStep _).1 (h.comapBound x')
  have e₃ := (o.sEqStep _).1 k
  refine ⟨o, k, (o.sEqStep _).2 ?_⟩
  rw [matrixIdentity (c.mapFiltration V), matrixIdentity (c.mapFiltration V)] at e₃; rw [matrixIdentity V', matrixIdentity V']; linarith

theorem topComapBoundEq {W : M.F} (ho : L2Filtration.IsOpposite V W) : c.mapFiltration W = V' :=
  wIdentity_10 h.topInProof (topDistIdentity h ho ho.constSmul).1 (h.comapBound W)
end StepSubmoduleSystemCondition

end ArithmeticProofFramework.ResidueGeometry.DistLeCoePosTheory
