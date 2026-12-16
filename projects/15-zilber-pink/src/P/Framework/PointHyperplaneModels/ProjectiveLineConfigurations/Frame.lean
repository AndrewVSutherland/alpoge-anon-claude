module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : FiniteMassSubmoduleSystem.{0} K}

theorem xEqY {X : Type*} [MetricSpace X] [RadialMetricAction X] {x y : X}
    (h : radius x ^ 2 + radius y ^ 2 ≤ 2 * conePairing x y) : x = y :=
  dist_le_zero.1 (by nlinarith [integrableOnEqIoi x y])

theorem matrixLePow_27 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) :
    2 * conePairing x y ≤ radius x ^ 2 + radius y ^ 2 := by
  nlinarith [integrableOnEqIoi x y]

theorem submonoidEndValuationBound (u : OneCoordFiltration M) : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) u).MatrixSubmonoidEndCondition := by
  simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9]

private theorem hIdentity_8 {N : Finset (OnePoint K)} {y y' : OnePoint K → OneCoordFiltration M} {h h' : MonotoneCharZeroCondition p M}
    (H : submonoidEnd.DegMatrixCondition N y h) (H' : submonoidEnd.DegMatrixCondition N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.filterLeDist H').trans (Finset.sum_nonpos fun v hvImpl => by rw [e v hvImpl, dist_self]))

private theorem submoduleEqSubmonoidEnd [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hz : IdealIndRenameBindData n n' z)
    {y : OnePoint K → OneCoordFiltration M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    submoduleInProof_34 p {a, b, c} y = submonoidEnd.coeffEqSupport _ z := by
  let w₀ : OnePoint K → OneCoordFiltration M := fun v => if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v => if v = b then 1 else 0
  let w₁ : OnePoint K → OneCoordFiltration M := fun v => w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → OneCoordFiltration M := fun v => w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, IdealIndRenameBindData n n' (w₀ v) := fun v => by
    by_cases h : v = c <;> simp [w₀, h, hz, evalIff_2]
  have p₁ : ∀ v, IdealIndRenameBindData n n' (w₁ v) := fun v => (p₀ v).box hn ((matrixIdentitySmul hn).smul _)
  have H₀ : submonoidEnd.DegMatrixCondition {a, b, c} w₀ (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) z) := by
    refine ⟨submonoidEndValuationBound z, fun ξ hξ => ?_, ?_⟩
    · simpa [submonoidEnd.TotalDegreeTopCondition, hab, hac, hbc, w₀, submonoidEnd.valueEqZero_29] using addLeMatrix p hbc 0 z hξ
    · rw [submonoidEnd.matrixIdentity_49, ← matrixEqPow, submonoidEnd.matrixIdentity_67]
      simp [w₀, hab, hac, hbc, matrixEqPow]
  have e₀ := hIdentity_8 (submoduleInProof_52 p _ w₀) H₀ fun _ _ => rfl
  refine (hIdentity_8 (submoduleInProof_52 p _ y) (submoduleInProof_52 p _ w₂) fun v hvImpl => ?_).trans
    (submonoidEnd.submonoidEndStepEq _ _ fun s => ?_)
  · simp at hvImpl
    rcases hvImpl with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [submoduleIdentity_2, submonoidEnd.zIdentity_3, sumIdentity_6 p _ w₁ s hn.symm
      (fun v _ => (hn.symm.sEqStep _).mpr (p₁ v).symm) β,
      sumIdentity_6 p _ w₀ s hn (fun v _ => (hn.sEqStep _).mpr (p₀ v)) α,
      ← submoduleIdentity_2, e₀, submonoidEnd.zIdentity_3]
    simpa [α, β, hab, hac, hbc] using hz.equivEqZero hn

theorem hnOnePointEq [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {y : OnePoint K → OneCoordFiltration M} (hn : L2Filtration.IsOpposite (y a) (y b))
    (hz : L2Filtration.PairingsCancelOnSteps (y a) (y b) (y c)) (s : OnePoint K) :
    frobeniusLimit p {a, b, c} y s = y c := by
  rw [← submoduleIdentity_2, submoduleEqSubmonoidEnd (p := p) hab hac hbc hn ((hn.sEqStep _).mp hz) rfl rfl rfl, submonoidEnd.zIdentity_3]

theorem logPos_3 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : OneCoordFiltration M) : ∃ l : OnePoint K → OneCoordFiltration M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : MonotoneCharZeroCondition p M,
        submonoidEnd.TotalDegreeTopCondition {a, b, c} l ξ = submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ + submonoidEnd.isIntegralToSubring c z ξ - ξ.ringHomEqSupport := by
  refine ⟨fun v => if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ => ?_⟩
  simp [submonoidEnd.TotalDegreeTopCondition, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem powLeMatrix_8 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : OneCoordFiltration M}
    (hn : L2Filtration.IsOpposite n n') (hz : IdealIndRenameBindData n n' z) {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    submonoidEnd.isIntegralToSubring a n ξ + submonoidEnd.isIntegralToSubring b n' ξ + submonoidEnd.isIntegralToSubring c z ξ - ξ.ringHomEqSupport ≤ conePairing ξ (submonoidEnd.coeffEqSupport _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := logPos_3 (p := p) hab hac hbc n n' z
  have h := (submoduleInProof_52 p {a, b, c} l).le ξ hξ
  rwa [hl, submoduleEqSubmonoidEnd hab hac hbc hn hz ha hb hc] at h

theorem submonoidEndBound_6 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : OneCoordFiltration M)
    {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ + submonoidEnd.isIntegralToSubring c z ξ - ξ.ringHomEqSupport + (conePairing x u + conePairing y u + conePairing z u) ≤
      submonoidEnd.isIntegralToSubring a x (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) + submonoidEnd.isIntegralToSubring b y (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) +
        submonoidEnd.isIntegralToSubring c z (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) - submonoidEnd.ringHomEqSupport (ξ ⊞₂ submonoidEnd.coeffEqSupport _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := logPos_3 (p := p) hab hac hbc x y z
  have h := submonoidEnd.addBound_18 {a, b, c} l hξ (submonoidEndValuationBound (p := p) u)
  simp only [hl, submonoidEnd.matrixIdentity_50] at h
  linarith [show (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) u).ringHomEqSupport = 0 by simp [submonoidEnd.ringHomEqSupport, submonoidEnd.matrixEqZero_9]]

theorem submonoidEndBound_10 {a b : OnePoint K} (hab : a ≠ b) {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n')
    {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) : submonoidEnd.isIntegralToSubring a n ξ + submonoidEnd.isIntegralToSubring b n' ξ ≤ ξ.ringHomEqSupport := by
  have h := (addLeMatrix p hab n n' hξ).trans (submonoidEnd.matrixBound_5 _ _ a)
  rw [submonoidEnd.zIdentity_3, show n ⊞₂ n' = 0 from hn, matrixEqZero] at h
  linarith

theorem submonoidEndLePow (s : OnePoint K) (z : OneCoordFiltration M) (ξ : MonotoneCharZeroCondition p M) :
    2 * submonoidEnd.isIntegralToSubring s z ξ ≤ radius z ^ 2 + radius ξ ^ 2 := by
  have h := matrixLePow_27 z (ξ.ringHomBound s)
  rw [submonoidEnd.matrixIdentityMatrixEq] at h
  linarith [submonoidEnd.matrixBound_3 (ξ := ξ) (s := s) (z := z)]

theorem zIdentity_19 {s : OnePoint K} {z : OneCoordFiltration M} {ξ : MonotoneCharZeroCondition p M}
    (h : radius z ^ 2 + radius ξ ^ 2 ≤ 2 * submonoidEnd.isIntegralToSubring s z ξ) : ξ.ringHomBound s = z :=
  (xEqY (by rw [submonoidEnd.matrixIdentityMatrixEq]; linarith [submonoidEnd.matrixBound_3 (ξ := ξ) (s := s) (z := z)])).symm

structure Frame (η : MonotoneCharZeroCondition p M) (a b c : OnePoint K) (n n' y : OneCoordFiltration M) : Prop where
  differentiableOnIdentity : a ≠ b
  ac : a ≠ c
  toAffinePoint : b ≠ c
  topInProof : L2Filtration.IsOpposite n n'
  fin : η.MatrixSubmonoidEndCondition
  dg : η.ringHomEqSupport ≤ submonoidEnd.isIntegralToSubring a n η + submonoidEnd.isIntegralToSubring b n' η
  full : radius y ^ 2 + radius η ^ 2 ≤ 2 * submonoidEnd.isIntegralToSubring c y η

namespace Frame
variable {η : MonotoneCharZeroCondition p M} {a b c : OnePoint K} {n n' y z : OneCoordFiltration M}

theorem matrixBound_147 (h : Frame η a b c n n' y) (hz : IdealIndRenameBindData n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    conePairing y z ≤ conePairing η (submonoidEnd.coeffEqSupport _ z) + ε * radius z ^ 2 / 2 := by
  have hy : radius η = radius y := by rw [← submonoidEnd.matrixIdentityMatrixEq (s := c), zIdentity_19 h.full]
  have h₁ := powLeMatrix_8 h.differentiableOnIdentity h.ac h.toAffinePoint h.topInProof (hz.smul ε) h.fin
  have h₂ := submonoidEnd.subLeDist (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := integrableOnEqIoi y (ε • z)
  have hf := h.full
  rw [submonoidEnd.matrixLintegralCongrEq, ← one_smul ℝ≥0 η, matrixIdentity_9, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, matrixIdentity_9, one_smul, valuationIdentity_3] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (radius y - dist y (ε • z)), h.dg]

theorem matrixIdentity_67 (h : Frame η a b c n n' y) (hz : IdealIndRenameBindData n n' z) : conePairing η (submonoidEnd.coeffEqSupport _ z) = conePairing y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he => ?_)
  · simpa [submonoidEnd.zIdentity_3, zIdentity_19 h.full] using
      submonoidEnd.matrixBound_5 (ξ := η) (η := submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) z) (s := c)
  · have hq : 0 < radius z ^ 2 + 1 := by positivity
    have h₁ : conePairing y z ≤ conePairing η (submonoidEnd.coeffEqSupport _ z) + e / (radius z ^ 2 + 1) * radius z ^ 2 / 2 :=
      h.matrixBound_147 hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (radius z ^ 2 + 1) * radius z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

theorem subIdentity_13 (h : Frame η a b c n n' y) (hz : IdealIndRenameBindData n n' z) :
    submonoidEnd.isIntegralToSubring a z η = submonoidEnd.isIntegralToSubring a n η + conePairing y (z ⊞₂ n') := by
  have hip := h.matrixIdentity_67 (hz.box h.topInProof (matrixIdentitySmul h.topInProof.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ addLeMatrix p h.differentiableOnIdentity z n' h.fin, h.dg]
  · have h₁ := submonoidEnd.addBound_8 (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [boxMidIdentityEq n, hz.symm.equivEqZero h.topInProof.symm, matrixIdentity, hip] at h₁
    linarith

end Frame

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
