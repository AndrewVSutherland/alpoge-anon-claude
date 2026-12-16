module

public import P.Framework.PointHyperplaneModels.ModelConstruction.MatrixIdentity
public import P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {ε : ℝ} (Φ : ZModTailDistSigData X ε)
variable {a' : Action (eventuallyFixingGL p) N} (c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a') (b' : N.F)

def valuationSubringInProof (v : FpSpace p) : N.F := c.toLaxHom.mapFiltration (Φ.H v) ⊞₂ b'
variable {c b'}
theorem valuationSubringIdentity_12 (hb' : ∀ g, a'.smul g b' = b') (g : eventuallyFixingGL p) {v : FpSpace p} (hvImpl : v ≠ 0) :
    a'.smul g (valuationSubringInProof Φ c b' v) = valuationSubringInProof Φ c b' (g.1 v) := by
  unfold valuationSubringInProof
  rw [coneIdentityActIdentityEq, hb', ← Φ.hToLinearMapIdentity g v hvImpl]
  exact congrArg (· ⊞₂ b') (c.zModEq g _).symm
theorem matrixIdentity_274 (hb' : ∀ g, a'.smul g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    conePairing (valuationSubringInProof Φ c b' (pointVector s)) (valuationSubringInProof Φ c b' (pointVector t)) =
      conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) := by
  obtain ⟨g, h₀, h₁⟩ := existsSmulInvNeZero h
  rw [← h₀, ← h₁, ← valuationSubringIdentity_12 Φ hb' g (valueNeZero_3 0), ← valuationSubringIdentity_12 Φ hb' g (valueNeZero_3 1), matrixIdentity_104]
variable (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b')
include hc
theorem valuationSubringIdentity_31 (v : FpSpace p) : valuationSubringInProof Φ c b' v ⊞₂ c.toLaxHom.mapFiltration Φ.b = c.toLaxHom.mapFiltration (Φ.H v) :=
  hc.topInProof.symm.xIdentity_4 (hc.comapBound _).symm
theorem valuationSubringInProof_67 (v : FpSpace p) : L2Filtration.PairingsCancelOnSteps (c.toLaxHom.mapFiltration Φ.b) b' (valuationSubringInProof Φ c b' v) :=
  hc.topInProof.stepInProof (hc.comapBound _) hc.topInProof.constSmulConst
theorem matrixIdentity_760 (z : M.F) (v : FpSpace p) :
    conePairing (c.toLaxHom.mapFiltration z) (valuationSubringInProof Φ c b' v) =
      conePairing (c.toLaxHom.mapFiltration z) (c.toLaxHom.mapFiltration (Φ.H v)) - conePairing z Φ.b := by
  rw [valuationSubringInProof, hc.topInProof.symm.matrixBound (hc.comapBound _).symm (hc.comapBound z).symm]
  linarith [(hc.topInProof.sEqStep _).1 (hc.comapBound z), hc.lowIdentity z]
theorem matrixEqZero_95 {v : FpSpace p} (hvImpl : v ≠ 0) : conePairing (valuationSubringInProof Φ c b' v) (c.toLaxHom.mapFiltration Φ.b) = 0 := by
  rw [matrixIdentity, matrixIdentity_760 Φ hc, matrixIdentity (c.toLaxHom.mapFiltration Φ.b), hc.lowIdentity, matrixEqPow_2 Φ hvImpl, matrixEqPow, sub_self]
theorem valuationSubringEqPow_2 {v : FpSpace p} (hvImpl : v ≠ 0) :
    radius (valuationSubringInProof Φ c b' v) ^ 2 = radius Φ.H₀ ^ 2 - radius Φ.b ^ 2 := by
  rw [valuationSubringInProof, powEqMatrix, matrixIdentityLipschitzWithEq, matrixEqMatrixEq Φ hvImpl, (matrixIdentity_21 hc.topInProof).1, matrixIdentityLipschitzWithEq]
  linarith [(hc.topInProof.sEqStep _).1 (hc.comapBound (Φ.H v)), hc.lowIdentity (Φ.H v), matrixEqPow_2 Φ hvImpl]
theorem valuationSubringEqZero_3 : (valuationSubringInProof Φ c b' (e p 0)).firstMoment = 0 := by
  rw [valuationSubringInProof, L2Filtration.addIdentity, hc.topInProof.eNNRealLeBall, matrixAntisymmEq, matrixAntisymmEq, matrixEqKeyEq]
  exact add_neg_cancel _
theorem matrixNonpos_3 (hb' : ∀ g, a'.smul g b' = b') {ξ : N.F}
    (hξ : ∀ᶠ n in atTop, a'.smul (subgroupZMod_5 p 0 n) ξ = ξ) : conePairing (valuationSubringInProof Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, htbImpl⟩ := Φ.elimNeZero.impCompApplyEq ⟨(k + ·), add_right_injective k⟩
  refine tNonpos (ξ := ξ) (x := fun i => valuationSubringInProof Φ c b' (e p (k + i)))
    (fun n => (hx.powLeDist_6 (htbImpl ▸ hc) n).trans_eq (mul_comm _ _)) fun i => le_of_eq ?_
  rw [← matrixIdentity_104 a' (subgroupZMod_5 p 0 (k + i)), valuationSubringIdentity_12 Φ hb' _ (valueNeZero_3 0), equivIdentity_5,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem matrixNonpos_4 (hb' : ∀ g, a'.smul g b' = b') :
    conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) ≤ 0 :=
  matrixNonpos_3 Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn => by
    rw [valuationSubringIdentity_12 Φ hb' _ (valueNeZero_3 1), equivIdentity_5, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
theorem valuationSubringEqMatrix {x x' : M.F} (ho : L2Filtration.IsOpposite x x') (hb : L2Filtration.PairingsCancelOnSteps x x' Φ.b) {v : FpSpace p}
    (hH : L2Filtration.PairingsCancelOnSteps x x' (Φ.H v)) : L2Filtration.PairingsCancelOnSteps (c.toLaxHom.mapFiltration x) (c.toLaxHom.mapFiltration x') (valuationSubringInProof Φ c b' v) ∧
      conePairing (valuationSubringInProof Φ c b' v) (c.toLaxHom.mapFiltration x) = conePairing (Φ.H v) x - conePairing Φ.b x := by
  obtain ⟨o, -, kb'⟩ := topDistIdentity hc ho hb
  obtain ⟨traceEqMul, logInProof_5, -⟩ := matrixIdentity_36 _ o hH
  refine ⟨o.stepInProof traceEqMul kb', ?_⟩
  rw [valuationSubringInProof, matrixIdentity, o.matrixIdentity_15 traceEqMul kb', matrixIdentity (c.toLaxHom.mapFiltration x), logInProof_5, matrixIdentity Φ.b]
  linarith [(hc.topInProof.sEqStep _).1 (hc.comapBound x), hc.lowIdentity x]
theorem matrixBound_34 [IsAlgClosed K] (hM : M.mass = 1) (hl : X.IsBalancedAt 0 Φ.H₀) (t : ℝ≥0) :
    matrixInProof_54 (fun s => Φ.H (pointVector s) ⊞₂ t • X.h 0) ^ 2 ≤ matrixInProof_54 (fun s => valuationSubringInProof Φ c b' (pointVector s)) ^ 2 +
      (p + 1) ^ 2 * (radius Φ.b ^ 2 + t ^ 2 * radius (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0)) := by
  have hImageMonoIdentity := eqOrNeElim X 0
  have cardFactorial := eventuallyOfForall Φ hl
  obtain ⟨o, hKbCardFactorial, kb'⟩ := topDistIdentity hc hImageMonoIdentity cardFactorial
  have o' := o.symm.smul t
  have par := fun {z} (k : L2Filtration.PairingsCancelOnSteps (c.toLaxHom.mapFiltration (X.h 0)) (c.toLaxHom.mapFiltration (X.f 0)) z) =>
    (o.symm.iffStepAddComm.1 k).stepCondition t
  have primeWittVector_2 := fun s => valuationSubringEqMatrix Φ hc hImageMonoIdentity.symm cardFactorial.symm (matrixEqEventually Φ hl (valueNeZero_5 s)).symm
  obtain ⟨hIsOpenEqIsOpenLt, filterIdentity⟩ := matrixIdentityHnEq o' hc.topInProof (par hKbCardFactorial.symm) (par kb'.symm)
  have tendstoInProof_16 : conePairing Φ.b (X.h 0) = conePairing Φ.H₀ (X.h 0) := by
    linarith [matrixIdentity_197 Φ hl, (hImageMonoIdentity.sEqStep _).1 cardFactorial, (hImageMonoIdentity.sEqStep _).1 hl]
  have key : ∀ s, c.toLaxHom.mapFiltration (Φ.H (pointVector s) ⊞₂ t • X.h 0) =
      valuationSubringInProof Φ c b' (pointVector s) ⊞₂ (c.toLaxHom.mapFiltration Φ.b ⊞₂ t • c.toLaxHom.mapFiltration (X.h 0)) := fun s => by
    rw [antisymmMatrixBoundEq, matrixEq, ← valuationSubringIdentity_31 Φ hc (pointVector s), IdealIndRenameBindData.elimInProof o' (par (primeWittVector_2 s).1) (par hKbCardFactorial.symm)]
    rw [matrixEq, matrixIdentity_2, matrixIdentity_2,
      (matrixIdentity_36 _ o (matrixEqEventually Φ hl (valueNeZero_5 s))).2.2]
  have hn : radius (c.toLaxHom.mapFiltration Φ.b ⊞₂ t • c.toLaxHom.mapFiltration (X.h 0)) ^ 2 =
      radius Φ.b ^ 2 + t ^ 2 * radius (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0) := by
    rw [powEqMatrix, matrixIdentityLipschitzWithEq, valuationIdentity_3, matrixIdentityLipschitzWithEq, matrixIdentity_2, matrixIdentity (c.toLaxHom.mapFiltration Φ.b),
      hc.lowIdentity, matrixIdentity (X.h 0), (matrixIdentity_21 hImageMonoIdentity).1]
    linear_combination 2 * (t : ℝ) * (hImageMonoIdentity.sEqStep _).1 cardFactorial
  have e1 := matrixIdentity_366 ((subAppEq_2 c.toLaxHom).trans hM) (fun s => valuationSubringInProof Φ c b' (pointVector s)) hIsOpenEqIsOpenLt
    (fun s => (L2Filtration.IsOpposite.iffStepAddComm hIsOpenEqIsOpenLt).2 (filterIdentity _ (par (primeWittVector_2 s).1)
      (hc.topInProof.iffStepAddComm.1 (valuationSubringInProof_67 Φ hc _))))
    (Finset.sum_eq_zero fun s _ => by
      rw [IdealIndRenameBindData.matrixBound o' (par hKbCardFactorial.symm) (par (primeWittVector_2 s).1), matrixEqZero_95 Φ hc (valueNeZero_5 s),
        matrixIdentity_2, (primeWittVector_2 s).2, matrixIdentity_329 Φ (zModEq_2 X) (valueNeZero_5 s), tendstoInProof_16]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (valueNonneg _) (matrixBound_16 hM _ _) 2
end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
