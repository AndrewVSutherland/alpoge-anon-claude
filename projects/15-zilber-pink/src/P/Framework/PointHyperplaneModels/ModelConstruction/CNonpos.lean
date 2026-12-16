module

public import P.Framework.PointHyperplaneModels.ModelConstruction.TsubTsubEqMinTsubAddMin
public import P.Framework.PointHyperplaneModels.ModelConstruction.SigTail

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel PerfectRingInfiniteTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {Y G W Y₁ Y₂ : PointHyperplaneModel a} {Φ : ZModTailDistSigData Y 0}
theorem sigIdentity_3 {ε : ℝ} (h : Y₁ = Y₂) (Φ : ZModTailDistSigData Y₁ ε) :
    ∃ Ψ : ZModTailDistSigData Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.fromBlocksIdentity = Φ.fromBlocksIdentity := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem sumMatrix {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hn : Y.IsBalancedAt 0 n) (hn' : Y.IsBalancedAt 0 n')
    (hs : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (Y.F (pointVector s))) (h₁ : Φ.ElimInrCondition_2 0 n) (h₂ : Φ.ElimInrCondition_2 0 n') :
    L2Filtration.PairingsCancelOnSteps n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ => (h.sEqStep _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.comapBoundHA (by linarith [h₁ hn, h₂ hn'])
theorem sumMatrixInl (hc : Compatible G Y) (h₁ : Φ.ElimInrCondition_2 0 (G.f 2)) (h₂ : Φ.ElimInrCondition_2 0 (G.h 2)) :
    G.IsBalancedAt 2 Φ.H₀ :=
  sumMatrix (eqOrNeElim G 2) (eqOrNeExacts hc 0 2) (eqOrNeExacts_2 hc 0 2)
    (fun s => hc.symm.impTopSmulEq (eventuallyGtAtTopMono 2) (by simp) (valueNeZero_5 s)
      (.inl (by cases s <;> simp [pointVector]))) h₁ h₂
theorem sumMatrixStep (hc : Compatible G Y) (h₁ : Φ.ElimInrCondition_2 0 G.V) (h₂ : Φ.ElimInrCondition_2 0 G.V') :
    L2Filtration.PairingsCancelOnSteps G.V G.V' Φ.H₀ :=
  sumMatrix G.zeroNeOneSub ((eqOrNeElim Y 0).stepInProof (eqOrNeExacts hc 0 0) (eqOrNeExacts hc 0 1))
    ((eqOrNeElim Y 0).stepInProof (eqOrNeExacts_2 hc 0 0) (eqOrNeExacts_2 hc 0 1))
    (fun s => (hc.symm.setoidInProof_5 s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem matrixBoundMatrix {z : M.F} (h₀ : G.IsBalancedAt 0 z) (hV : L2Filtration.PairingsCancelOnSteps G.V G.V' z) :
    G.IsBalancedAt 1 z := by
  have o := eqOrNeElim G 0
  have k := G.topConstSmul
  have := (G.zeroNeOneSub.sEqStep z).1 hV
  rw [V, V', boxMidIdentityEq (G.f 0), boxMidIdentityEq (G.h 0), o.matrixBound k.2.2.1 h₀,
    o.symm.matrixBound k.2.2.2.symm h₀.symm] at this
  exact ((eqOrNeElim G 1).sEqStep z).2 (by linarith [(o.sEqStep z).1 h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem valueNonpos_11 {i : ℕ} {z : M.F} (h : G.IsBalancedAt i z) :
    polynomialMvPolynomial_2 (G.f i) (G.h i) z ≤ 0 := by
  rw [polynomialMvPolynomial_2, ((eqOrNeElim G i).sEqStep z).1 h, neg_zero]
theorem powBoundInProof_319 [IsAlgClosed K] (hM : M.mass = 1) (h₁ : IsBoxSum Y W Y₁)
    (h₂ : IsBoxSum W Y₂ Y) (v₁ : Φ.elimInr 0 Y₁) (v₂ : Φ.elimInr 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * polynomialMvPolynomial_2 (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * radius (W.f 0)) ^ 2 := by
  have o := eqOrNeElim Y 0
  have kf := eqOrNeExacts h₁.1.symm 0 0
  have hMap := eqOrNeExacts_2 h₁.1.symm 0 0
  have a₁ := v₁ (by rw [h₁.2.1]; exact o.stepInProof o.constSmul kf)
  have a₂ := v₂ (by rw [h₂.differentiableGtEval.1]; exact o.stepInProof o.constSmul hMap)
  rw [h₁.2.1, boxMidIdentityEq (Y.f 0), o.xIdentity_4 kf] at a₁
  rw [h₂.differentiableGtEval.1, boxMidIdentityEq (Y.f 0), o.xIdentity_4 hMap, (eqOrNeElim W 0).addMonoidAlgebraEqSupport] at a₂
  have n₁ := h₁.2.1 ▸ powEqMatrix (Y.f 0) (W.f 0)
  have n₂ := h₂.differentiableGtEval.1 ▸ powEqMatrix (Y.f 0) (W.h 0)
  rw [(eqOrNeElim W 0).matrixIdentity_61 (eqOrNeExacts h₁.1 0 0), (eqOrNeElim W 0).addMonoidAlgebraEqSupport] at n₂
  simp only [redIdentity_5 hM, zero_mul, add_zero] at a₁ a₂
  rw [polynomialMvPolynomial_2, matrixIdentity Φ.H₀, matrixIdentity Φ.H₀] at *
  nlinarith [sq_nonneg ((p + 1 : ℝ) * radius (W.f 0))]
theorem cNonpos {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  by_contra hc
  have hD : Tendsto (fun ε : ℝ≥0 => (ε : ℝ) * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).mul_const D).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h₁, h₂, h₃, h₄⟩ :=
    ((hu.eventually (lt_mem_nhds (by linarith : -(c / 2) < 0))).and
    ((hD.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c / 2))).and
    (eventually_mem_nhdsWithin.and h))).exists
  have hε : (0 : ℝ) < ε := NNReal.coe_pos.2 h₃
  rw [lt_div_iff₀ hε] at h₁
  nlinarith [mul_lt_mul_of_pos_left h₂ hε]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
