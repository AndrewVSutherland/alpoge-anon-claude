module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Isomorphic
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiLeENNReal

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory

section contInProof_2
variable {L : Type*} [CompleteRankLattice L]

theorem ioiDegBound_4 {f g k : L → ℝ} (pairIdentity : f ⊥ = 0) (g0Impl : g ⊥ = 0) (mvPolynomialInProof : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : L2Filtration L} (hx : (Set.range x.step).Finite) :
    L2Filtration.integratedDegree f x - L2Filtration.integratedDegree g x ≤ L2Filtration.integratedDegree k x := by
  have hf := ValBotLintegralLiminfLeTheory.integrableGtStep_10 pairIdentity hx
  have hg := ValBotLintegralLiminfLeTheory.integrableGtStep_10 g0Impl hx
  have hk := ValBotLintegralLiminfLeTheory.integrableGtStep_10 mvPolynomialInProof hx
  rw [ValBotLintegralLiminfLeTheory.degIdentity_2 hf, ValBotLintegralLiminfLeTheory.degIdentity_2 hg,
    ValBotLintegralLiminfLeTheory.degIdentity_2 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end contInProof_2

variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c : TopIntSmulSubData M} {F : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

private theorem submonoidEndLeMatrix_5 (y : M.F) (i : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.isIntegralToSubring s y (submonoidEnd_2.gen Λ (j + i) 𝔟 h) - submonoidEnd_2.isIntegralToSubring s ((Λ.Q j)⁻¹ • c.z) (submonoidEnd_2.gen Λ (j + i) 𝔟 h) ≤
      conePairing (L2Filtration.ofLatticeElement (F (submonoidEnd_2.gen Λ (j + i) 𝔟 h))) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [Frobenius.Q, pow_add]; push_cast; ring
  have hscImpl : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u => by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.starPos j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).valueNonnegPolynomialLe.mapFiltration u = c.valueNonnegPolynomialLe.mapFiltration u := fun u =>
    L2Filtration.ext (funext fun a => hF.smulIdentity_7 i (u.step a))
  have key := SaturatedFamily.subLeMatrix_2 (matrixNeZero_3 (Λ.down (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [smulIdentity_3, ← hscImpl, smulIdentity_2, ← hscImpl, hd, FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2, ← boxIdentity, matrixIdentity_2] at key
  rw [submonoidEnd_2.genIdentity_4, submonoidEnd_2.genIdentity_4, SaturatedFamily.submonoidEndSupportMonomial, SaturatedFamily.submonoidEndSupportMonomial, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.starPos (j + i)), subInProof_82, mul_comm]
  exact key

theorem submonoidEndLeMatrix (y : M.F) (x : submonoidEnd_2 Λ M) : submonoidEnd_2.isIntegralToSubring s y x - submonoidEnd_2.isIntegralToSubring s ((Λ.Q j)⁻¹ • c.z) x ≤
    conePairing (L2Filtration.ofLatticeElement (F x)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := radius y + radius z + radius w
  have hC : 0 ≤ C := by have := valueNonneg y; have := valueNonneg z; have := valueNonneg w; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := xMembership_9 j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(RealValuedLattice.rankDistance x (submonoidEnd_2.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := submonoidEnd_2.subLeMatrix s y x (submonoidEnd_2.gen Λ (j + i) 𝔟 h)
  have h2 := submonoidEnd_2.subLeMatrix s z (submonoidEnd_2.gen Λ (j + i) 𝔟 h) x
  have h3 := submonoidEndLeMatrix_5 hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (L2Filtration.matrixTopIdentity (F (submonoidEnd_2.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(RealValuedLattice.rankDistance (F (submonoidEnd_2.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.rankBound _ _)).trans_eq (by rw [RealValuedLattice.supCommInfCommEq])
  rw [RealValuedLattice.supCommInfCommEq] at h2
  have h6Impl := mul_le_mul_of_nonneg_left h5 (valueNonneg w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

theorem subLeMatrix (y : M.F) (ξ : submonoidEnd Λ M) : submonoidEnd.isIntegralToSubring s y ξ - submonoidEnd.isIntegralToSubring s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    conePairing (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z') (L2Filtration.mapRankPreserving F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have hSubmonoidEndIdentity_5 : ∀ u : M.F, submonoidEnd_2.isIntegralToSubring s u (⊥ : submonoidEnd_2 Λ M) = 0 := fun u => by
    rw [← submonoidEnd_2.subEqBot_7 (Λ := Λ), submonoidEnd_2.matrixIdentity_50, L2Filtration.botEqZero, matrixEqZero_2]
  have ctop : ∀ u : M.F, submonoidEnd_2.isIntegralToSubring s u (⊤ : submonoidEnd_2 Λ M) = u.firstMoment := fun u => by
    rw [← submonoidEnd_2.subEqTop_4 (Λ := Λ), submonoidEnd_2.matrixIdentity_50, L2Filtration.topIdentity_3]
  have cont : ∀ u : M.F, Continuous fun η : submonoidEnd Λ M => submonoidEnd.isIntegralToSubring s u η := fun u =>
    (LipschitzWith.of_le_add_mul' (radius u) fun η η' => by
      linarith [submonoidEnd.subLeDist_5 η η' s u]).continuous
  have hclImpl : IsClosed {η : submonoidEnd Λ M | submonoidEnd.isIntegralToSubring s y η - submonoidEnd.isIntegralToSubring s z η ≤ conePairing w (L2Filtration.mapRankPreserving F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (continuousGtMatrix.comp (continuous_const.prodMk (L2Filtration.lipschitzWithInProof F hF.val hF.top).continuous))
  refine hclImpl.closure_subset_iff.2 (fun η hη => ?_) (L2Filtration.dense_finiteRange ξ)
  have e : conePairing w (L2Filtration.mapRankPreserving F hF.val hF.top η) = L2Filtration.integratedDegree (fun x => conePairing (L2Filtration.ofLatticeElement (F x)) w) η := by
    rw [matrixIdentity, L2Filtration.degIdentityTopIdentityGt]; simp only [L2Filtration.integratedDegree, L2Filtration.stepIdentity_2, hF.top]
  simp only [Set.mem_ofPred_eq, submonoidEnd.isIntegralToSubring, e]
  refine ioiDegBound_4 (hSubmonoidEndIdentity_5 y) (hSubmonoidEndIdentity_5 z) (by rw [hF.numberFieldEqOne, L2Filtration.botEqZero, matrixEqZero_2]) ?_ (hF.submonoidEndLeMatrix y) hη
  rw [ctop, ctop, hF.top, L2Filtration.topIdentity_3, L2Filtration.addIdentity, FiniteMassSubmoduleSystem.LaxHom.matrixEq_3, L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2,
    c.topInProof.eNNRealLeBall]
  ring
end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
