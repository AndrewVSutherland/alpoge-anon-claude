module

public import P.PrimeDigitModels.DigitModelConstruction.Chart

import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (bothInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory (matrixIdentity_51)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (grpOver spanIdentity spanEqZero asymptoticDist distMeasureLeDist distMeasureNonneg)
export _root_.ArithmeticProofFramework.ResidueGeometry (distMeasureBound smulBoxIdentityGe grpOverBound_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

section Cone

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type}

theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := ArithmeticProofFramework.ResidueGeometry.spanEqZero u

theorem spanIdentity {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v :=
  ArithmeticProofFramework.ResidueGeometry.spanIdentity h

theorem smulBox {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) : SmulBoxSpanDisjointUnionRightData 𝒦 := h.coneGen

theorem elimBoxEq_2 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) :=
  h.elimBoxEq_2 ha hb hc hd

theorem spanIdentity_5 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) : boxSum s u ⊞₂ boxSum s v = boxSum s fun i => u i ⊞₂ v i :=
  (h.spanIdentity_5 hu hvImpl).symm

theorem unfoldFderivEqEq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : grpOver u N = grpOver v N := by
  have e : ∀ z, ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (u i) ^ 2 =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (v i) ^ 2 := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi)]
  have s : ∀ (x : ℕ → X) z, dist z (grpOver x N) ^ 2 + ∑ i ∈ Finset.range (N + 1),
      1 / (N + 1 : ℝ) * dist (grpOver x N) (x i) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * dist z (x i) ^ 2 := fun x =>
    IsCompleteCAT0.distBound_36 _ _ x (fun _ _ => by positivity) (by simp; field_simp)
  have := s u (grpOver v N); have := s v (grpOver u N); rw [e, e] at *
  have := dist_comm (grpOver u N) (grpOver v N); have := @dist_nonneg _ _ (grpOver u N) (grpOver v N)
  exact dist_le_zero.1 (by nlinarith)

theorem xEqY {x y : X} (h : radius x ≤ radius y) (h' : radius y ^ 2 ≤ conePairing x y) : x = y :=
  ZeroSmulMetricSpaceTheory.xEqY (by nlinarith [pow_le_pow_left₀ (valueNonneg x) h 2])

end Cone

section filterPadicAlgCl

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem spanIdentity_14 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    boxSum {a, b} u = u a ⊞₂ u b := by
  obtain ⟨p, q, hl⟩ := List.length_eq_two.1
    (by rw [Finset.length_toList, Finset.card_pair h] : ({a, b} : Finset σ).toList.length = 2)
  have ha : a ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  have hb : b ∈ [p, q] := hl ▸ Finset.mem_toList.2 (by simp)
  unfold boxSum; rw [hl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, boxEqTop]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl h | rfl | exact boxMidIdentityEq _ _

theorem spanIdentity_6 (u : Fin 2 → M.F) : boxSum Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; exact spanIdentity_14 (by decide) u

theorem matrixIdentity_121 (x y : M.F) (c : ℝ≥0) : conePairing x (c • x ⊞₂ y) = c * radius x ^ 2 + conePairing x y := by
  rw [(smulBoxIdentityGe x y).add (c • x) ⟨c, 0, by simp [boxEqTop]⟩ y ⟨0, 1, by simp [boxMidIdentityEq, boxEqTop]⟩
    x ⟨1, 0, by simp [boxEqTop]⟩, matrixIdentity_2, matrixEqPow]

theorem powBoundInProof_89 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (grpOver x) atTop (𝓝 x₀))
    (hy : Tendsto (grpOver y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ fixInProof_5 finiteSet_5, L2Filtration.IsOpposite fixInProof_5 finiteSet_5 ∧ (∀ i ≤ N, L2Filtration.PairingsCancelOnSteps fixInProof_5 finiteSet_5 (y i) ∧ IsAsymptotic fixInProof_5 (x i) (y i)) ∧
      asymptoticDist Ξ x₀ y₀ ≤ asymptoticDist fixInProof_5 x₀ y₀) : radius x₀ ^ 2 + asymptoticDist Ξ x₀ y₀ ^ 2 ≤ radius y₀ ^ 2 := by
  have key : ∀ N, radius (grpOver x N) ^ 2 +
      max (asymptoticDist Ξ x₀ y₀ - dist x₀ (grpOver x N) - dist (grpOver y N) y₀) 0 ^ 2 ≤ radius (grpOver y N) ^ 2 :=
      fun N => by
    obtain ⟨fixInProof_5, finiteSet_5, ho, hk, hle⟩ := h N
    have b := grpOverBound_2 ho (fun i => (hk _ (min_le_right i N)).1)
      (fun i => (hk _ (min_le_right i N)).2) N
    have e : ∀ z : ℕ → M.F, grpOver (fun i => z (min i N)) N = grpOver z N := fun z =>
      unfoldFderivEqEq fun i hi => by simp [min_eq_left hi]
    rw [e x, e y] at b
    have hm : max (asymptoticDist Ξ x₀ y₀ - dist x₀ (grpOver x N) - dist (grpOver y N) y₀) 0 ≤
        asymptoticDist fixInProof_5 (grpOver x N) (grpOver y N) := max_le (by
          linarith [distMeasureBound fixInProof_5 x₀ (grpOver x N) y₀, distMeasureBound fixInProof_5 (grpOver x N) (grpOver y N) y₀,
            distMeasureLeDist fixInProof_5 x₀ (grpOver x N), distMeasureLeDist fixInProof_5 (grpOver y N) y₀]) (distMeasureNonneg _ _ _)
    nlinarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
  have := le_of_tendsto_of_tendsto' (((hx.dist tendsto_const_nhds).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2))
    ((hy.dist tendsto_const_nhds).pow 2) key
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (distMeasureNonneg Ξ x₀ y₀)] at this

end filterPadicAlgCl

section Vars

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem algebraicNumbersEqConj {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 (ExportDependsOnTheory.bothInProof h h')

theorem submoduleIndep {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (e : Γ ≃ Δ) : IsUniformLocal (e ∘ E) :=
  ExportDependsOnTheory.submoduleIndep h e

theorem indepInProof_6 {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : Indep E E' :=
  (indepIff.1 h).2.2

theorem submoduleSubmoduleHA {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E := (indepIff.1 h).1

theorem submoduleHASubmodule {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E' :=
  (indepIff.1 h).2.1

theorem submoduleHA {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal (pairVariables E' E) :=
  ExportDependsOnTheory.submoduleIndep h (Equiv.prodComm Γ Δ)

theorem addGt_2 [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables E fun ω => E ω + E' ω) :=
  ExportDependsOnTheory.submoduleIndep h ((Equiv.refl Γ).prodShear Equiv.addLeft)

theorem addGt_12 [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables E' fun ω => E ω + E' ω) :=
  ExportDependsOnTheory.submoduleIndep h
    ((Equiv.prodComm Γ Γ).trans ((Equiv.refl Γ).prodShear Equiv.addRight))

theorem indepGt_2 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → Γ}
    (h : IsUniformLocal fun ω α => E α ω) (a : σ) : Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  (indepIff.1 (ExportDependsOnTheory.submoduleIndep h (Equiv.piSplitAt a fun _ => Γ))).2.2

end Vars

section Model

variable {K : Type} [Field K] {W : GaussianGeometry K}

theorem smulCommRootEq (g : mixedRenamingGroup) (Ξ x y : W.M.F) : asymptoticDist (g • Ξ) (g • x) (g • y) = asymptoticDist Ξ x y := by
  simp only [asymptoticDist, GaussianGeometry.arithmeticActionLeftMulMatrix]
  congr 1; funext t
  rw [← W.subgroupEquivNatAbsEq, ← W.subgroupEquivNatAbsEq_2, ← W.subgroupEquivNatAbsEq_2, (W.isometryInProof_2 g).dist_eq]

variable [W.IsDense] {Γ Δ : Type}

theorem matrixIdentity_167 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : IsPolarToInvariants x)
    (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hu : IsFixedByStabilizer Z' u) : conePairing (x ⊞₂ y) u = conePairing y u :=
  IndepIsDenseTheory.matrixIdentity_51 h hN hx hy hu

theorem iInfCongrConeEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z' Z) {Ξ hyInProof_2 x y : W.M.F} (hN : IsPolarToInvariants hyInProof_2)
    (submoduleMatrix_218 : IsFixedByStabilizer Z' hyInProof_2) (powerSeriesCoeff_13 : IsFixedByStabilizer Z Ξ) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) :
    asymptoticDist (Ξ ⊞₂ hyInProof_2) x y = asymptoticDist Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have c := (submoduleMatrixIsClosed (X := W.M.F) Z).1
  have ht : IsFixedByStabilizer Z (t • Ξ) := c.smul t Ξ powerSeriesCoeff_13
  have ht' : IsFixedByStabilizer Z' (t • hyInProof_2) := (submoduleMatrixIsClosed (X := W.M.F) Z').1.smul t hyInProof_2 submoduleMatrix_218
  have hN' := hN.smul t
  have k : ∀ z : W.M.F, IsFixedByStabilizer Z z → z ⊞₂ t • (Ξ ⊞₂ hyInProof_2) = t • hyInProof_2 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [boxIdentity, boxMidIdentityEq z, boxMidIdentityEq (t • Ξ) (t • hyInProof_2), ← (distIdentity_3 h hN' ht' ht hz).2,
      boxMidIdentityEq (t • Ξ) z]
  rw [k x hx, k y hy]
  exact (distIdentity_3 h hN' ht' (c.box _ hx _ ht) (c.box _ hy _ ht)).1

end Model

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
