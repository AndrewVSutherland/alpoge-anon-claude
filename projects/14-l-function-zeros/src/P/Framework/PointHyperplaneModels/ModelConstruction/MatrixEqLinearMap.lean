module

public import P.Framework.PointHyperplaneModels.ModelConstruction.SupportLeUniv
public import P.Framework.PointHyperplaneModels.ModelConstruction.Approx

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
open RadialMetricAction
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} {c : FiniteMassSubmoduleSystem.LaxHom M N} {V' : N.F}

section Shift
variable {V : M.F} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c V V')
include h
theorem matrixIdentity_731 (x : M.F) : conePairing (c.mapFiltration x) V' = -conePairing x V := by
  linarith [(h.topInProof.sEqStep _).1 (h.comapBound x), h.lowIdentity x]
theorem matrixEqMin_2 (x y : M.F) : conePairing (c.mapFiltration x) (c.mapFiltration y ⊞₂ V') = conePairing (c.mapFiltration x) (c.mapFiltration y) - conePairing x V := by
  rw [h.topInProof.symm.matrixBound (h.comapBound y).symm (h.comapBound x).symm, matrixIdentity_731 h x]; ring
theorem matrixIdentityTopEq : radius V' = radius V := by
  rw [(matrixIdentity_21 h.topInProof).1, matrixIdentityLipschitzWithEq]
theorem matrixEqMin_3 (x y : M.F) : conePairing (c.mapFiltration x ⊞₂ V') (c.mapFiltration y ⊞₂ V') =
    conePairing (c.mapFiltration x) (c.mapFiltration y) - conePairing x V - conePairing y V + radius V ^ 2 := by
  have o := h.topInProof.symm
  have cardBound_4 := (h.comapBound x).symm
  have grpOverEqSpan := (h.comapBound y).symm
  rw [o.matrixBound grpOverEqSpan (o.stepInProof cardBound_4 o.constSmul), matrixIdentity _ (c.mapFiltration y), o.matrixBound cardBound_4 grpOverEqSpan,
    matrixIdentity (c.mapFiltration x ⊞₂ V') V', o.matrixBound cardBound_4 o.constSmul, matrixEqPow, matrixIdentityTopEq h,
    matrixIdentity V' (c.mapFiltration x), matrixIdentity_731 h, matrixIdentity_731 h, matrixIdentity (c.mapFiltration y)]; ring
theorem topStep_2 {n n' x : M.F} (ho : L2Filtration.IsOpposite n n') (hV : L2Filtration.PairingsCancelOnSteps n n' V)
    (hx : L2Filtration.PairingsCancelOnSteps n n' x) :
    L2Filtration.IsOpposite (c.mapFiltration n) (c.mapFiltration n') ∧ L2Filtration.PairingsCancelOnSteps (c.mapFiltration n) (c.mapFiltration n') (c.mapFiltration x ⊞₂ V') := by
  obtain ⟨o, -, kV⟩ := topDistIdentity h ho hV
  exact ⟨o, o.stepInProof (matrixIdentity_36 c o hx).1 kV⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : Action (eventuallyFixingGL p) M} {Q : SubDegLowFlagData a} (hQ : Q.AtTopHQCondition) {E B B' C : submoduleAddSubmonoid p}
  [FiniteDimensional (ZMod p) E] (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c (supportLeUniv Q E) V') {u v : FpSpace p} {φ ψ : FpDual p}
include hQ h
theorem powEqFinrank_2 (le : B ≤ E) :
    radius (c.mapFiltration (supportLeUniv Q B) ⊞₂ V') ^ 2 = sNeMass Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  rw [powEqMatrix, matrixIdentityLipschitzWithEq, matrixIdentityTopEq h, powEqFinrank_3 hQ, powEqFinrank_3 hQ, matrixIdentity_731 h, matrixEqFinrank_2 hQ le]
  ring
theorem finrankLeMatrix_2 (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    sNeMass Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      conePairing (c.mapFiltration (supportLeUniv Q B) ⊞₂ V') (c.mapFiltration (supportLeUniv Q B') ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have : FiniteDimensional (ZMod p) B' := finiteDimensional_of_le le'
  rw [matrixEqMin_3 h, powEqFinrank_3 hQ, matrixEqFinrank_2 hQ le, matrixEqFinrank_2 hQ le']
  linarith [(finrankLeMatrix hQ hC hC').trans (matrixBound_10 c (supportLeUniv Q B) (supportLeUniv Q B'))]
theorem matrixNonneg_41 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ conePairing (c.mapFiltration (Q.F u)) (c.mapFiltration (supportLeUniv Q B) ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have hl : aevalNeIdeal u ≤ B := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := matrixEqFinrank_2 hQ hl
  have h2 := matrixEqFinrank_2 hQ (hl.trans le)
  rw [finiteDimensionalZModEq_2 hQ u0] at h1 h2; rw [matrixEqMin_2 h]
  linarith [matrixBound_10 c (Q.F u) (supportLeUniv Q B)]
theorem atTopLow_2 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    L2Filtration.IsOpposite (c.mapFiltration (Q.F u)) (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ LinearMap.ker φ := fun m => hφ m.2
  have u0 : u ≠ 0 := fun e => hφ (e ▸ map_zero φ)
  have hsum := epsilonSpecIsomorphicEq hQ hd
  rw [linearMapEqB hu hφ] at hsum
  have hdim := finrankIdentity_14 (B := E) hu hφ
  have h0 := (epsilonSpec Q _).supportIdentity hQ hd
  have hu1 := matrixEqFinrank_2 hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [finiteDimensionalZModEq_2 hQ u0, finrank_span_singleton u0] at hu1
  have dualNumber_35 : conePairing (supportLeUniv Q E) (Q.F u ⊞₂ supportLeUniv Q (E ⊓ LinearMap.ker φ)) =
      conePairing (supportLeUniv Q E) (Q.F u) + conePairing (supportLeUniv Q E) (supportLeUniv Q (E ⊓ LinearMap.ker φ)) := by
    rw [← hsum, matrixEqPow, powEqFinrank_3 hQ, matrixIdentity _ (Q.F u), hu1, matrixIdentity (supportLeUniv Q E),
      matrixEqFinrank_2 hQ inf_le_left, hdim]; ring
  have hip : conePairing (c.mapFiltration (Q.F u)) (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ))) = 0 := by
    simp only [RadialMetricAction.conePairing, matrixIdentityLipschitzWithEq, h.distIdentity_6 dualNumber_35]
    simpa [RadialMetricAction.conePairing] using h0
  refine valueEqZero_68 ?_ ?_
  · rw [← pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero, powEqFinrank_2 hQ h inf_le_left,
      matrixIdentityLipschitzWithEq, powIdentity_12 Q u0, hdim]; ring
  · rw [matrixEqMin_2 h, hip, matrixIdentityLipschitzWithEq, powIdentity_12 Q u0, hu1]; simp
theorem matrixIdentity_283 (hu : u ∈ E) (hvImpl : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.mapFiltration (Q.F u)) (c.mapFiltration (Q.F v)) = 0 ∧
      conePairing (c.mapFiltration (Q.F u)) (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (valueNonneg_95 Q u0 fun e : v = 0 => h₁ (e ▸ map_zero ψ)).trans
    (matrixBound_10 c (Q.F u) (Q.F v))
  have hb := matrixNonneg_41 hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (atTopLow_2 hQ h hvImpl h₁).matrixNonpos (c.mapFiltration (Q.F u))
  constructor <;> linarith
theorem matrixEqLinearMap_3 (hu : u ∈ E) (hvImpl : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    conePairing (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ)) ⊞₂ V')
             (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂
          (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ LinearMap.ker ψ := ⟨hu, h₀⟩
  have polynomialDerivative_8 := finrankIdentity_14 (B := E) hu hφ
  have subRightInProof := finrankIdentity_14 (B := E) hvImpl h₁
  have modularFormDiscriminant_2 := finrankIdentity_14 hu' hφ
  obtain ⟨valuesInProof_5, submoduleInProof_684⟩ : E ⊓ LinearMap.ker φ ≤ E ∧ E ⊓ LinearMap.ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have hLinearMapEqInfLeLeft : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := inf_le_left.trans submoduleInProof_684
  have hLeInfIdentity := le_inf hLinearMapEqInfLeLeft (inf_le_right : _ ≤ LinearMap.ker φ)
  have lo := finrankLeMatrix_2 hQ h valuesInProof_5 submoduleInProof_684 hLeInfIdentity inf_le_left
  have a1 := finrankLeMatrix_2 hQ h hLinearMapEqInfLeLeft valuesInProof_5 le_rfl hLeInfIdentity
  have a2 := finrankLeMatrix_2 hQ h hLinearMapEqInfLeLeft submoduleInProof_684 le_rfl inf_le_left
  have n1 := powEqFinrank_2 hQ h hLinearMapEqInfLeLeft
  have n2Impl := powEqFinrank_2 hQ h valuesInProof_5
  have toNNRealSubmodule := powEqFinrank_2 hQ h submoduleInProof_684
  have hs := (atTopLow_2 hQ h hu hφ).matrixNonpos (c.mapFiltration (supportLeUniv Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  have h0 := (matrixIdentity_283 hQ h hu hvImpl (fun e => hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq modularFormDiscriminant_2.symm, eq_sub_of_add_eq polynomialDerivative_8.symm,
    eq_sub_of_add_eq subRightInProof.symm] at lo a1 a2 n1 n2Impl toNNRealSubmodule
  rw [matrixIdentity] at h0; rw [h0, zero_add, matrixIdentity] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (wIdentity (le_of_pow_le_pow_left₀ two_ne_zero (valueNonneg _) ?_) ?_).symm⟩
  · rw [n1, powEqMatrix]; linarith
  · rw [powEqMatrix]; linarith

end ArithmeticProofFramework.ResidueGeometry.Top
