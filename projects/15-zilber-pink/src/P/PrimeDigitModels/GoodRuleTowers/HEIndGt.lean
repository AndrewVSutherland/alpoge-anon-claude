module

public import P.PrimeDigitModels.GoodRuleTowers.GoodRuleTower

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (dependsOnGt submoduleInjectiveSubmodule)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
export _root_.ArithmeticProofFramework.ResidueGeometry.Indep (elimInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (projectionToBaseCongrMatrixEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem fEqCoeff (φ : Γ →+ Δ) (hφ : Function.Surjective φ) :
    ∃ (s : Δ → Γ) (ψ : Γ → φ.ker), (∀ x, s (φ x) + ψ x = x) ∧
      (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨t, hs⟩ := hφ.hasRightInverse
  refine ⟨t, fun x => ⟨x - t (φ x), by simp [hs _]⟩,
    fun x => add_sub_cancel _ _, fun x k => Subtype.ext ?_, fun x y h => ?_, fun ⟨k, d⟩ => ?_⟩
  · change x + (k : Γ) - _ = k + (x - _)
    rw [map_add, AddMonoidHom.mem_ker.1 k.2, add_zero]
    abel
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    rw [h.2] at h
    exact sub_left_injective h.1
  · have hd : φ (t d + k) = d := by
      rw [map_add, AddMonoidHom.mem_ker.1 k.2, hs, add_zero]
    exact ⟨_, Prod.ext (Subtype.ext (by simp only [hd]; abel)) hd⟩
variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : MixedSampleSpace → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem indepInProof_20 (hE : IsUniformLocal E) {ψ : Γ → Θ} {φ : Γ → Δ}
    (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : MixedSampleSpace → Λ} (h : Indep Z E) : IsUniformLocal (ψ ∘ E) ∧ Indep (ψ ∘ E) (pairVariables Z (φ ∘ E)) := by
  have u : IsUniformLocal (pairVariables (ψ ∘ E) (φ ∘ E)) := ExportDependsOnTheory.submoduleIndep hE (Equiv.ofBijective _ bij)
  obtain ⟨u, -, i⟩ := indepIff.1 u
  exact ⟨u, (Indep.elimInProof (h.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
    (ExportDependsOnTheory.dependsOnGt E fun x => (ψ x, φ x))) i).2⟩
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
theorem addIdentity_142 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ}
    (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (gEqInl : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y)
    (hE : IsUniformLocal (pairVariables E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : IsFixedByStabilizer (χ ∘ E') y) : projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      projFixedByStabilizer (φ ∘ E) (c • entropyFiltration W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  open ExportDependsOnTheory in
  classical
  obtain ⟨subInProof_14, eInProof, hBoundedDegreeIdentity_2⟩ := indepIff.1 hE
  set Z := fun ω => E ω + μ (E' ω)
  obtain ⟨-, ψ, -, hψ, hNormLeB⟩ := fEqCoeff φ hφ
  obtain ⟨s, ψ', hs, -, hMaps_3⟩ := fEqCoeff χ hχ
  obtain ⟨cardMatrix, iK⟩ := indepInProof_20 eInProof hMaps_3 hBoundedDegreeIdentity_2
  let μ' := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x =>
    AddMonoidHom.mem_ker.2 (maps x (AddMonoidHom.mem_ker.1 x.2))
  have hSurjectiveIdentity_2 : Function.Surjective μ' := fun k => by
    obtain ⟨x, hx, e⟩ := gEqInl k (AddMonoidHom.mem_ker.1 k.2)
    exact ⟨⟨x, AddMonoidHom.mem_ker.2 hx⟩, Subtype.ext e⟩
  have hIsIntegralEqSubtype : Indep (ψ ∘ Z) (pairVariables E (χ ∘ E')) := by
    convert (Indep.mvPolynomialDvdAeval (cardMatrix.comp (cardEqFintypeCardCardSubtype μ' hSurjectiveIdentity_2)) (iK.mono (dependsOnGt _ μ') (submoduleInjectiveSubmodule _))
      fun t => Equiv.addRight (ψ (t.1 + μ (s t.2)))).2 using 1
    funext ω
    show ψ (E ω + μ (E' ω)) = _
    simp only [Equiv.coe_addRight, ← hψ]
    conv_lhs => rw [← hs (E' ω)]
    rw [map_add, add_assoc]
    rfl
  have hMaps_2 : ∀ a b, χ a = χ b → φ (μ a) = φ (μ b) := fun a b h => by
    have := maps (a - b) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have hMaps : ∀ {Λ : Type} (f : Γ → Λ) (hf : ∀ a b, f a = f b → φ a = φ b),
      IsDeterminedBy (φ ∘ Z) (pairVariables (f ∘ E) (χ ∘ E')) := fun f hf ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    change φ (E ω + μ (E' ω)) = φ (E ω' + μ (E' ω'))
    rw [map_add, map_add, hf _ _ e₁, hMaps_2 _ _ e₂]
  have loc : Loc Z := hE.1.comp fun p => p.1 + μ p.2
  have fix : ∀ {Λ : Type} (f : Γ → Λ), IsFixedByStabilizer (f ∘ Z) (c • entropyFiltration W (f ∘ Z)) :=
    fun f => (submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 (loc.comp f))
  have n := (matrixCondition (W := W) (loc.comp ψ)).smul c
  have f₀ := hMaps id fun _ _ => congrArg φ
  have submoduleInProof_51 := (fix φ).mono f₀
  have hT := hy.mono (submoduleInjective_2 E (χ ∘ E'))
  rw [((leAntisymmSetoidBoundEq (dependsOnGt Z fun x => (ψ x, φ x)) fun _ _ e => hNormLeB.1 e).symm.trans
    (entropyFiltration_pair_and_orthogonal_of_indep (hIsIntegralEqSubtype.mono (submoduleInjectiveSubmodule _) f₀)).1), boxIdentity, ← (distIdentity_3 hIsIntegralEqSubtype n (fix ψ) submoduleInProof_51 hT).2,
    projectionToBaseCongrMatrixEq hIsIntegralEqSubtype (submoduleInjective _ _) n (fix ψ)
      ((submoduleMatrixIsClosed _).1.box _ submoduleInProof_51 _ hT)]
  have key := distBoundUIdentityEq (indepInProof_20 subInProof_14 hNormLeB (hBoundedDegreeIdentity_2.symm.mono (dependsOnGt _ χ) (submoduleInjectiveSubmodule E))).2
    (submoduleInjective_2 _ _) (fun q _ => (matrixEqZero_2 q).le)
    (submoduleMatrixIsClosed _).1.zero (((submoduleMatrixIsClosed _).1.box _ ((fix φ).mono (hMaps φ fun _ _ => id))
      _ (hy.mono (submoduleInjective_2 _ _))).mono (dependsOnGt _ Prod.swap))
  rw [xIdentity, xIdentity] at key
  rw [← projMonoEq (dependsOnGt E fun x => (ψ x, φ x)) fun _ _ e => hNormLeB.1 e]
  exact key
theorem hEIndGt {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (MixedSampleSpace → Δ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) (hE : IsUniformLocal E) : shiftProj W c (fun E => y (φ ∘ E)) E = shiftProj W c y (φ ∘ E) := by
  obtain ⟨E', u', i⟩ := isRatLeSqrt Γ hE.1
  have b := cardEqFintypeCardCardSubtype φ hφ
  have u := indepIff.2 ⟨hE, u', i.symm⟩
  have key := addIdentity_142 hφ hφ (μ := AddMonoidHom.id Γ) (fun _ h => h)
    (fun x hx => ⟨x, hx, rfl⟩) u c (hy.aevalEqU (u'.comp b))
  simp only [AddMonoidHom.id_apply, map_add] at key
  rw [addIdentity_17 (hy.comp b) c u, addIdentity_17 hy c (indepIff.2
    ⟨hE.comp b, u'.comp b, i.symm.mono (ExportDependsOnTheory.dependsOnGt _ _)
      (ExportDependsOnTheory.dependsOnGt _ _)⟩), boxMidIdentityEq _ (c • _), boxMidIdentityEq _ (c • _)]
  exact key
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
