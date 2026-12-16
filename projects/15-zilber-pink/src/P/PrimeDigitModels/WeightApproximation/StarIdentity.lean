module

public import P.PrimeDigitModels.StableGLModPrimePower.LabDist
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry DependsOnIndATheory
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def starIdentity (x : (MixedSampleSpace → Γ) → W.M.F) (y : (MixedSampleSpace → Δ) → W.M.F) (E : MixedSampleSpace → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem equivProdProdProdComm {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ}
    {A' : MixedSampleSpace → Γ'} {B' : MixedSampleSpace → Δ'} (h : IsUniformLocal (pairVariables (pairVariables A B) (pairVariables A' B'))) :
    IsUniformLocal (pairVariables (pairVariables A A') (pairVariables B B')) :=
  h.comp (uniqueApplySymmApply (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (MixedSampleSpace → Γ) → W.M.F} {y y' : (MixedSampleSpace → Δ) → W.M.F}
theorem eqvStarIdentity (hx : Eqv x) (hy : Eqv y) : Eqv (starIdentity x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := indepIff.1 hE
  rw [starIdentity, isometrySmulLipschitzWithEq, hx g _ a, hy g _ b]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem limBound {xs : ℕ → (MixedSampleSpace → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, IsUniformLocal E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := indepIff.1 hE
  have t := fun (D : MixedSampleSpace → Γ) (hD : IsUniformLocal D) =>
    (continuousGt.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem invSmulSmulSmul {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem xInProof {x'' : (MixedSampleSpace → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, IsUniformLocal E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (indepIff.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem compDefMapAddGt (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (uniqueApplySymmApply (e.toEquiv.prodCongr e.toEquiv)))

theorem compDefAddEquiv (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using compDefMapAddGt e.symm h

end Limits

variable [W.IsDense]
theorem topEqv (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} (u : IsUniformLocal (pairVariables A B)) :
    IsPolarToInvariants (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := indepIff.1 u
  (polynomialIffMatrixCondition i (hx.isCentered A a) (hx.eqv.aevalEqU a) (hy.eqv.aevalEqU b)).2 (hy.isCentered B b)

theorem starIdentity_8 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) : IsCenteredEquivariant (starIdentity x y) :=
  ⟨eqvStarIdentity hx.eqv hy.eqv, fun _ hE => topEqv hx hy hE⟩

theorem indTopEq (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : Eqv y') {A A' : MixedSampleSpace → Γ}
    {B B' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables (pairVariables A B) (pairVariables A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := indepIff.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (indepIff.1 u) (indepIff.1 u')
  exact (distIdentity_2 i (hx.isCentered A a) (hy.isCentered B b) (topEqv hx hy u)
    ((hx.eqv.aevalEqU a).mono (submoduleInjective _ _)) ((hy.eqv.aevalEqU b).mono (submoduleInjective_2 _ _))
    ((hx'.aevalEqU a').mono (submoduleInjective _ _)) ((hy'.aevalEqU b').mono (submoduleInjective_2 _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem starIdentity_6 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (starIdentity x y) (starIdentity x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := indepIff.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := indepIff.1 (equivProdProdProdComm hE)
  simp only [starIdentity, Prod.fst_add, Prod.snd_add]
  rw [indTopEq hx hy hx' hy' (indepIff.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    indTopEq hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem crossFixEq (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : IsCenteredEquivariant y') {A A' : MixedSampleSpace → Γ}
    {B B' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables (pairVariables A B) (pairVariables A' B'))) :
    projFixedByStabilizer (pairVariables A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := indepIff.1 (equivProdProdProdComm h)
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (indepIff.1 u) (indepIff.1 u')
  have specInProof := (submoduleMatrixIsClosed (pairVariables A A')).1.box _
    ((hx.eqv.aevalEqU a).mono (submoduleInjective _ _)) _ ((hx'.aevalEqU a').mono (submoduleInjective_2 _ _))
  have specInProof_3 := (submoduleMatrixIsClosed (pairVariables B B')).1.box _
    ((hy.eqv.aevalEqU b).mono (submoduleInjective _ _)) _ ((hy'.eqv.aevalEqU b').mono (submoduleInjective_2 _ _))
  rw [indTopEq hx hy hx' hy'.eqv h, boxMidIdentityEq, projectionToBaseCongrMatrixEq i.symm (fun _ _ e => e)
    (topEqv hy hy' u') specInProof_3 specInProof, projFixedByStabilizer]
  exact IsCompleteCAT0.projEqX ((submoduleMatrixIsClosed _).1.projIdentitySmul (submoduleMatrixIsClosed _).2) specInProof

omit [Fintype Γ] [W.IsDense] in
theorem addIdentity_128 (A A' : MixedSampleSpace → Γ) (u : W.M.F) :
    projFixedByStabilizer (pairVariables (fun ω => A ω + A' ω) A') u = projFixedByStabilizer (pairVariables A A') u :=
  projMonoEq (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem indAllInProof (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hx' : Eqv x') (hy' : IsCenteredEquivariant y')
    (h : Le (starIdentity x y) (starIdentity x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := isRatLeSqrt (Δ × Δ) hA.1
  have u : IsUniformLocal (pairVariables (pairVariables A fun ω => (F ω).1) (pairVariables A' fun ω => (F ω).2)) :=
    equivProdProdProdComm (indepIff.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := indepIff.1 u
  have s := shift v j fun c => c
  have e := congrArg (projFixedByStabilizer (pairVariables (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [starIdentity, Prod.fst_add, Prod.snd_add] at e
  rwa [crossFixEq hx hy hx' hy' (indepIff.2 ⟨s.1, w, s.2⟩), addIdentity_128,
    crossFixEq hx hy hx' hy' u] at e

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
