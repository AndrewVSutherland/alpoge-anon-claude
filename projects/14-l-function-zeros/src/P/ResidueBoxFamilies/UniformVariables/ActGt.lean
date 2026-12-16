module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.ActFix
public import P.ResidueBoxFamilies.FamilyOperations.ActAevalIff
public import P.ResidueBoxFamilies.FamilyOperations.ActUnivCard
public import P.ResidueBoxFamilies.FamilyOperations.ActHU
public import P.ResidueBoxFamilies.FamilyOperations.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

section Basic

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem submoduleInProof_705.submoduleSubmoduleHA {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal A :=
  IsUniformLocal.comp h (toFunInvFunMap_2 (Γ := Γ) (Φ := Δ))

theorem submoduleInProof_705.submoduleHASubmodule {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal X :=
  IsUniformLocal.comp h (toFunInvFunMap (Φ := Γ) (Γ := Δ))

theorem submoduleInProof_705.actGt_6 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : MixedSampleSpace → Γ}
    {X : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact IsUniformLocal.comp h (uniqueApplySymmApply (Equiv.ofBijective _ hg))


theorem actInProof {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') :
    Le act ξ y δ' := by
  exact ⟨h.1, fun A X modInProof => (h.2 A X modInProof).trans hδ⟩

theorem actInProof_3 {act : Γ → Δ → Γ} {ξ finiteIndexInProof : FamImpl w Γ} {y : FamImpl w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : CondSuccCondition ξ finiteIndexInProof e) : Le act finiteIndexInProof y (δ + 2 * e) := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hA := submoduleInProof_705.submoduleSubmoduleHA modInProof
  have hA' := submoduleInProof_705.submoduleSubmoduleHA (submoduleInProof_705.actGt_6 h.1 modInProof)
  have h1 := distBound (finiteIndexInProof.Y A) (y.Y X) (ξ.Y A) (y.Y X)
  have h2 := distBound (ξ.Y fun o => act (A o) (X o)) (y.Y X) (finiteIndexInProof.Y fun o => act (A o) (X o)) (y.Y X)
  have e1 := hn A hA
  have e2 := hn _ hA'
  rw [dist_self, add_zero] at h1 h2
  rw [dist_comm] at e1
  have h3 := h.2 A X modInProof
  calc _ ≤ dist (finiteIndexInProof.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (finiteIndexInProof.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ dist (finiteIndexInProof.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (finiteIndexInProof.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem actInProof_2 {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y y' : FamImpl w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : CondSuccCondition y y' e) : Le act ξ y' (δ + 2 * e) := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hX := submoduleInProof_705.submoduleHASubmodule modInProof
  have e1 := hn X hX
  have h1 := distBound (ξ.Y A) (y'.Y X) (ξ.Y A) (y.Y X)
  have h2 := distBound (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act (A o) (X o)) (y'.Y X)
  rw [dist_self, zero_add] at h1 h2
  have h3 := h.2 A X modInProof
  rw [dist_comm (y'.Y X)] at h1
  calc _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X) := dist_triangle _ _ _
    _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem actGt {Δ' : Type} [Fintype Δ'] {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Δ' → Δ} (hf : SubmoduleCondition_3 f) : Le (fun a d => act a (f d)) ξ (comapSubmodule f hf y) δ := by
  refine ⟨fun d => h.1 (f d), fun A X modInProof => ?_⟩
  obtain ⟨hA, hX, hi⟩ := indepIff.1 modInProof
  have hX' : IsUniformLocal fun o => f (X o) := IsUniformLocal.comp hX hf
  have hi' : Indep A fun o => f (X o) := hi.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
  have hU : IsUniformLocal fun o => (A o, f (X o)) := indepIff.2 ⟨hA, hX', hi'⟩
  exact h.2 A (fun o => f (X o)) hU

theorem actGt_3 {Γ' : Type} [Fintype Γ'] {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ}
    (h : Le act ξ y δ) (e : Γ' ≃ Γ) :
    Le (fun a d => e.symm (act (e a) d)) (comapSubmodule e (uniqueApplySymmApply e) ξ) y δ := by
  refine ⟨fun d => (e.symm.bijective.comp (h.1 d)).comp e.bijective, fun A X modInProof => ?_⟩
  have hU : IsUniformLocal fun o => (e (A o), X o) := by
    have hg : Function.Bijective fun p : Γ' × Δ => (e p.1, p.2) :=
      (Equiv.prodCongr e (Equiv.refl Δ)).bijective
    exact IsUniformLocal.comp modInProof (uniqueApplySymmApply (Equiv.ofBijective _ hg))
  have h3 := h.2 (fun o => e (A o)) X hU
  show dist (ξ.Y (fun o => e (A o)) ⊞₂ y.Y X)
    (ξ.Y (fun o => e (e.symm (act (e (A o)) (X o)))) ⊞₂ y.Y X) ≤ δ
  simp only [Equiv.apply_symm_apply]
  exact h3

theorem eNNRealBound {act : Γ → Δ → Γ} {ξ finiteIndexInProof : FamImpl w Γ} {y y' : FamImpl w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act finiteIndexInProof y' δ') : Le act (add ξ finiteIndexInProof) (add y y') (δ + δ') := by
  exact AndTrueBijectiveTheory.eNNRealBound h h'

theorem actInProof_6 {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : FamImpl w Δ) : Le act ξ (add y p) δ := by
  exact AndTrueBijectiveTheory.actInProof_6 h p

theorem actSmul {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (c : ℝ≥0) :
    Le act (ξ.smul c) (y.smul c) (c * δ) := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  show dist (c • ξ.Y A ⊞₂ c • y.Y X) (c • ξ.Y (fun o => act (A o) (X o)) ⊞₂ c • y.Y X) ≤ c * δ
  rw [← boxIdentity, ← boxIdentity, RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left (h.2 A X modInProof) c.2

theorem actAevalIff {Θ carrierInProof : Type} [Fintype Θ] [Fintype carrierInProof] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → carrierInProof)
    (b : carrierInProof → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (distDistBound ρ φ (aevalIff : FamImpl w Γ)) (distDistBound ρ ψ (aevalIff : FamImpl w Δ)) 0 := by
  exact AndTrueHITheory.actAevalIff hact ρ φ ψ b hb hφ

theorem actGt_4 {act act' : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act' ξ y δ') : Le (fun a d => act' (act a d) d) ξ y (δ + δ') := by
  refine ⟨fun d => ((h'.1 d).comp (h.1 d)), fun A X modInProof => ?_⟩
  have h1 := h.2 A X modInProof
  have h2 := h'.2 (fun o => act (A o) (X o)) X (submoduleInProof_705.actGt_6 h.1 modInProof)
  exact (dist_triangle _ _ _).trans (by linarith)

theorem actInProof_13 {act act' : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (h₁ : ∀ a d, act' (act a d) d = a) (h₂ : ∀ a d, act (act' a d) d = a) : Le act' ξ y δ := by
  have hb' : ∀ d, Function.Bijective fun a => act' a d := fun d =>
    ⟨fun a b hab => by
      have := congrArg (fun x => act x d) hab
      simpa only [h₂] using this,
     fun a => ⟨act a d, h₁ a d⟩⟩
  refine ⟨hb', fun A X modInProof => ?_⟩
  have h3 := h.2 (fun o => act' (A o) (X o)) X (submoduleInProof_705.actGt_6 hb' modInProof)
  have e : (fun o => act (act' (A o) (X o)) (X o)) = A := funext fun o => h₂ (A o) (X o)
  rw [e, dist_comm] at h3
  exact h3

theorem actUnivCard {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (univCard θ ξ) (univCard θ y) δ := by
  exact BijectiveIffInjectiveAndCardTheory.actUnivCard h θ

theorem pushInProof {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {hMap_290 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => hMap_290 a d) (hfst : ∀ p d, (act p d).1 = hMap_290 p.1 d)
    {ξ : FamImpl w (Γ × Φ)} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le hMap_290 (push ξ) y δ := by
  exact BijectiveIffHasInverseDistLeMulTheory.pushInProof h₀ hfst h

theorem pushInProof_2 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {hMap_290 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = hMap_290 a p.1) {ξ : FamImpl w Γ} {y : FamImpl w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le hMap_290 ξ (push y) δ := by
  exact BijectiveIffHasInverseDistLeMulTheory.pushInProof_2 hsnd h

theorem pushInProof_4 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {hMap_290 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => hMap_290 a d)
    (hfst : ∀ p r, (act p r).1 = hMap_290 p.1 r.1) {ξ : FamImpl w (Γ × Φ)} {y : FamImpl w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le hMap_290 (push ξ) (push y) δ := by
  exact BijectiveIffHasInverseDistLeMulTheory.pushInProof_4 h₀ hfst h

end Basic

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem actGt_2 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, FamImpl w (Γ α)} {G : ∀ α, FamImpl w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (FamImpl.productSubmodules F) (FamImpl.productSubmodules G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  exact OfNatNeZeroOfNatTheory.actGt_2 h

end Pi

end FamilyOperations

end ArtinLSeries
