module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

namespace ActProdAssocTheory

theorem submoduleMatrix_155 {carrierInProof_14 hOneNeZero : Type} {Z : MixedSampleSpace → carrierInProof_14} {Z' : MixedSampleSpace → hOneNeZero}
    (h : ∀ ω ω', Z' ω = Z' ω' → Z ω = Z ω') {u : w.A.M.F} (hu : ResidueGeometry.IsFixedByStabilizer Z u) : ResidueGeometry.IsFixedByStabilizer Z' u := by
  intro g hg
  apply hu g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem actGt_6 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ}
    (h : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal fun o => (act (A o) (X o), X o) := by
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

theorem cardBound_36 {Θ : Type} [Fintype Θ] {T : MixedSampleSpace → Θ} (hT : IsUniformLocal T) (P : Θ → Prop)
    [DecidablePred P] {τ : ℝ} (isSymmInProof_32 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Θ) : eventProbability (fun o => P (T o)) ≤ τ := by
  classical
  rw [ExportDependsOnTheory.filterIdentityUnivGt hT P, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact isSymmInProof_32
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    convert h using 3
    ext x
    simp only [Finset.mem_filter]

theorem zMod_8 {carrierInProof_14 hOneNeZero : Type} {Z₁ : MixedSampleSpace → carrierInProof_14} {Z₂ : MixedSampleSpace → hOneNeZero} (hi : ResidueGeometry.Indep Z₁ Z₂) {a p v : w.A.M.F}
    (ha : ResidueGeometry.IsFixedByStabilizer Z₁ a) (hp : ResidueGeometry.IsFixedByStabilizer Z₁ p) (hvImpl : ResidueGeometry.IsFixedByStabilizer Z₂ v) (ha0 : a.firstMoment = 0) (hp0 : p.firstMoment = 0) :
    (a ⊞₂ v) ⊞₂ p = (a ⊞₂ p) ⊞₂ v := by
  have hap : (a ⊞₂ p).firstMoment = 0 := by rw [L2Filtration.addIdentity, ha0, hp0, add_zero]
  have h := (distIdentity_2 hi (matrixCondition_4 w.A.prod ha0) (matrixCondition_4 w.A.prod hp0)
    (matrixCondition_4 w.A.prod hap) ha hp hvImpl (fun g _ => valueEqZero_4 g)).2.2
  rwa [boxEqTop, boxEqTop] at h

end ActProdAssocTheory

variable {submoduleInProof_3 Γ Γ' Δ : Type} [Fintype submoduleInProof_3] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Nonempty submoduleInProof_3]

open Classical in
theorem actInProof_5 {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} (hBijectiveGtAct : ∀ d, Function.Bijective fun b => act' b d)
    {j : submoduleInProof_3 × Γ' → Γ} (hj : SubmoduleCondition_3 j) (ρ : ℝ≥0) {ξ : FamImpl w Γ} {finiteIndexInProof : FamImpl w Γ'} {y : FamImpl w Δ}
    {δ e e' S Λ τ : ℝ}
    (hn : CondSuccCondition (distDistBound ρ Prod.fst (comapSubmodule j hj ξ)) (distDistBound ρ Prod.fst (comapSubmodule Prod.snd toFunInvFunMap finiteIndexInProof)) e)
    (hM : distLeAdd ξ S Λ e') (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : submoduleInProof_3 × Γ' × Δ =>
        act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card submoduleInProof_3 * Fintype.card Γ' * Fintype.card Δ))
    (h : Le act ξ y δ) : Le act' finiteIndexInProof y (δ + 2 * e + e' + Λ * toFunToLex τ S) := by
  refine ⟨hBijectiveGtAct, fun B X hBX => ?_⟩
  obtain ⟨U, hT⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := submoduleInProof_3) (fun o => (B o, X o)) hBX
  have hT₂ : IsUniformLocal fun o => ((U o, B o), X o) := by
    let eq : (Γ' × Δ) × submoduleInProof_3 ≃ (submoduleInProof_3 × Γ') × Δ :=
      { toFun := fun p => ((p.2, p.1.1), p.1.2), invFun := fun q => ((q.1.2, q.2), q.1.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact IsUniformLocal.comp hT (uniqueApplySymmApply eq)
  have hT₃ : IsUniformLocal fun o => (U o, B o, X o) := IsUniformLocal.comp hT₂ (uniqueApplySymmApply (Equiv.prodAssoc _ _ _))
  have hT₄ : IsUniformLocal fun o => ((U o, act' (B o) (X o)), X o) := by
    have hg : Function.Bijective fun p : (submoduleInProof_3 × Γ') × Δ => ((p.1.1, act' p.1.2 p.2), p.2) := by
      constructor
      · rintro ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩ he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, h1⟩, rfl⟩ := he
        rw [(hBijectiveGtAct d).1 h1]
      · rintro ⟨⟨a, c⟩, d⟩
        obtain ⟨b, hb⟩ := (hBijectiveGtAct d).2 c
        exact ⟨((a, b), d), by simp only at hb ⊢; rw [hb]⟩
    exact IsUniformLocal.comp hT₂ (uniqueApplySymmApply (Equiv.ofBijective _ hg))
  obtain ⟨hPolynomialIdentity_2, hX, hIndepIff_56⟩ := indepIff.1 hT₂
  obtain ⟨hIndepIff_74, -, hIndepIff_54⟩ := indepIff.1 hT₄
  obtain ⟨-, hU, hiV⟩ := indepIff.1 hT
  obtain ⟨hB, -, -⟩ := indepIff.1 hBX
  obtain ⟨-, hB₂, -⟩ := indepIff.1 hIndepIff_74
  have hV₂ : IsUniformLocal fun o => (act' (B o) (X o), X o) := ActProdAssocTheory.actGt_6 hBijectiveGtAct hBX
  have hA : IsUniformLocal fun o => j (U o, B o) := IsUniformLocal.comp hPolynomialIdentity_2 hj
  have hA₂ : IsUniformLocal fun o => j (U o, act' (B o) (X o)) := IsUniformLocal.comp hIndepIff_74 hj
  have modInProof : IsUniformLocal fun o => (j (U o, B o), X o) :=
    indepIff.2 ⟨hA, hX, hIndepIff_56.mono (fun _ _ h => congrArg j h) (fun _ _ h => h)⟩
  have hA₁ : IsUniformLocal fun o => act (j (U o, B o)) (X o) := (indepIff.1 (ActProdAssocTheory.actGt_6 h.1 modInProof)).1
  have hδ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X)
      (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ≤ δ := h.2 _ X modInProof
  have hpr : eventProbability (fun o => act (j (U o, B o)) (X o) ≠ j (U o, act' (B o) (X o))) ≤ τ :=
    ActProdAssocTheory.cardBound_36 hT₃
      (fun p : submoduleInProof_3 × Γ' × Δ => act (j (p.1, p.2.1)) p.2.2 ≠ j (p.1, act' p.2.1 p.2.2)) isSymmInProof_32
      (by rw [Fintype.card_prod, Fintype.card_prod]; push_cast; convert hτ using 1; ring)
  have hmodImpl : dist (ξ.Y fun o => act (j (U o, B o)) (X o)) (ξ.Y fun o => j (U o, act' (B o) (X o))) ≤
      e' + Λ * toFunToLex τ S := hM _ _ hA₁ hA₂ τ isSymmInProof_32 hτ₁ hpr
  have hn₁ : dist (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U)
      (finiteIndexInProof.Y B ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) ≤ e := hn _ hPolynomialIdentity_2
  have hn₂ : dist (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U)
      (finiteIndexInProof.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) ≤ e := hn _ hIndepIff_74
  have hF₁ : ResidueGeometry.IsFixedByStabilizer (fun o => (U o, B o)) (ρ • entropyFiltration w.A.toGaussianGeometry U) ∧
      (ρ • entropyFiltration w.A.toGaussianGeometry U).firstMoment = 0 := by
    have hf := submoduleMatrixGt_6 ρ Prod.fst (aevalIff : FamImpl w (submoduleInProof_3 × Γ')) _ hPolynomialIdentity_2
    have hm := valueEqZero_289 ρ Prod.fst (aevalIff : FamImpl w (submoduleInProof_3 × Γ')) _ hPolynomialIdentity_2
    simp only [aevalIff, xIdentity] at hf hm
    exact ⟨hf, hm⟩
  have hF₂ : ResidueGeometry.IsFixedByStabilizer (fun o => (U o, act' (B o) (X o))) (ρ • entropyFiltration w.A.toGaussianGeometry U) := by
    have hf := submoduleMatrixGt_6 ρ Prod.fst (aevalIff : FamImpl w (submoduleInProof_3 × Γ')) _ hIndepIff_74
    simp only [aevalIff, xIdentity] at hf
    exact hf
  have hFUImpl : ResidueGeometry.IsFixedByStabilizer U (ρ • entropyFiltration w.A.toGaussianGeometry U) := fun g hg => by
    rw [smul_comm, submoduleMatrix_3 (W := w.A.toGaussianGeometry) (indepIff.1 hPolynomialIdentity_2).1.1 g hg]
  have hvImpl := y.fix X hX
  have r₀ := ActProdAssocTheory.zMod_8 hIndepIff_56 (ActProdAssocTheory.submoduleMatrix_155 (fun _ _ h => congrArg Prod.snd h) (finiteIndexInProof.fix B hB))
    hF₁.1 hvImpl (finiteIndexInProof.mean B hB) hF₁.2
  have r₁ := ActProdAssocTheory.zMod_8 hIndepIff_56 (ActProdAssocTheory.submoduleMatrix_155 (fun _ _ h => congrArg j h) (ξ.fix _ hA))
    hF₁.1 hvImpl (ξ.mean _ hA) hF₁.2
  have r₂ := ActProdAssocTheory.zMod_8 hIndepIff_54 (ActProdAssocTheory.submoduleMatrix_155 (fun _ _ h => congrArg j h) (ξ.fix _ hA₂))
    hF₂ hvImpl (ξ.mean _ hA₂) hF₁.2
  have r₃ := ActProdAssocTheory.zMod_8 hIndepIff_54
    (ActProdAssocTheory.submoduleMatrix_155 (fun _ _ h => congrArg Prod.snd h) (finiteIndexInProof.fix _ hB₂)) hF₂ hvImpl (finiteIndexInProof.mean _ hB₂) hF₁.2
  have hFamIdentity_8 := (FamImpl.box finiteIndexInProof y).fix _ hBX
  have hSubmoduleMatrixIdentity_13 := ActProdAssocTheory.submoduleMatrix_155 (Z := fun o => (act' (B o) (X o), X o)) (Z' := fun o => (B o, X o))
    (fun _ _ h => by simp only [Prod.mk.injEq] at h ⊢; rw [h.1, h.2]; exact ⟨rfl, rfl⟩) ((FamImpl.box finiteIndexInProof y).fix _ hV₂)
  have iso := distIdentity_93 hBX.1 hU.1 hiV hFamIdentity_8 hSubmoduleMatrixIdentity_13 hFUImpl ((FamImpl.box finiteIndexInProof y).mean _ hBX)
    ((FamImpl.box finiteIndexInProof y).mean _ hV₂) hF₁.2
  simp only [FamImpl.box, FamImpl.famInProof_24] at iso
  rw [← iso]
  have t₁ := distBound (finiteIndexInProof.Y B ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) (y.Y X)
    (ξ.Y (fun o => j (U o, B o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) (y.Y X)
  have t₂ := distBound (ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) (ρ • entropyFiltration w.A.toGaussianGeometry U)
    (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • entropyFiltration w.A.toGaussianGeometry U)
  have t₃ := distBound (ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) (ρ • entropyFiltration w.A.toGaussianGeometry U)
    (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) (ρ • entropyFiltration w.A.toGaussianGeometry U)
  have hDistBoundIdentity_2 := distBound (ξ.Y (fun o => act (j (U o, B o)) (X o))) (y.Y X)
    (ξ.Y (fun o => j (U o, act' (B o) (X o)))) (y.Y X)
  have t₄ := distBound (ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) (y.Y X)
    (finiteIndexInProof.Y (fun o => act' (B o) (X o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) (y.Y X)
  rw [dist_self, add_zero] at t₁ t₂ t₃ hDistBoundIdentity_2 t₄
  rw [dist_comm] at hn₁
  calc _ ≤ dist ((finiteIndexInProof.Y B ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U)
          ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) +
        dist ((ξ.Y (fun o => j (U o, B o)) ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U)
          ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) +
        dist ((ξ.Y (fun o => act (j (U o, B o)) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U)
          ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) +
        dist ((ξ.Y (fun o => j (U o, act' (B o) (X o))) ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U)
          ((finiteIndexInProof.Y (fun o => act' (B o) (X o)) ⊞₂ y.Y X) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry U) :=
        (dist_triangle _ _ _).trans (add_le_add (dist_triangle4 _ _ _ _) le_rfl)
    _ ≤ e + δ + (e' + Λ * toFunToLex τ S) + e := by
        rw [← r₀, ← r₁] at t₁
        rw [← r₂, ← r₃] at t₄
        linarith
    _ = δ + 2 * e + e' + Λ * toFunToLex τ S := by ring

end FamilyOperations

end ArtinLSeries
