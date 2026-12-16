module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

namespace NeCommActTheory

open Classical in
theorem cardDivZeroLe {Ω : Type} [Fintype Ω] {E : MixedSampleSpace → Ω} (hE : IsUniformLocal E) (P : Ω → Prop) {τ : ℝ} (isSymmInProof_32 : 0 ≤ τ)
    (h : ((Finset.univ.filter P).card : ℝ) ≤ τ * Fintype.card Ω) : eventProbability (fun o => P (E o)) ≤ τ := by
  classical
  rw [ExportDependsOnTheory.filterIdentityUnivGt hE P, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  by_cases hc : (Fintype.card Ω : ℝ) = 0
  · rw [hc, div_zero]
    exact isSymmInProof_32
  · rw [div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc))]
    convert h using 3

theorem addMonoidHomMkGt {Ω T : Type} [Fintype Ω] [Fintype T] {E : MixedSampleSpace → Ω} (hE : IsUniformLocal E) {f : Ω → T}
    (hf : Function.Bijective f) : IsUniformLocal fun o => f (E o) :=
  IsUniformLocal.comp hE (uniqueApplySymmApply (Equiv.ofBijective f hf))

theorem submoduleMatrixGt {Ω : Type} {Z : MixedSampleSpace → Ω} {x y : w.A.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) := by
  intro g hg
  rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

theorem elimShiftEq {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {Z : MixedSampleSpace → Ω} {Z' : MixedSampleSpace → Ω'} (hZZ : Indep Z Z') {x y y' : w.A.M.F}
    (hx0 : x.firstMoment = 0) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  have hN := matrixCondition_4 w.A.prod hx0
  have h0 : IsPolarToInvariants (0 : w.A.M.F) := matrixCondition_4 w.A.prod L2Filtration.valueEqZero_6
  have hN' : IsPolarToInvariants (x ⊞₂ 0) := by rw [boxEqTop]; exact hN
  have h := (distIdentity_2 hZZ hN h0 hN' hx (submoduleMatrix_41 Z) hy hy').2.2
  rw [xIdentity, boxEqTop] at h
  exact h.symm

theorem bijectiveInProof_30 {Ω T : Type} [Fintype Ω] [Fintype T] {f : Ω → T} (hf : Function.Injective f)
    (hc : Fintype.card Ω = Fintype.card T) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩

theorem submoduleSubmoduleHA {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ}
    (h : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal A :=
  (indepIff.1 h).1

theorem actGt_6 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ}
    (h : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal fun o => act (A o) (X o) := by
  have hu := addMonoidHomMkGt (f := fun p : Γ × Δ => (act p.1 p.2, p.2)) h (bijectiveInProof_30 (by
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩) rfl)
  exact submoduleSubmoduleHA hu

end NeCommActTheory

variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]

open Classical in
theorem actInProof_9 {act act' : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ S Λ e τ : ℝ} (h : Le act ξ y δ)
    (hBijectiveGtAct : ∀ d, Function.Bijective fun a => act' a d) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hM : distLeAdd ξ S Λ e) : Le act' ξ y (δ + e + Λ * toFunToLex τ S) := by
  refine ⟨hBijectiveGtAct, fun A X modInProof => ?_⟩
  have hU := NeCommActTheory.actGt_6 h.1 modInProof
  have hU' := NeCommActTheory.actGt_6 hBijectiveGtAct modInProof
  have hpr : eventProbability (fun o => act (A o) (X o) ≠ act' (A o) (X o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ) := by
      rw [Fintype.card_prod, Nat.cast_mul]
      exact hτ
    have hp : eventProbability (fun o => act' (A o) (X o) ≠ act (A o) (X o)) ≤ τ :=
      NeCommActTheory.cardDivZeroLe modInProof (fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2) isSymmInProof_32 (by convert hc)
    exact le_trans (le_of_eq (ExportDependsOnTheory.propextSubmoduleEq fun o => ne_comm)) hp
  have hm := hM _ _ hU hU' τ isSymmInProof_32 hτ₁ hpr
  have h1 := h.2 A X modInProof
  have h2 := distBound (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act' (A o) (X o)) (y.Y X)
  rw [dist_self, add_zero] at h2
  calc _ ≤ dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (ξ.Y (fun o => act' (A o) (X o)) ⊞₂ y.Y X) :=
        dist_triangle _ _ _
    _ ≤ δ + e + Λ * toFunToLex τ S := by linarith

open Classical in
theorem actMemRange [Nonempty Δ] {act : Γ → Δ → Γ} {boxInProof_11 : Δ → Θ → Δ} {hMap_295 : Γ → Θ → Γ} {ξ : FamImpl w Γ}
    {η : FamImpl w Δ} {y : FamImpl w Θ} {α β S Λ e τ : ℝ} (h₁ : Le act ξ η α) (h₂ : Le boxInProof_11 η y β)
    (hBijectiveGt : ∀ c, Function.Bijective fun a => hMap_295 a c) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (hMap_295 p.1 p.2.2) p.2.1 ≠ act p.1 (boxInProof_11 p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ * Fintype.card Θ))
    (hM : distLeAdd ξ S Λ e) : Le hMap_295 ξ y (2 * α + 2 * β + e + Λ * toFunToLex τ S) := by
  refine ⟨hBijectiveGt, fun A X modInProof => ?_⟩
  obtain ⟨D, hD, hDi⟩ := isRatLeSqrt Δ modInProof.1
  have hB0 : IsUniformLocal fun o => (D o, (A o, X o)) := indepIff.2 ⟨hD, modInProof, hDi⟩
  have hcard : Fintype.card (Δ × Γ × Θ) = Fintype.card (Γ × Δ × Θ) := by
    simp only [Fintype.card_prod]; ring
  have hcardImpl : Fintype.card (Δ × Γ × Θ) = Fintype.card ((Γ × Δ) × Θ) := by
    simp only [Fintype.card_prod]; ring
  have i₁ := fun d => (h₁.1 d).1
  have i₂ := fun c => (h₂.1 c).1
  have i₃ := fun c => (hBijectiveGt c).1
  have u₀ : IsUniformLocal fun o => (A o, (D o, X o)) :=
    NeCommActTheory.addMonoidHomMkGt (f := fun p : Δ × Γ × Θ => (p.2.1, (p.1, p.2.2))) hB0
      (NeCommActTheory.bijectiveInProof_30 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        exact ⟨hh.2.1, hh.1, hh.2.2⟩) hcard)
  have u₁ : IsUniformLocal fun o => ((A o, boxInProof_11 (D o) (X o)), X o) :=
    NeCommActTheory.addMonoidHomMkGt (f := fun p : Δ × Γ × Θ => ((p.2.1, boxInProof_11 p.1 p.2.2), p.2.2)) hB0
      (NeCommActTheory.bijectiveInProof_30 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨ha, hd⟩, hc⟩ := hh
        subst hc
        exact ⟨i₂ c hd, ha, rfl⟩) hcardImpl)
  have lamSubmodule : IsUniformLocal fun o => (act (A o) (boxInProof_11 (D o) (X o)), (boxInProof_11 (D o) (X o), X o)) :=
    NeCommActTheory.addMonoidHomMkGt (f := fun p : Δ × Γ × Θ => (act p.2.1 (boxInProof_11 p.1 p.2.2), (boxInProof_11 p.1 p.2.2, p.2.2))) hB0
      (NeCommActTheory.bijectiveInProof_30 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc
        rw [hd] at hb
        exact ⟨i₂ c hd, i₁ _ hb, rfl⟩) hcard)
  have u₃ : IsUniformLocal fun o => (act (hMap_295 (A o) (X o)) (D o), (D o, X o)) :=
    NeCommActTheory.addMonoidHomMkGt (f := fun p : Δ × Γ × Θ => (act (hMap_295 p.2.1 p.2.2) p.1, (p.1, p.2.2))) hB0
      (NeCommActTheory.bijectiveInProof_30 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c (i₁ d hb), rfl⟩) hcard)
  have u₄ : IsUniformLocal fun o => (hMap_295 (A o) (X o), (D o, X o)) :=
    NeCommActTheory.addMonoidHomMkGt (f := fun p : Δ × Γ × Θ => (hMap_295 p.2.1 p.2.2, (p.1, p.2.2))) hB0
      (NeCommActTheory.bijectiveInProof_30 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨hb, hd, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcard)
  have u₅ : IsUniformLocal fun o => ((hMap_295 (A o) (X o), D o), X o) :=
    NeCommActTheory.addMonoidHomMkGt (f := fun p : Δ × Γ × Θ => ((hMap_295 p.2.1 p.2.2, p.1), p.2.2)) hB0
      (NeCommActTheory.bijectiveInProof_30 (by
        rintro ⟨d, a, c⟩ ⟨d', a', c'⟩ hh
        simp only [Prod.mk.injEq] at hh ⊢
        obtain ⟨⟨hb, hd⟩, hc⟩ := hh
        subst hc hd
        exact ⟨rfl, i₃ c hb, rfl⟩) hcardImpl)
  obtain ⟨hA, hX, -⟩ := indepIff.1 modInProof
  obtain ⟨-, hDX, iA⟩ := indepIff.1 u₀
  have hMulIdentity_210 := (indepIff.1 u₁).1
  obtain ⟨hBuImpl, hAct, iMemRules⟩ := indepIff.1 lamSubmodule
  have hPowIdentity_202 := (indepIff.1 hAct).1
  obtain ⟨hCuImpl, -, iC⟩ := indepIff.1 u₃
  obtain ⟨hSumIdentity_5, -, hIndepIff_79⟩ := indepIff.1 u₄
  have hIndepIffIdentity_38 := (indepIff.1 u₅).1
  have specInProof := ξ.fix A hA
  have specInProof_3 := ξ.fix _ hBuImpl
  have subalgebraMatrixGt := ξ.fix _ hCuImpl
  have hFixIdentity_3 := ξ.fix _ hSumIdentity_5
  have hSubmoduleMatrixEqFix_14 : IsFixedByStabilizer (fun o => (D o, X o)) (η.Y D) := (η.fix D hD).mono fun ω ω' h => congrArg Prod.fst h
  have hSubmoduleMatrixEqFix_12 : IsFixedByStabilizer (fun o => (D o, X o)) (y.Y X) := (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have hSubmoduleMatrixIdentity_123 : IsFixedByStabilizer (fun o => (D o, X o)) (η.Y fun o => boxInProof_11 (D o) (X o)) :=
    (η.fix _ hPowIdentity_202).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hSubmoduleMatrixIdentity_62 : IsFixedByStabilizer (fun o => (boxInProof_11 (D o) (X o), X o)) (η.Y fun o => boxInProof_11 (D o) (X o)) :=
    (η.fix _ hPowIdentity_202).mono fun ω ω' h => congrArg Prod.fst h
  have hSubmoduleMatrixIdentity_84 : IsFixedByStabilizer (fun o => (boxInProof_11 (D o) (X o), X o)) (y.Y X) :=
    (y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h
  have e0 : (ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D = ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X) := by
    rw [← NeCommActTheory.elimShiftEq iA (ξ.mean A hA) specInProof hSubmoduleMatrixEqFix_12 hSubmoduleMatrixEqFix_14, boxMidIdentityEq (y.Y X)]
  have e1 : ξ.Y A ⊞₂ ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X :=
    NeCommActTheory.elimShiftEq iA (ξ.mean A hA) specInProof hSubmoduleMatrixIdentity_123 hSubmoduleMatrixEqFix_12
  have e2 := NeCommActTheory.elimShiftEq iMemRules (ξ.mean _ hBuImpl) specInProof_3 hSubmoduleMatrixIdentity_62 hSubmoduleMatrixIdentity_84
  have e4 := NeCommActTheory.elimShiftEq iC (ξ.mean _ hCuImpl) subalgebraMatrixGt hSubmoduleMatrixEqFix_14 hSubmoduleMatrixEqFix_12
  have e5 : (ξ.Y (fun o => hMap_295 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X =
      (ξ.Y (fun o => hMap_295 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D := by
    rw [← NeCommActTheory.elimShiftEq hIndepIff_79 (ξ.mean _ hSumIdentity_5) hFixIdentity_3 hSubmoduleMatrixEqFix_14 hSubmoduleMatrixEqFix_12, boxMidIdentityEq (η.Y D),
      NeCommActTheory.elimShiftEq hIndepIff_79 (ξ.mean _ hSumIdentity_5) hFixIdentity_3 hSubmoduleMatrixEqFix_12 hSubmoduleMatrixEqFix_14]
  have hSymplecticGroupIdentity := h₂.2 D X hDX
  have dα := h₁.2 A _ hMulIdentity_210
  have dα' := h₁.2 _ D hIndepIffIdentity_38
  have hpr : eventProbability (fun o => act (A o) (boxInProof_11 (D o) (X o)) ≠ act (hMap_295 (A o) (X o)) (D o)) ≤ τ := by
    have hc : ((Finset.univ.filter fun p : Γ × Δ × Θ =>
        act (hMap_295 p.1 p.2.2) p.2.1 ≠ act p.1 (boxInProof_11 p.2.1 p.2.2)).card : ℝ) ≤
        τ * Fintype.card (Γ × Δ × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
      exact hτ.trans_eq (by ring)
    have hp : eventProbability (fun o => act (hMap_295 (A o) (X o)) (D o) ≠ act (A o) (boxInProof_11 (D o) (X o))) ≤ τ :=
      NeCommActTheory.cardDivZeroLe u₀ (fun p : Γ × Δ × Θ => act (hMap_295 p.1 p.2.2) p.2.1 ≠ act p.1 (boxInProof_11 p.2.1 p.2.2))
        isSymmInProof_32 (by convert hc)
    exact le_trans (le_of_eq (ExportDependsOnTheory.propextSubmoduleEq fun o => ne_comm)) hp
  have matrixInProof_35 := hM _ _ hBuImpl hCuImpl τ isSymmInProof_32 hτ₁ hpr
  have m1 := distBound (ξ.Y A) (η.Y D ⊞₂ y.Y X) (ξ.Y A) ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X)
  have prodEqMul := distBound (ξ.Y A ⊞₂ η.Y fun o => boxInProof_11 (D o) (X o)) (y.Y X)
    (ξ.Y (fun o => act (A o) (boxInProof_11 (D o) (X o))) ⊞₂ η.Y fun o => boxInProof_11 (D o) (X o)) (y.Y X)
  have maxLeMaxRightMap := distBound (ξ.Y fun o => act (A o) (boxInProof_11 (D o) (X o))) ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (hMap_295 (A o) (X o)) (D o)) ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X)
  have modelInProof := distBound (ξ.Y fun o => act (hMap_295 (A o) (X o)) (D o)) ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X)
    (ξ.Y fun o => act (hMap_295 (A o) (X o)) (D o)) (η.Y D ⊞₂ y.Y X)
  have sizeInProof := distBound (ξ.Y (fun o => act (hMap_295 (A o) (X o)) (D o)) ⊞₂ η.Y D) (y.Y X)
    (ξ.Y (fun o => hMap_295 (A o) (X o)) ⊞₂ η.Y D) (y.Y X)
  rw [dist_self, zero_add] at m1 modelInProof
  rw [dist_self, add_zero] at prodEqMul maxLeMaxRightMap sizeInProof
  rw [dist_comm] at dα'
  have hDistEqBy_38 : dist ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X) (η.Y D ⊞₂ y.Y X) ≤ β := by
    rw [dist_comm]; exact hSymplecticGroupIdentity
  have hcan : dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => hMap_295 (A o) (X o)) ⊞₂ y.Y X) =
      dist ((ξ.Y A ⊞₂ y.Y X) ⊞₂ η.Y D) ((ξ.Y (fun o => hMap_295 (A o) (X o)) ⊞₂ y.Y X) ⊞₂ η.Y D) := by
    refine (distIdentity_93 modInProof.1 hD.1 hDi.symm ?_ ?_ (η.fix D hD) ?_ ?_ (η.mean D hD)).symm
    · exact NeCommActTheory.submoduleMatrixGt (specInProof.mono fun ω ω' h => congrArg Prod.fst h)
        ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
    · refine NeCommActTheory.submoduleMatrixGt (hFixIdentity_3.mono fun ω ω' h => ?_) ((y.fix X hX).mono fun ω ω' h => congrArg Prod.snd h)
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · rw [L2Filtration.addIdentity, ξ.mean A hA, y.mean X hX, add_zero]
    · rw [L2Filtration.addIdentity, ξ.mean _ hSumIdentity_5, y.mean X hX, add_zero]
  rw [hcan, e0, ← e5]
  calc _ ≤ dist (ξ.Y A ⊞₂ (η.Y D ⊞₂ y.Y X)) (ξ.Y A ⊞₂ ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X)) +
        dist (ξ.Y A ⊞₂ ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => hMap_295 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ β + (dist ((ξ.Y A ⊞₂ η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X)
          ((ξ.Y (fun o => act (A o) (boxInProof_11 (D o) (X o))) ⊞₂ η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X) +
        dist (ξ.Y (fun o => act (A o) (boxInProof_11 (D o) (X o))) ⊞₂ ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X))
          ((ξ.Y (fun o => hMap_295 (A o) (X o)) ⊞₂ η.Y D) ⊞₂ y.Y X)) := by
        refine add_le_add (by linarith) ?_
        rw [e1, ← e2]
        exact dist_triangle _ _ _
    _ ≤ β + (α + (e + Λ * toFunToLex τ S + (β + α))) := by
        refine add_le_add le_rfl (add_le_add (by linarith) ?_)
        refine (dist_triangle _
          (ξ.Y (fun o => act (hMap_295 (A o) (X o)) (D o)) ⊞₂ ((η.Y fun o => boxInProof_11 (D o) (X o)) ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        refine (dist_triangle _ (ξ.Y (fun o => act (hMap_295 (A o) (X o)) (D o)) ⊞₂ (η.Y D ⊞₂ y.Y X)) _).trans ?_
        refine add_le_add (by linarith) ?_
        rw [e4]
        linarith
    _ = 2 * α + 2 * β + e + Λ * toFunToLex τ S := by ring

end FamilyOperations

end ArtinLSeries
