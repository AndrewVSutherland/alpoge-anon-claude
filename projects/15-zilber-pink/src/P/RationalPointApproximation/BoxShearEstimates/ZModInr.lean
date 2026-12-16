module

public import P.RationalPointApproximation.FamilyResidueBounds.FilterLab

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.Ultralimits
open ResidueGeometry

section IsUniformLocal
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem submoduleIndep {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (e : Γ ≃ Δ) : IsUniformLocal fun ω => e (E ω) :=
  ExportDependsOnTheory.submoduleIndep h e

theorem singleSumEqSingleGt {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : IsUniformLocal fun ω (_ : Unit) => E ω :=
  submoduleIndep h (Equiv.funUnique Unit Γ).symm

theorem coordGt_2 {E : Fin 2 → MixedSampleSpace → Γ} : (IsUniformLocal fun ω α => E α ω) ↔ IsUniformLocal (pairVariables (E 0) (E 1)) := by
  refine ⟨fun h => submoduleIndep h (piFinTwoEquiv fun _ => Γ), fun h => ?_⟩
  convert submoduleIndep h (piFinTwoEquiv fun _ => Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl

theorem addGt_2 [AddCommGroup Γ] {A B : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables A B)) :
    IsUniformLocal (pairVariables (fun ω => A ω + B ω) B) :=
  submoduleIndep h ((Equiv.prodComm _ _).trans
    ((Equiv.prodShear (Equiv.refl Γ) Equiv.addRight).trans (Equiv.prodComm _ _)))

theorem cardBound_28 {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (A : Finset Γ) :
    eventProbability (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  classical
  refine (ExportDependsOnTheory.filterIdentityUnivGt h fun x : Γ => x ∈ A).trans_le ?_
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  gcongr
  exact fun x hx => by simpa using hx

theorem logBound_28 [AddCommGroup Γ] {Z : MixedSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [ExportDependsOnTheory.sizeCarrierIdentity hI]
  exact ContinuousDifferentiableCondition.logBound_3 _

end IsUniformLocal

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := ExportDependsOnTheory.valueNonneg_6 A

theorem measureRealMonoSubmoduleLe {A A' : MixedSampleSpace → Prop} (h : ∀ ω, A ω → A' ω) : eventProbability A ≤ eventProbability A' :=
  measureReal_mono fun ω => h ω

theorem subLeLog_3 {S : MixedSampleSpace → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  let C : MixedSampleSpace → Fin 2 := fun ω => ⟨S ω / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω)⟩
  have hR : Loc fun ω => S ω % q := h.rootSharpMordellConjecture fun _ _ e => by simp only [e]
  have hC : Loc C := h.rootSharpMordellConjecture fun _ _ e => by simp only [C, e]
  have h₁ : H S ≤ H (pairVariables (fun ω => S ω % q) C) := logIdentityCardBoundLe (hR.evalEqZero hC) fun ω ω' e => by
    simp only [pairVariables, C, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod (S ω) q, e.1, e.2, Nat.div_add_mod]
  have h₂ := addBound_24 hR hC
  have h₃ : H C ≤ Real.log 2 := by simpa using logBound_28 hC
  linarith

theorem powLeBinEntropy {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b := by
  have hε0 : 0 ≤ ε := h0.trans h
  have hh := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hε0, by linarith⟩ h
  linarith [mul_le_mul h hab ha hε0]

theorem sigmaLtQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MixedSampleSpace) : sigmaInProof q l ω < q :=
  (ω (coordIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)

def zMod_115 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def wfDvdMonoidComap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MixedSampleSpace) : Fin q := ⟨sigmaInProof q l ω, sigmaLtQ hq l ω⟩
theorem neZeroInj {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : IsUniformLocal (pairVariables (wfDvdMonoidComap hq l₁) (wfDvdMonoidComap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have hc := coordGt_2.1 (coordGt hq ⟨![l₁, l₂], by simp [hl]⟩)
  convert submoduleIndep hc ((zMod_115 q).prodCongr (zMod_115 q)) using 1
  funext ω
  exact Prod.ext (Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l₁ ω)).symm)
    (Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l₂ ω)).symm)

def zModInr {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem pderivEqAeval {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : MixedSampleSpace → Γ}
    {X : MixedSampleSpace → Fin q} {Z : MixedSampleSpace → Δ} (hu : IsUniformLocal (pairVariables X Z)) (hi : Indep E (pairVariables X Z)) :
    ∃ Y : MixedSampleSpace → Fin M, IsUniformLocal (pairVariables Y Z) ∧ Indep E (pairVariables Y Z) ∧
      eventProbability (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have hX := ExportDependsOnTheory.submoduleSubmoduleHA hu
  have tail : eventProbability (fun ω => M ≤ (X ω : ℕ)) ≤ (q - M : ℕ) / q := by
    classical
    refine (cardBound_28 hX (Finset.univ.filter fun x : Fin q => M ≤ (x : ℕ))).trans_eq' (by simp)
      |>.trans ?_
    rw [Fintype.card_fin]
    gcongr
    refine (Finset.card_le_card_of_injOn Fin.val (fun x hx => ?_) Fin.val_injective.injOn).trans
      (Nat.card_Ico M q).le
    simp_all
  have off : ∀ Y : MixedSampleSpace → Fin M, (∀ ω, (X ω : ℕ) < M → (X ω : ℕ) = Y ω) →
      eventProbability (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := fun Y hY =>
    (measureRealMonoSubmoduleLe fun ω hNeInProof => not_lt.1 fun lt => hNeInProof (hY ω lt)).trans tail
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · refine ⟨fun _ => 0, submoduleIndep (ExportDependsOnTheory.submoduleHASubmodule hu) (Equiv.uniqueProd _ (Fin 1)).symm,
      hi.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule E) fun ω ω' e => ?_, off _ fun ω lt => by simp; omega⟩
    simp only [pairVariables, Prod.mk.injEq] at e
    simp [pairVariables, e.2]
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨I, hE, hXZ⟩ := ExportDependsOnTheory.existsDependsOn hi.1 hi.2.1
  let k := I.sup Prod.snd + 1
  let U : MixedSampleSpace → Fin M := fun ω => zMod_115 M (coordVar M k ω)
  have hU : IsUniformLocal U := submoduleIndep (submoduleIndep
    (coordGt hM2 ⟨fun _ : Fin 1 => k, fun _ _ _ => Subsingleton.elim _ _⟩)
    (Equiv.funUnique (Fin 1) (ZMod M))) (zMod_115 M)
  have logDetGt : DependsOn U ({coordIndex M k} : Finset MixedAlphabetIndex) := fun ω ω' e => by
    simp only [U, coordVar, e (coordIndex M k) (by simp)]
  have disjointSpan : Disjoint I {coordIndex M k} := Finset.disjoint_singleton_right.2 fun hn => by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Prod.snd) hn)
  let W := pairVariables (pairVariables X Z) U
  have hW : IsUniformLocal W := indepIff.2 ⟨hu, hU, indepInProof hXZ logDetGt disjointSpan⟩
  have hIndepGt_3 : Indep E W :=
    ((indepInProof logDetGt (ExportDependsOnTheory.dependsOnInProof_9 hE hXZ) disjointSpan.symm).elimInProof hi).2.mono
      (ExportDependsOnTheory.submoduleInjectiveSubmodule E) fun ω ω' e => by
        simp only [W, pairVariables, Prod.mk.injEq] at e ⊢
        tauto
  let K : (Fin q × Δ) × Fin M ≃ (Fin M × Δ) × Fin q :=
    { toFun := fun w => (((zModInr h (w.1.1, w.2)).1, w.1.2), (zModInr h (w.1.1, w.2)).2)
      invFun := fun w =>
        ((((zModInr h).symm (w.1.1, w.2)).1, w.1.2), ((zModInr h).symm (w.1.1, w.2)).2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  refine ⟨fun ω => (zModInr h (X ω, U ω)).1, ExportDependsOnTheory.submoduleSubmoduleHA (submoduleIndep hW K),
    hIndepGt_3.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule E) fun ω ω' e => ?_,
    off _ fun ω lt => by simp [zModInr, lt]⟩
  simp only [W, pairVariables, Prod.mk.injEq] at e
  simp only [pairVariables, e]

theorem flatLeCard {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q)
    {E : MixedSampleSpace → Γ} (hi : Indep E (pairVariables (sigmaInProof q l₁) (sigmaInProof q l₂))) :
    ∃ Y : MixedSampleSpace → ℕ, (∀ ω, Y ω < q) ∧ IsUniformLocal (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pairVariables (fun ω => Y ω / N) (sigmaInProof q l₂)) ∧
      Indep E (pairVariables Y (sigmaInProof q l₂)) ∧
      eventProbability (fun ω => sigmaInProof q l₁ ω ≠ Y ω) ≤ N / q := by
  have inlInr := NeZero.pos N
  have hM : 0 < q / N * N := Nat.mul_pos (Nat.div_pos hN inlInr) inlInr
  have hi' : Indep E (pairVariables (wfDvdMonoidComap hq l₁) (wfDvdMonoidComap hq l₂)) :=
    hi.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule E) fun ω ω' e => by
      simp_all [pairVariables, wfDvdMonoidComap, sigmaInProof]
  obtain ⟨Y, hu, hSubmoduleDistinct, hpr⟩ := pderivEqAeval hM (Nat.div_mul_le_self q N) (neZeroInj hq hl) hi'
  let F := fun ω => finProdFinEquiv.symm (Y ω)
  have hT : IsUniformLocal (pairVariables (fun ω => (F ω).2) (pairVariables (fun ω => (F ω).1) (wfDvdMonoidComap hq l₂))) :=
    submoduleIndep hu
      (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))
  obtain ⟨hm, -, hind⟩ := indepIff.1 hT
  have key : ∀ ω, ((Y ω : ℕ) : ZMod N) = (zMod_115 N).symm (F ω).2 := fun ω => by
    simp [zMod_115, F, finProdFinEquiv, ZMod.natCast_mod]
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), ?_, ?_, ?_, ?_⟩
  · simpa only [key] using submoduleIndep hm (zMod_115 N).symm
  · refine hind.mono (fun ω ω' e => by simp only [key, e]) fun ω ω' e => ?_
    simp_all [pairVariables, wfDvdMonoidComap, sigmaInProof, F, finProdFinEquiv, Fin.ext_iff]
  · refine hSubmoduleDistinct.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule E) fun ω ω' e => ?_
    simp_all [pairVariables, wfDvdMonoidComap, sigmaInProof]
  · refine hpr.trans ?_
    have h₁ := Nat.div_add_mod q N
    have h₂ := Nat.mod_lt q inlInr
    rw [mul_comm] at h₁
    gcongr
    omega

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory
