module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {Γ Δ Θ : Type}

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg
theorem measureRealMonoSubmoduleLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := measureReal_mono h
theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B :=
  congrArg eventProbability (funext fun ω => propext (h ω))
theorem valueEqZero_28 {A : MixedSampleSpace → Prop} (h : ∀ ω, ¬A ω) : eventProbability A = 0 := by simp [eventProbability, h]
theorem addBound_5 {A B C : MixedSampleSpace → Prop} {b c : ℝ} (hb : eventProbability B ≤ b) (hc : eventProbability C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : eventProbability A ≤ b + c :=
  calc eventProbability A ≤ eventProbability fun ω => B ω ∨ C ω :=
        measureRealMonoSubmoduleLe fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ eventProbability B + eventProbability C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem addBound_10 {B C : MixedSampleSpace → Prop} {b c : ℝ} (hb : eventProbability B ≤ b) (hc : eventProbability C ≤ c) :
    eventProbability (fun ω => B ω ∨ C ω) ≤ b + c :=
  addBound_5 hb hc fun _ hB hC h => h.elim hB hC
theorem neCommGt (Z Z' : MixedSampleSpace → Γ) : eventProbability (fun ω => Z ω ≠ Z' ω) = eventProbability fun ω => Z' ω ≠ Z ω :=
  propextSubmoduleEq fun _ => ne_comm

macro "traceDivisibilityY" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [pairVariables, mvPolynomialPolynomial_2, lieLeNorm, submoduleInProof_2, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem submoduleInjectiveSubmodule (Z : MixedSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ e => e
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem zInProof_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Z'' : MixedSampleSpace → Θ} (h : IsDeterminedBy Z Z')
    (h' : IsDeterminedBy Z' Z'') : IsDeterminedBy Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem zInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Z'' : MixedSampleSpace → Θ} (h : IsDeterminedBy Z Z'')
    (h' : IsDeterminedBy Z' Z'') : IsDeterminedBy (pairVariables Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem detLogLeToSubring [Nonempty Γ] {f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem zModValInjective {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) : IsDeterminedBy X (lieLeNorm X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem indepInProof_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z) :
    Indep Y Z' := h.mono hY (submoduleInjectiveSubmodule Z')
theorem indepInProof_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z') :
    Indep Z Y := (indepInProof_3 h.symm hY).symm
theorem indepInProof_12 {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} (h : Indep Z₁ (pairVariables Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (pairVariables Z₁ Z₂) := (h.elimInProof h').1.symm
theorem finTwoArrowEquivLinearIndependent [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal E) (h' : IsUniformLocal E')
    (hi : Indep E E') : IsUniformLocal (pairVariables E E') := indepIff.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E)
    (h : Indep E Z) (hf : IsDeterminedBy f Z) :
    IsUniformLocal (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := detLogLeToSubring hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.mvPolynomialDvdAeval hE fun z => Equiv.addRight (κ z)
theorem indepGt_6 [Fintype Γ] [AddCommGroup Γ] {E f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E)
    (h : Indep E Z) (hf : IsDeterminedBy f Z) :
    IsUniformLocal (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem indepInProof_7 {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X)
    (h : Indep X Z) (hV : IsDeterminedBy V Z) : IsUniformLocal (mvPolynomialPolynomial_2 X V) ∧ Indep (mvPolynomialPolynomial_2 X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem bothInProof [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') :
    SameLaw E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem eqOrNeIndep {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : Indep B A)
    (hE : IsDeterminedBy E A) : ConditionallyIndependent A (pairVariables B E) E := by
  have hNormLeMul : Loc E := h.2.1.rootSharpMordellConjecture hE
  refine ⟨h.2.1, h.1.evalEqZero hNormLeMul, hNormLeMul, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : eventProbability (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        eventProbability (fun ω => B ω = b) * eventProbability fun ω => A ω = c ∧ E ω = e :=
      ExportDependsOnTheory.mulIdentity_56 (h.mono (submoduleInjectiveSubmodule B) (zInProof (submoduleInjectiveSubmodule A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (submoduleInjectiveSubmodule B) hE).2.2 b e
    have l : eventProbability (fun ω => A ω = c ∧ pairVariables B E ω = (b, e) ∧ E ω = e) =
        eventProbability fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      propextSubmoduleEq fun ω => by simp only [pairVariables, Prod.mk.injEq]; tauto
    have r : eventProbability (fun ω => pairVariables B E ω = (b, e) ∧ E ω = e) = eventProbability fun ω => B ω = b ∧ E ω = e :=
      propextSubmoduleEq fun ω => by simp only [pairVariables, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : eventProbability (fun ω => A ω = c ∧ pairVariables B E ω = (b, e') ∧ E ω = e) = 0 :=
      valueEqZero_28 fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : eventProbability (fun ω => pairVariables B E ω = (b, e') ∧ E ω = e) = 0 :=
      valueEqZero_28 fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem existsSubmoduleZMod [Fintype Γ] {A : MixedSampleSpace → Δ} {B : MixedSampleSpace → Θ} {V E₀ : MixedSampleSpace → Γ} (h : Indep A B)
    (hV : IsDeterminedBy V A) (h₀ : IsUniformLocal E₀) : ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep (pairVariables E A) B ∧
      eventProbability (fun ω => E ω ≠ V ω) ≤ eventProbability fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.evalEqZero h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : MixedSampleSpace => () :=
    indepInProof hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := disjointBound (h.1.rootSharpMordellConjecture hV) h₀ hc I
  have hAB : Indep (submoduleSize U) (pairVariables A B) :=
    indepInProof (ExportDependsOnTheory.dependsOnSubmoduleSize U) hI hU.symm
  refine ⟨E, hE, (hAB.elimInProof h).1.mono (fun ω ω' e => ?_) (submoduleInjectiveSubmodule B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem zModIdentity_13 {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) :
    ((lieLeNorm X ω : ℤ) : ZMod q) = X ω := by simp [lieLeNorm]
theorem neZeroSubmoduleLe {q : ℕ} (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : (0 : ℝ) ≤ (lieLeNorm X ω : ℝ) := by
  unfold lieLeNorm; positivity
theorem qBound_3 {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : (lieLeNorm X ω : ℝ) ≤ q := by
  unfold lieLeNorm; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem qBound {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : |(lieLeNorm X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (neZeroSubmoduleLe X ω)).trans_le (qBound_3 X ω)

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
