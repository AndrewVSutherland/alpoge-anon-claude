module
public import P.ResidueConePoints.ProfileLinks.SpanUniv
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {r n : ℕ}

omit [W.IsDense] in
private theorem measurableSetMeasurableIndicator {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p γ) := by
  have hIooIdentity : MeasurableSet (windowRange p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (filterIndicatorPrime (p := p)).1.1
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨hγ.1.indicator hIooIdentity, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [W.IsDense] in
private theorem spanMembership {𝒦 : Set W.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : boxSum s u ∈ 𝒦 := by
  unfold boxSum
  have hl : ∀ i ∈ s.toList, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))

private theorem indicatorIdentityMemMatrix_2 {Γ σ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {X : MixedSampleSpace → Γ}
    (hX : IsUniformLocal X) (T : Γ ≃ (σ → ZMod p)) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ γ α, IsBoundedWeight p γ → D.weightedFiltration γ (fun ω => T (X ω) α) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ IsFixedByStabilizer X x := by
  have hU : IsUniformLocal fun ω => T (X ω) := ExportDependsOnTheory.submoduleIndep hX T
  obtain ⟨𝒦, hflatImpl, hAddBound_23, hfix, -⟩ := D.flat (E := fun α ω => T (X ω) α) hU
  refine ⟨𝒦, hflatImpl, fun γ α hγ => hAddBound_23 γ α hγ, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  intro ω ω' h
  funext α
  show T (X ω) α = T (X ω') α
  rw [h]

private theorem aevalIdentityEqZ_2 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : aevalIdentity_6 (-s) (aevalIdentity_6 s y) = y := by
  unfold aevalIdentity_6
  rw [Matrix.mulVec_mulVec, matrixIdentity_46, neg_add_cancel, matrixEqOne_7, Matrix.one_mulVec]

private theorem aevalIdentityEqZ_3 {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : aevalIdentity_6 s (aevalIdentity_6 (-s) y) = y := by
  simpa using aevalIdentityEqZ_2 (-s) y

private def zMod_69 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun y := aevalIdentity_6 s y
  invFun y := aevalIdentity_6 (-s) y
  left_inv y := aevalIdentityEqZ_2 s y
  right_inv y := aevalIdentityEqZ_3 s y

private def zMod_236 (r n : ℕ) (s : ZMod p) :
    (Fin (r + 1) × Fin n → ZMod p) ≃ (Fin (r + 1) × Fin n → ZMod p) where
  toFun x a := aevalIdentity_6 s (fun α => x (α, a.2)) a.1
  invFun x a := aevalIdentity_6 (-s) (fun α => x (α, a.2)) a.1
  left_inv x := by
    funext a
    exact congrFun (aevalIdentityEqZ_2 s fun α => x (α, a.2)) a.1
  right_inv x := by
    funext a
    exact congrFun (aevalIdentityEqZ_3 s fun α => x (α, a.2)) a.1

theorem spanUnivMemMatrixCondition {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (w : SpecAlgebraicClosureCarrier) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧
      (∀ γ : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) → ∀ j < n, spanUniv_26 D γ (submoduleZMod_78 Z j) w ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ IsFixedByStabilizer Z x := by
  have hG : IsUniformLocal fun ω (a : Fin (r + 1) × Fin n) => digitAt p a.2 (Z ω a.1) :=
    ArithmeticProofFramework.ResidueGeometry.zModGt (E := fun α ω => Z ω α) hZImpl
  have hfunImpl : IsDeterminedBy (fun ω (a : Fin (r + 1) × Fin n) => digitAt p a.2 (Z ω a.1)) Z := by
    intro ω ω' h
    funext a
    show digitAt p a.2 (Z ω a.1) = digitAt p a.2 (Z ω' a.1)
    rw [h]
  cases w with
  | none =>
    obtain ⟨𝒦, hflatImpl, hAddBound_23, hfix⟩ := indicatorIdentityMemMatrix_2 (D := D) hG (Equiv.refl _)
    refine ⟨𝒦, hflatImpl, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono hfunImpl⟩⟩
    exact spanMembership hflatImpl _ _ fun i _ => hAddBound_23 _ (i, ⟨j, hj⟩) (measurableSetMeasurableIndicator (hγ _))
  | some u =>
    obtain ⟨𝒦, hflatImpl, hAddBound_23, hfix⟩ := indicatorIdentityMemMatrix_2 (D := D) hG (zMod_236 r n (u : ZMod p))
    refine ⟨𝒦, hflatImpl, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono hfunImpl⟩⟩
    exact spanMembership hflatImpl _ _ fun i _ => hAddBound_23 _ (i, ⟨j, hj⟩) (measurableSetMeasurableIndicator (hγ _))

theorem matrixConditionSpanUniv {e : MixedSampleSpace → Fin (r + 1) → ZMod p} (he : IsUniformLocal e) {γ : Fin (r + 1) → ℝ → ℝ≥0}
    (hγ : ∀ i, IsBoundedWeight p (γ i)) (w : SpecAlgebraicClosureCarrier) : IsPolarToInvariants (spanUniv_26 D γ e w) ∧ IsFixedByStabilizer e (spanUniv_26 D γ e w) := by
  cases w with
  | none =>
    obtain ⟨𝒦, hflatImpl, hAddBound_23, hfix⟩ := indicatorIdentityMemMatrix_2 (D := D) he (Equiv.refl _)
    exact hfix _ (spanMembership hflatImpl _ _ fun i _ => hAddBound_23 _ i (measurableSetMeasurableIndicator (hγ _)))
  | some u =>
    obtain ⟨𝒦, hflatImpl, hAddBound_23, hfix⟩ := indicatorIdentityMemMatrix_2 (D := D) he (zMod_69 r (u : ZMod p))
    exact hfix _ (spanMembership hflatImpl _ _ fun i _ => hAddBound_23 _ i (measurableSetMeasurableIndicator (hγ _)))

end ArtinLSeries.ProjectiveLineCones.RevMeasureTheoryTheory
