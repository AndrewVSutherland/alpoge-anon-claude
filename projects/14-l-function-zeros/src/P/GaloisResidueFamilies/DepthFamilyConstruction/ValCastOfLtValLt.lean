module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MeasureRealIUnionFintypeLeValCastTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {D : Type} [Fintype D] [DecidableEq D]

def zMod_262 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) : ZMod q₁ × ZMod q₂ ≃ ZMod q₂ × ZMod q₁ where
  toFun p := if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1)
  invFun p := if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1)
  left_inv := by
    rintro ⟨a, u⟩
    by_cases hu : u.val < q₁
    · have ha : ((a.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)]; exact a.val_lt
      simp only [hu, if_true]
      rw [if_pos ha]
      refine Prod.ext ?_ ?_
      · show (((a.val : ZMod q₂)).val : ZMod q₁) = a
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h), ZMod.natCast_zmod_val]
      · show (((u.val : ZMod q₁)).val : ZMod q₂) = u
        rw [ZMod.val_cast_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [hu, if_false]
  right_inv := by
    rintro ⟨c, b⟩
    by_cases hc : c.val < q₁
    · have hb : ((b.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h)]; exact b.val_lt
      simp only [hc, if_true]
      rw [if_pos hb]
      refine Prod.ext ?_ ?_
      · show (((c.val : ZMod q₁)).val : ZMod q₂) = c
        rw [ZMod.val_cast_of_lt hc, ZMod.natCast_zmod_val]
      · show (((b.val : ZMod q₂)).val : ZMod q₁) = b
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h), ZMod.natCast_zmod_val]
    · simp only [hc, if_false]

theorem zModIdentity_273 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₁ × ZMod q₂) :
    zMod_262 h p = if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1) := rfl

theorem zModIdentity_244 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₂ × ZMod q₁) :
    (zMod_262 h).symm p = if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1) := rfl

theorem zModIdentity_215 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (a : ZMod q₁) (u : ZMod q₂)
    (hu : u.val < q₁) : (zMod_262 h (a, u)).1.val = a.val := by
  rw [zModIdentity_273, if_pos hu]
  exact ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)

theorem zModIdentity_252 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (x : ZMod q₂) (u : ZMod q₁)
    (hx : x.val < q₁) : ((zMod_262 h).symm (x, u)).1.val = x.val := by
  rw [zModIdentity_244, if_pos hx]
  exact ZMod.val_cast_of_lt hx

def equivArrowProdEquivProdArrow {α β γ δ : Type} (σ : α × β ≃ γ × δ) : (D → α) × (D → β) ≃ (D → γ) × (D → δ) where
  toFun p := (fun j => (σ (p.1 j, p.2 j)).1, fun j => (σ (p.1 j, p.2 j)).2)
  invFun p := (fun j => (σ.symm (p.1 j, p.2 j)).1, fun j => (σ.symm (p.1 j, p.2 j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp

def zMod_8 {α β γ δ Γ : Type} (σ : α × β ≃ γ × δ) :
    ((D → α) × (D → β)) × Γ ≃ ((D → γ) × Γ) × (D → δ) where
  toFun z := (((equivArrowProdEquivProdArrow σ z.1).1, z.2), (equivArrowProdEquivProdArrow σ z.1).2)
  invFun y := ((equivArrowProdEquivProdArrow σ).symm (y.1.1, y.2), y.1.2)
  left_inv z := by simp
  right_inv y := by simp

theorem submoduleIndepZModGt {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (σ : α × β ≃ γ × δ)
    (X : MixedSampleSpace → D → α) (W : MixedSampleSpace → D → β) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ) (h : IsUniformLocal (pairVariables (pairVariables X W) V)) :
    IsUniformLocal (pairVariables (fun o j => (σ (X o j, W o j)).1) V) := by
  have h1 := ExportDependsOnTheory.submoduleIndep h (zMod_8 (D := D) (Γ := Γ) σ)
  exact ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o => (zMod_8 (D := D) (Γ := Γ) σ (pairVariables (pairVariables X W) V o)).1)
    (E' := fun o => (zMod_8 (D := D) (Γ := Γ) σ (pairVariables (pairVariables X W) V o)).2) h1

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem sumBound_4 (A : D → MixedSampleSpace → Prop) : eventProbability (fun o => ∃ j, A j o) ≤ ∑ j, eventProbability (A j) := by
  have hs : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by ext; simp
  unfold eventProbability
  rw [hs]
  exact measureReal_iUnion_fintype_le _

theorem subBound_61 {q₁ q₂ : ℕ} [NeZero q₂] (h : q₁ ≤ q₂) {E : MixedSampleSpace → ZMod q₂} (hE : IsUniformLocal E) :
    eventProbability (fun o => ¬ (E o).val < q₁) ≤ ((q₂ : ℝ) - q₁) / q₂ := by
  rw [ExportDependsOnTheory.filterIdentityUnivGt hE (fun u => ¬ u.val < q₁)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h]
  have key : ∀ s : Finset (ZMod q₂), (∀ u ∈ s, ¬ u.val < q₁) → s.card ≤ q₂ - q₁ := by
    intro s hs
    calc s.card = (s.image ZMod.val).card := (Finset.card_image_of_injective _ (ZMod.val_injective q₂)).symm
      _ ≤ (Finset.Ico q₁ q₂).card := by
          refine Finset.card_le_card fun n hn => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Ico.mpr ⟨not_lt.mp (hs a ha), a.val_lt⟩
      _ = q₂ - q₁ := Nat.card_Ico _ _
  exact Nat.cast_le.mpr (key _ fun u hu => by simp only [Finset.mem_filter] at hu; exact hu.2)

theorem sumEqCard {q₁ q₂ : ℕ} : ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ = Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem cardBound_202 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : expIdentity D q₁ → Θ → expIdentity D q₂),
      ∀ (X : MixedSampleSpace → expIdentity D q₁) (W : MixedSampleSpace → Θ) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ), IsUniformLocal (pairVariables (pairVariables X W) V) →
        IsUniformLocal (pairVariables (fun o => f (X o) (W o)) V) ∧
          eventProbability (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₂, inferInstance, inferInstance, fun x w j => (zMod_262 h (x j, w j)).1, ?_⟩
  intro X W Γ _ V hHstop_2
  refine ⟨submoduleIndepZModGt (zMod_262 h) X W V hHstop_2, ?_⟩
  have hW : IsUniformLocal W := ExportDependsOnTheory.submoduleHASubmodule (ExportDependsOnTheory.submoduleSubmoduleHA hHstop_2)
  have hCoordEqDualNumber : ∀ j, IsUniformLocal fun o => W o j := fun j => ((iffCardSubmoduleIndep (E := fun j o => W o j)).mp hW).1 j
  calc _ ≤ eventProbability (fun o => ∃ j, ¬ (W o j).val < q₁) :=
        unfoldMeasureRealMonoLe_3 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (zModIdentity_215 h _ _ hlt)⟩
    _ ≤ ∑ j, eventProbability (fun o => ¬ (W o j).val < q₁) := sumBound_4 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => subBound_61 h (hCoordEqDualNumber j)
    _ = _ := sumEqCard

theorem cardBound_219 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : expIdentity D q₂ → Θ → expIdentity D q₁),
      ∀ (X : MixedSampleSpace → expIdentity D q₂) (W : MixedSampleSpace → Θ) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ), IsUniformLocal (pairVariables (pairVariables X W) V) →
        IsUniformLocal (pairVariables (fun o => f (X o) (W o)) V) ∧
          eventProbability (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₁, inferInstance, inferInstance, fun x w j => ((zMod_262 h).symm (x j, w j)).1, ?_⟩
  intro X W Γ _ V hHstop_2
  refine ⟨submoduleIndepZModGt (zMod_262 h).symm X W V hHstop_2, ?_⟩
  have hX : IsUniformLocal X := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleSubmoduleHA hHstop_2)
  have hEvalAddMonoidHomIdentity : ∀ j, IsUniformLocal fun o => X o j := fun j => ((iffCardSubmoduleIndep (E := fun j o => X o j)).mp hX).1 j
  calc _ ≤ eventProbability (fun o => ∃ j, ¬ (X o j).val < q₁) :=
        unfoldMeasureRealMonoLe_3 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (zModIdentity_252 h _ _ hlt)⟩
    _ ≤ ∑ j, eventProbability (fun o => ¬ (X o j).val < q₁) := sumBound_4 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => subBound_61 h (hEvalAddMonoidHomIdentity j)
    _ = _ := sumEqCard

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MeasureRealIUnionFintypeLeValCastTheory

end
