module

public import P.ResidueBoxFamilies.ProductApproximation.FamBox

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BoxSqrtSqEqAbsTheory.SqrtSqEqAbsNotIsEmptyIffTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actInProof_20 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (e : Γ' ≃ Γ) (f : Δ' ≃ Δ) {act' : Γ' → Δ' → Γ'} {finiteIndexInProof : FamImpl w Γ'} {y' : FamImpl w Δ'}
    (hact : ∀ a d, e (act' a d) = act (e a) (f d))
    (hξ : ∀ A : MixedSampleSpace → Γ', IsUniformLocal A → finiteIndexInProof.Y A = ξ.Y fun o => e (A o))
    (hy : ∀ X : MixedSampleSpace → Δ', IsUniformLocal X → y'.Y X = y.Y fun o => f (X o)) : Le act' finiteIndexInProof y' δ := by
  have hbij : ∀ d, Function.Bijective fun a => act' a d := by
    intro d
    have h1 : (fun a => act' a d) = e.symm ∘ (fun b => act b (f d)) ∘ e := by
      funext a
      simp only [Function.comp_apply, ← hact, Equiv.symm_apply_apply]
    rw [h1]
    exact e.symm.bijective.comp ((h.1 (f d)).comp e.bijective)
  refine ⟨hbij, fun A X modInProof => ?_⟩
  have hU2Impl : IsUniformLocal fun o => (e (A o), f (X o)) :=
    ArtinLSeries.FamilyOperations.comapGt (ArtinLSeries.FamilyOperations.uniqueApplySymmApply (e.prodCongr f)) _ modInProof
  let g : Γ' × Δ' → Γ' × Δ' := fun p => (act' p.1 p.2, p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ hp
      simp only [g, Prod.mk.injEq] at hp
      obtain ⟨h1, rfl⟩ := hp
      rw [(hbij d).1 h1]
    · rintro ⟨b, d⟩
      obtain ⟨a, ha⟩ := (hbij d).2 b
      exact ⟨(a, d), by simp only [g, ha]⟩
  have hA : IsUniformLocal A := IsUniformLocal.computableGt (E := A) (E' := X) modInProof
  have hX : IsUniformLocal X := IsUniformLocal.snd (E := A) (E' := X) modInProof
  have hg' : IsUniformLocal fun o => (act' (A o) (X o), X o) :=
    ArtinLSeries.FamilyOperations.comapGt (ArtinLSeries.FamilyOperations.uniqueApplySymmApply (Equiv.ofBijective g hg)) _ modInProof
  have hA' : IsUniformLocal fun o => act' (A o) (X o) := IsUniformLocal.computableGt (E := fun o => act' (A o) (X o)) (E' := X) hg'
  rw [hξ A hA, hξ _ hA', hy X hX]
  have hfunImpl : (fun o => e (act' (A o) (X o))) = fun o => act (e (A o)) (f (X o)) := funext fun o => hact _ _
  rw [hfunImpl]
  exact h.2 _ _ hU2Impl

theorem valueNonneg_430 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {act : Γ → Δ → Γ}
    {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) : 0 ≤ δ := by
  obtain ⟨E, J, -, hE, -⟩ := finsuppIdentity (Γ × Δ) ∅
  exact dist_nonneg.trans (h.2 (fun o => (E o).1) (fun o => (E o).2) hE)

theorem famIdentity_32 {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) {Γ : σ × Fin N → Type}
    [∀ k, Fintype (Γ k)] (F : ∀ k, FamImpl w (Γ k)) (X : MixedSampleSpace → ∀ k, Γ k) (hX : IsUniformLocal X) :
    (FamImpl.productSubmodules fun l : Fin N => FamImpl.productSubmodules fun i : σ => F (i, l)).Y (fun o l i => X o (i, l)) = (FamImpl.productSubmodules F).Y X := by
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : σ × Fin N, IsPolarToInvariants ((F k).Y fun ω => X ω k) ∧ IsFixedByStabilizer (fun ω => X ω k) ((F k).Y fun ω => X ω k) :=
    fun k => ⟨matrixCondition_4 w.A.prod ((F k).mean _ (hU k)), (F k).fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hI hx
  have hp := hK.spanIdentity_15 hmem
  have hc := hK.spanIdentity_33 (s := Finset.univ) (t := Finset.univ)
    (u := fun (i : σ) (l : Fin N) => (F (i, l)).Y fun ω => X ω (i, l)) (fun i _ l _ => hmem (i, l))
  exact (hp.trans hc).symm

theorem sqrtIdentity_9 (σ : Type) [Fintype σ] (N : ℕ) (δ : ℝ) :
    Real.sqrt (∑ _l : Fin N, (δ * Real.sqrt (Fintype.card σ)) ^ 2) =
      |δ| * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (δ ^ 2 * (Fintype.card σ : ℝ)) = δ ^ 2 * ((Fintype.card σ * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BoxSqrtSqEqAbsTheory.SqrtSqEqAbsNotIsEmptyIffTheory

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BoxSqrtSqEqAbsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.EnvRpowLeOneOfOneLeOfNonposTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famGtFamZMod {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → MatrixInProof}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (topIdentity_2 : MatrixMvPolynomialElimPowLeData w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.AtTopMeasureCondition sc (Q k) (ofApply h η P k.1),
          Le IsAlgebraicCondition.zMod_65 (FamImpl.productSubmodules fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl)
            (famZMod_9 N (famBox_11 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) topIdentity_2.st.y))
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, NeZeroFamZModCellData w sc (2 ^ e₃) (ofApply h η P k.1), (∀ k, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ k)) →
        Le (zMod_50 (IsAlgebraicCondition.elimAlgebraMap_2 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (famZMod_9 N (famBox_11 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) topIdentity_2.st.y)) (FamImpl.productSubmodules fun k => (ζ k).toFamImpl)
          (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  classical
  let f : (∀ k : (σ ⊕ σ) × Fin N, ZMod (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) k.1)) ≃
      (Fin N → Box (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex))) :=
    { toFun := fun X l => boxElim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (fun s => X (s, l))
      invFun := fun Y k => (boxElim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)).symm (Y k.2) k.1
      left_inv := fun X => by funext k; simp only [Equiv.symm_apply_apply]
      right_inv := fun Y => by funext l; simp only [Equiv.apply_symm_apply] }
  have hbound : ∀ (δ' : ℝ), (N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ') →
      Real.sqrt (∑ _l : Fin N, (δ' * Real.sqrt (Fintype.card σ)) ^ 2) ≤
        δ' * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    intro δ' hLe_2
    rw [SqrtSqEqAbsNotIsEmptyIffTheory.sqrtIdentity_9]
    rcases hLe_2 with h0 | h0 | h0
    · subst h0; simp
    · simp [Fintype.card_eq_zero]
    · rw [abs_of_nonneg h0]
  have hcaseImpl : ∀ (δ' : ℝ), (∀ l : Fin N, Nonempty σ → 0 ≤ δ' * Real.sqrt (Fintype.card σ)) →
      N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ' := by
    intro δ' h
    by_cases hN : N = 0
    · exact Or.inl hN
    by_cases hσ : IsEmpty σ
    · exact Or.inr (Or.inl hσ)
    refine Or.inr (Or.inr ?_)
    have hNeInProof : Nonempty σ := not_isEmpty_iff.mp hσ
    have h0 := h ⟨0, Nat.pos_of_ne_zero hN⟩ hNeInProof
    have hpos : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_contra hneg
    have hlt : δ' < 0 := lt_of_not_ge hneg
    nlinarith
  refine ⟨fun Q _ hQ1Impl hQ2Impl J => ?_, fun ζ hζ => ?_⟩
  · have hl : ∀ l : Fin N, Le zMod_130 (FamImpl.productSubmodules fun i => (J (i, l)).toNeZeroSubmoduleZModDigitsData.toFamImpl) topIdentity_2.st.y
        (δ * Real.sqrt (Fintype.card σ)) := fun l =>
      topIdentity_2.comapBoundZeroLeOneLe (fun i => Q (i, l)) (fun i => hQ1Impl (i, l)) (fun i => hQ2Impl (i, l)) (fun i => J (i, l))
    have hP := FamilyOperations.actGt_2 hl
    let c : (∀ k : σ × Fin N, ZMod (Q k)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (Q (i, l))) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := SqrtSqEqAbsNotIsEmptyIffTheory.actInProof_20 hP c f
      (act' := IsAlgebraicCondition.zMod_65) (finiteIndexInProof := FamImpl.productSubmodules fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (y' := famZMod_9 N (famBox_11 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) topIdentity_2.st.y))
      (fun a d => rfl)
      (fun A hA => (SqrtSqEqAbsNotIsEmptyIffTheory.famIdentity_32 N (fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) A hA).symm)
      (fun X _ => rfl)
    exact FamilyOperations.actInProof hT (hbound δ (hcaseImpl δ fun l _ => SqrtSqEqAbsNotIsEmptyIffTheory.valueNonneg_430 (hl l)))
  · have hl : ∀ l : Fin N, Le zMod_132 topIdentity_2.st.y (FamImpl.productSubmodules fun i => (ζ (i, l)).toFamImpl)
        (δ₁ * Real.sqrt (Fintype.card σ)) := fun l =>
      topIdentity_2.upper (fun i => ζ (i, l)) (fun i => hζ (i, l))
    have hP := FamilyOperations.actGt_2 hl
    let c : (∀ k : σ × Fin N, ZMod (2 ^ e₃)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (2 ^ e₃)) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := SqrtSqEqAbsNotIsEmptyIffTheory.actInProof_20 hP f c
      (act' := zMod_50 (IsAlgebraicCondition.elimAlgebraMap_2 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
      (finiteIndexInProof := famZMod_9 N (famBox_11 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) topIdentity_2.st.y))
      (y' := FamImpl.productSubmodules fun k => (ζ k).toFamImpl)
      (fun a d => by
        funext l s
        cases s with
        | inl i =>
          show a (Sum.inr i, l) + (((0 : ℤ)) : ZMod _) = a (Sum.inr i, l)
          rw [Int.cast_zero, add_zero]
        | inr i =>
          show a (Sum.inl i, l) + ((((d (i, l)).val : ℤ)) : ZMod _) = a (Sum.inl i, l) + ((d (i, l)).val : ZMod _)
          rw [Int.cast_natCast])
      (fun X _ => rfl)
      (fun X hX => (SqrtSqEqAbsNotIsEmptyIffTheory.famIdentity_32 N (fun k => (ζ k).toFamImpl) X hX).symm)
    exact FamilyOperations.actInProof hT (hbound δ₁ (hcaseImpl δ₁ fun l _ => SqrtSqEqAbsNotIsEmptyIffTheory.valueNonneg_430 (hl l)))

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.BoxSqrtSqEqAbsTheory
