module

public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.OrderReduction.RationalPointGtSqrt
public import P.ResidueBoxFamilies.ProductApproximation.CardCardProdGt
public import P.ResidueBoxFamilies.ProductApproximation.FamIdentity
public import P.ResidueBoxFamilies.ProductApproximation.FamProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyOperations.ActGt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace SubmoduleCardCondition

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ}

def split (Φ : Type) (r N : ℕ) : Fin N × (Φ × Fin (r + 1)) ≃ (Φ × Fin N) × Fin (r + 1) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun β := (β.1.2, (β.1.1, β.2))
  left_inv _ := rfl
  right_inv _ := rfl

def boxFrame {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ (i : Fin N) (α : Φ × Fin (r + 1)), Γ ((α.1, i), α.2) where
  toFun X i α := X ((α.1, i), α.2)
  invFun Y β := Y β.1.2 (β.1.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl

def toFunInvFun_14 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ p : Fin N × (Φ × Fin (r + 1)), Γ (split Φ r N p) where
  toFun X p := X (split Φ r N p)
  invFun Y β := Y ((split Φ r N).symm β)
  left_inv _ := rfl
  right_inv _ := rfl

theorem famIdentity_23 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} [∀ β, Fintype (Γ β)] (G : ∀ β, FamImpl w (Γ β))
    (X : MixedSampleSpace → ∀ β, Γ β) (hX : IsUniformLocal X) :
    (FamImpl.productSubmodules G).Y X = (FamImpl.productSubmodules fun i : Fin N => FamImpl.productSubmodules fun α : Φ × Fin (r + 1) => G ((α.1, i), α.2)).Y
      fun o => boxFrame (X o) := by
  rw [ArtinLSeries.CutOutInWeightImpl.PermCondition.famIdentity (split Φ r N) G X hX]
  exact ArtinLSeries.CutOutInWeightImpl.PermCondition.famIdentity_5 (fun p => G (split Φ r N p)) _
    (comapGt (FamilyOperations.uniqueApplySymmApply toFunInvFun_14) X hX)

theorem actGt_7 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : SubmoduleCondition_3 fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem actInProof_8 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ finiteIndexInProof : FamImpl w Γ}
    {y y' : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, IsUniformLocal X → finiteIndexInProof.Y X = ξ.Y X)
    (hy : ∀ X, IsUniformLocal X → y'.Y X = y.Y X) : Le act finiteIndexInProof y' δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hA : IsUniformLocal A := comapGt toFunInvFunMap_2 _ modInProof
  have hX : IsUniformLocal X := comapGt toFunInvFunMap _ modInProof
  have hB : IsUniformLocal fun o => act (A o) (X o) := comapGt (actGt_7 h.1) _ modInProof
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X modInProof

theorem submoduleNonneg_2 {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) : 0 ≤ submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem sqrtIdentity_16 (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

theorem cardIdentity_84 (Φ : Type) [Fintype Φ] (r N : ℕ) :
    ((N * Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) = Fintype.card ((Φ × Fin N) × Fin (r + 1)) := by
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring

end SubmoduleCardCondition

open SubmoduleCardCondition BlockCopies in
theorem NeZeroMatrixToNNRealData.existsMatrixDiagonal {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ : ℕ} [NeZero q] [NeZero q₁] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ subringInProof_5 neZeroSubring em : ℝ} {S S₁ realInProof_39 : ℝ} (hr : ElimBoundHRData S S₁ realInProof_39) (N : ℕ) (hN1 : 1 ≤ N)
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (I : NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ subringInProof_5 neZeroSubring em) :
    ∃ I' : NeZeroMatrixToNNRealData w sc h η β r (Φ × Fin N) q q₁ (fun α => finiteIndexInProof_18 (α.1.1, α.2)) k₀
        (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
        (Real.sqrt N * o + 1 / S₁) (Real.sqrt N * ν) lo U δ δ₁ subringInProof_5 (N * neZeroSubring)
        (N * em),
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), NeZeroFamZModCellData w sc q ((finiteIndexInProof_18 α).of_applyInProof h η)) (e' : ℝ), 0 ≤ e' →
        CondSuccCondition I.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e' →
          CondSuccCondition I'.y (FamImpl.productSubmodules fun α : (Φ × Fin N) × Fin (r + 1) => (ζ (α.1.1, α.2)).toFamImpl)
            (Real.sqrt N * e') := by
  have hbx := FamilyOperations.uniqueApplySymmApply (boxFrame (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q))
  set y' : FamImpl w (BoxShearEstimates.Box fun _ : (Φ × Fin N) × Fin (r + 1) => q) :=
    comapSubmodule (boxFrame (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q)) hbx (FamImpl.productSubmodules fun _ : Fin N => I.y)
    with hy'
  have hM : ∀ c : ℝ, 0 ≤ c → Real.sqrt (∑ _i : Fin N, (c * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2) =
      c * Real.sqrt (Fintype.card ((Φ × Fin N) × Fin (r + 1))) := by
    intro c hc
    rw [ArtinLSeries.CutOutInWeightImpl.PermCondition.sqrtIdentity_13 N _ (mul_nonneg hc (Real.sqrt_nonneg _)), cardIdentity_84]
  refine ⟨{
    hAddBound_3 := fun α j k => I.hAddBound_3 (α.1.1, α.2) j k
    hLe_24 := fun α j k => I.hLe_24 (α.1.1, α.2) j k
    hValueEqZero_3 := fun α j k hk => I.hValueEqZero_3 (α.1.1, α.2) j k hk
    hSubringIdentityIdentity := fun α j k hk => I.hSubringIdentityIdentity (α.1.1, α.2) j k hk
    y := y'
    rat := rationalPointComapSubmodule hbx (FamilyOperations.rationalPointGtSqrt hr hR hN₁ hD I.rat I.filterLeB hN h1)
    filterLeB := ?_
    abv := ?_
    upper := ?_
    mod := comapSubmodule_4 hbx (ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3.famProductSubmodules fun _ => I.mod)
    hPowLeQ := I.hPowLeQ }, ?_⟩
  ·
    by_cases hX : ∃ X : MixedSampleSpace → BoxShearEstimates.Box (fun _ : (Φ × Fin N) × Fin (r + 1) => q), IsUniformLocal X
    · obtain ⟨X, hX⟩ := hX
      rw [submoduleIdentity_5 _ X hX]
      have hZImpl : IsUniformLocal fun o => boxFrame (Γ := fun _ => ZMod q) (X o) := comapGt hbx X hX
      have h0 : CondSuccCondition I.y (FamilyOperations.aevalIff : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)) (submoduleInProof_46 I.y) := by
        intro Z hZ'
        rw [submoduleIdentity_5 I.y Z hZ']
        exact le_of_eq rfl
      have h2 := CondSuccCondition.productSubmodules (F := fun _ : Fin N => I.y) (F' := fun _ => FamilyOperations.aevalIff) (e := fun _ => submoduleInProof_46 I.y)
        (fun _ => h0) _ hZImpl
      have hz : (FamImpl.productSubmodules fun _ : Fin N => (FamilyOperations.aevalIff : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q))).Y
          (fun o => boxFrame (Γ := fun _ => ZMod q) (X o)) = 0 :=
        ArithmeticProofFramework.ResidueGeometry.LevelLift.spanEqZero_4 fun _ _ => rfl
      rw [hz, sqrtIdentity_16 N (submoduleNonneg_2 I.y)] at h2
      calc radius (y'.Y X) = dist ((FamImpl.productSubmodules fun _ : Fin N => I.y).Y fun o => boxFrame (Γ := fun _ => ZMod q) (X o)) 0 :=
            rfl
        _ ≤ Real.sqrt N * submoduleInProof_46 I.y := h2
        _ ≤ Real.sqrt N * ν := mul_le_mul_of_nonneg_left I.filterLeB (Real.sqrt_nonneg _)
    · rw [submoduleInProof_46, dif_neg hX]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_trans (submoduleNonneg_2 I.y) I.filterLeB)
  ·
    intro Q _ hQ hlo J
    have hi : ∀ i : Fin N, Le zMod_2 (FamImpl.productSubmodules fun α : Φ × Fin (r + 1) => (J ((α.1, i), α.2)).toNeZeroSubmoduleZModDigitsData.toFamImpl) I.y
        (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.abv (fun α => Q ((α.1, i), α.2)) (fun α => hQ _) (fun α => hlo _) (fun α => J ((α.1, i), α.2))
    have h2 := actGt (actGt_2 (act := fun _ => zMod_2) hi) hbx
    have h3 := actGt_3 h2 (boxFrame (Φ := Φ) (r := r) (N := N) (Γ := fun β => ZMod (Q β)))
    have h4 := actInProof_8 (act := zMod_2) (finiteIndexInProof := FamImpl.productSubmodules fun β => (J β).toNeZeroSubmoduleZModDigitsData.toFamImpl) (y' := y') h3
      (fun X hX => famIdentity_23 _ X hX) (fun _ _ => rfl)
    rw [hM δ hδ] at h4
    exact h4
  ·
    intro ζ₁ hG
    have hi : ∀ i : Fin N, Le zMod_2 I.y (FamImpl.productSubmodules fun α : Φ × Fin (r + 1) => (ζ₁ ((α.1, i), α.2)).toFamImpl)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.upper (fun α => ζ₁ ((α.1, i), α.2)) fun α => hG _
    have h2 := actGt_3 (actGt_2 (act := fun _ => zMod_2) hi) (boxFrame (Φ := Φ) (r := r) (N := N)
      (Γ := fun _ => ZMod q))
    have h3 := actGt h2 (FamilyOperations.uniqueApplySymmApply (boxFrame (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q₁)))
    have h4 := actInProof_8 (act := zMod_2) (finiteIndexInProof := y') (y' := FamImpl.productSubmodules fun β => (ζ₁ β).toFamImpl) h3
      (fun _ _ => rfl) (fun X hX => famIdentity_23 _ X hX)
    rw [hM δ₁ hδ₁] at h4
    exact h4
  ·
    intro ζ e' he argumentInProof_6 X hX
    have h2 := CondSuccCondition.productSubmodules (F := fun _ : Fin N => I.y) (F' := fun _ => FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (e := fun _ => e')
      (fun _ => argumentInProof_6)
    have h3 := CondSuccCondition.comapSubmodule hbx h2 X hX
    rw [sqrtIdentity_16 N he] at h3
    rw [famIdentity_23 _ X hX]
    exact h3

end ArtinLSeries.RampProfiles
