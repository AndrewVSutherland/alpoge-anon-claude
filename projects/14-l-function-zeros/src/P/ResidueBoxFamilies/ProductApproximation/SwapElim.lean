module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.RationalPointGtSqrt
public import P.ResidueBoxFamilies.ProductApproximation.FamZMod2
public import P.ResidueBoxFamilies.ProductApproximation.ZModNeZero
public import P.ResidueBoxFamilies.ProductApproximation.FamProductSubmodules
public import P.ResidueBoxFamilies.ProductApproximation.CardCardProdGt
public import P.ResidueBoxFamilies.ProductApproximation.FamIdentity
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ComapSubmoduleGtRec
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.IsAlgebraicCondition ArtinLSeries.RampProfiles

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def elimInProof_64 (σ : Type) (q q₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => q₂) (fun _ => q)

instance instNeZeroElim_5 {σ : Type} {q q₂ : ℕ} [NeZero q] [NeZero q₂] (α : σ ⊕ σ) : NeZero (elimInProof_64 σ q q₂ α) := by
  cases α <;> simp only [elimInProof_64, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def zModElim_3 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (elimInProof_64 σ q q₂ k.1)) ≃
      (Fin N → (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) where
  toFun X i := (fun α => X (Sum.inr α, i), fun α => X (Sum.inl α, i))
  invFun Y k := match k with
    | (Sum.inl α, i) => (Y i).2 α
    | (Sum.inr α, i) => (Y i).1 α
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv _ := rfl

def elimInProof_114 (σ : Type) (eq eq₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => eq₂) (fun _ => eq)

theorem elimIdentity_56 {σ : Type} (eq eq₂ : ℕ) (α : σ ⊕ σ) : elimInProof_64 σ (2 ^ eq) (2 ^ eq₂) α = 2 ^ elimInProof_114 σ eq eq₂ α := by
  cases α <;> rfl

def matrixInProof_291 {σ : Type} (a : σ → MatrixInProof) : σ ⊕ σ → MatrixInProof :=
  Sum.elim (fun α => matrixInProof_111 (a α) (1 / 2)) fun α => matrixInProof_146 (a α) (1 / 2)

def matrixOfApply_5 {σ : Type} (h η : ℝ) (a : σ → MatrixInProof) : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun α => (matrixInProof_291 a α).of_applyInProof h η

theorem elimIdentity_66 {σ : Type} (h η : ℝ) (a : σ → MatrixInProof) :
    matrixOfApply_5 h η a = Sum.elim (fun α => (matrixInProof_111 (a α) (1 / 2)).of_applyInProof h η) fun α => (matrixInProof_146 (a α) (1 / 2)).of_applyInProof h η := by
  funext α
  cases α <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ : ℕ} [NeZero q] [NeZero q₂]

def famBox_9 (N : ℕ) (y : FamImpl w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))) :
    FamImpl w (∀ k : (σ ⊕ σ) × Fin N, ZMod (elimInProof_64 σ q q₂ k.1)) :=
  comapSubmodule (zModElim_3 σ q q₂ N) (FamilyOperations.uniqueApplySymmApply _) (FamImpl.productSubmodules fun _ : Fin N => y)

def famZMod_20 (F₁ : σ → FamImpl w (ZMod q)) (F₂ : σ → FamImpl w (ZMod q₂)) (N : ℕ) :
    ∀ k : (σ ⊕ σ) × Fin N, FamImpl w (ZMod (elimInProof_64 σ q q₂ k.1))
  | (Sum.inl α, _) => F₂ α
  | (Sum.inr α, _) => F₁ α

def boxInProof (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) → σ × Fin N → ℤ :=
  fun d k => ((d k).val : ℤ)

theorem sqrtIdentity_3 (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

def equivArrowProdEquivProdArrow {N : ℕ} (Γ Δ : Fin N → Type) : ((∀ i, Γ i) × ∀ i, Δ i) ≃ ∀ i, Γ i × Δ i where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem famProductSubmodules_5 {N : ℕ} {Γ : Fin N → Type} [∀ i, Fintype (Γ i)] {F F' : ∀ i, FamImpl w (Γ i)} {e : ℝ}
    (h : ∀ i, CondSuccCondition (F i) (F' i) e) : CondSuccCondition (FamImpl.productSubmodules F) (FamImpl.productSubmodules F') (Real.sqrt N * e) := by
  intro X hX
  have h2 := CondSuccCondition.productSubmodules h X hX
  by_cases he : 0 ≤ e
  · exact h2.trans_eq (sqrtIdentity_3 N he)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hi := ((iffCardSubmoduleIndep (E := fun i o => X o i)).mp hX).1 ⟨0, hN⟩
      have h3 := h ⟨0, hN⟩ _ hi
      exact he (le_trans dist_nonneg h3)

theorem actGt_12 {N : ℕ} {Γ Δ : Fin N → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]
    {act : ∀ i, Γ i → Δ i → Γ i} {F : ∀ i, FamImpl w (Γ i)} {G : ∀ i, FamImpl w (Δ i)} {d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Le (act i) (F i) (G i) (d * Real.sqrt c)) :
    Le (fun a x i => act i (a i) (x i)) (FamImpl.productSubmodules F) (FamImpl.productSubmodules G) (d * Real.sqrt (c * N)) := by
  have hp := actGt_2 (act := act) h
  refine ⟨hp.1, fun A X modInProof => ?_⟩
  have h2 := hp.2 A X modInProof
  by_cases h0 : 0 ≤ d * Real.sqrt c
  · refine h2.trans_eq ?_
    rw [sqrtIdentity_3 N h0, Real.sqrt_mul hc]
    ring
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hZImpl : IsUniformLocal fun o i => (A o i, X o i) :=
        FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (equivArrowProdEquivProdArrow Γ Δ)) _ modInProof
      have hi := ((iffCardSubmoduleIndep (E := fun i o => (A o i, X o i))).mp hZImpl).1 ⟨0, hN⟩
      have h3 := (h ⟨0, hN⟩).2 (fun o => A o ⟨0, hN⟩) (fun o => X o ⟨0, hN⟩) hi
      exact h0 (le_trans dist_nonneg h3)

theorem actGt_11 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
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

theorem actInProof_29 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ finiteIndexInProof : FamImpl w Γ}
    {y y' : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, IsUniformLocal X → finiteIndexInProof.Y X = ξ.Y X)
    (hy : ∀ X, IsUniformLocal X → y'.Y X = y.Y X) : Le act finiteIndexInProof y' δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hA : IsUniformLocal A := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 _ modInProof
  have hX : IsUniformLocal X := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ modInProof
  have hB : IsUniformLocal fun o => act (A o) (X o) := FamilyOperations.comapGt (actGt_11 h.1) _ modInProof
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X modInProof

theorem actInProof_31 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : FamImpl w Γ}
    {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (hact : ∀ a d, act a d = act' a d) : Le act' ξ y δ := by
  have hEqImpl : act = act' := funext fun a => funext fun d => hact a d
  subst hEqImpl
  exact h

def finsuppDomLCongr_2 (σ : Type) (N : ℕ) : Fin N × (σ ⊕ σ) ≃ (σ ⊕ σ) × Fin N where
  toFun p := (p.2.swap, p.1)
  invFun k := (k.2, k.1.swap)
  left_inv p := by
    rcases p with ⟨i, s⟩
    simp
  right_inv k := by
    rcases k with ⟨s, i⟩
    simp

def toFunInvFun_14 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (finsuppDomLCongr_2 σ N p) where
  toFun X p := X (finsuppDomLCongr_2 σ N p)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y (i, Sum.inr α)
    | (Sum.inr α, i) => Y (i, Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext p
    rcases p with ⟨i, α | α⟩ <;> rfl

def swapInProof_2 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ (i : Fin N) (s : σ ⊕ σ), Γ (s.swap, i) where
  toFun X i s := X (s.swap, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

theorem famIdentity_29 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, FamImpl w (Γ k))
    (X : MixedSampleSpace → ∀ k, Γ k) (hX : IsUniformLocal X) :
    (FamImpl.productSubmodules G).Y X = (FamImpl.productSubmodules fun i : Fin N => FamImpl.productSubmodules fun s : σ ⊕ σ => G (s.swap, i)).Y
      fun o i s => X o (s.swap, i) := by
  have hZImpl : IsUniformLocal fun o p => X o (finsuppDomLCongr_2 σ N p) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (toFunInvFun_14 (Γ := Γ))) X hX
  rw [ArtinLSeries.CutOutInWeightImpl.PermCondition.famIdentity (finsuppDomLCongr_2 σ N) G X hX]
  exact ArtinLSeries.CutOutInWeightImpl.PermCondition.famIdentity_5 (fun p => G (finsuppDomLCongr_2 σ N p)) _ hZImpl

def equivProdComm {N : ℕ} {Γ : σ × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (Equiv.prodComm (Fin N) σ p) where
  toFun X p := X (Equiv.prodComm (Fin N) σ p)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem famIdentity_28 {N : ℕ} {Γ : σ × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, FamImpl w (Γ k))
    (X : MixedSampleSpace → ∀ k, Γ k) (hX : IsUniformLocal X) :
    (FamImpl.productSubmodules G).Y X = (FamImpl.productSubmodules fun i : Fin N => FamImpl.productSubmodules fun α : σ => G (α, i)).Y fun o i α => X o (α, i) := by
  have hZImpl : IsUniformLocal fun o p => X o (Equiv.prodComm (Fin N) σ p) :=
    FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (equivProdComm (Γ := Γ))) X hX
  rw [ArtinLSeries.CutOutInWeightImpl.PermCondition.famIdentity (Equiv.prodComm (Fin N) σ) G X hX]
  exact ArtinLSeries.CutOutInWeightImpl.PermCondition.famIdentity_5 (fun p => G (Equiv.prodComm (Fin N) σ p)) _ hZImpl

def zModElim_4 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (elimInProof_64 σ q q₂ k.1)) ≃
      (Fin N → ∀ s : σ ⊕ σ, ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s)) where
  toFun X i s := match s with
    | Sum.inl α => X (Sum.inr α, i)
    | Sum.inr α => X (Sum.inl α, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

def boxInProof_28 (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) ≃ (Fin N → Box fun _ : σ => q₃) where
  toFun d i α := d (α, i)
  invFun e k := e k.2 k.1
  left_inv _ := rfl
  right_inv _ := rfl

def swapElim_3 {sc : UltrafilterTendstoAtTopRepData} {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {N : ℕ} {Q : (σ ⊕ σ) × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (J : ∀ k : (σ ⊕ σ) × Fin N, w.AtTopMeasureCondition sc (Q k) (Sum.elim p₂ p₁ k.1)) (i : Fin N) :
    ∀ s : σ ⊕ σ, w.AtTopMeasureCondition sc (Q (s.swap, i)) (Sum.elim p₁ p₂ s)
  | Sum.inl α => J (Sum.inr α, i)
  | Sum.inr α => J (Sum.inl α, i)

theorem rationalPointFamBox_2 {S S₁ realInProof_39 : ℝ} (hr : ElimBoundHRData S S₁ realInProof_39) {y : FamImpl w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {R D o ν : ℝ} {N : ℕ} (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o)
    (hν : submoduleInProof_46 y ≤ ν) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    RationalPointInProof (famBox_9 N y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁) (N * D + S₁ ^ 5 * Real.log S)
      (Real.sqrt N * o + 1 / S₁) :=
  rationalPointComapSubmodule _ (rationalPointGtSqrt hr hR hN₁ hD h hν hN h1)

theorem famBox_12 {y : FamImpl w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} {S Λ e : ℝ} (N : ℕ)
    (h : distLeAdd y S Λ e) : distLeAdd (famBox_9 N y) S (N * Λ) (N * e) := by
  exact comapSubmodule_4 _ (ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3.famProductSubmodules fun _ => h)

theorem distLeSqrt_6 {y : FamImpl w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} (F₁ : σ → FamImpl w (ZMod q))
    (F₂ : σ → FamImpl w (ZMod q₂)) {e : ℝ} (N : ℕ) (h : CondSuccCondition y (FamImpl.box (FamImpl.productSubmodules F₁) (FamImpl.productSubmodules F₂)) e) :
    CondSuccCondition (famBox_9 N y) (FamImpl.productSubmodules (famZMod_20 F₁ F₂ N)) (Real.sqrt N * e) := by
  intro X hX
  have h2 := CondSuccCondition.comapSubmodule (FamilyOperations.uniqueApplySymmApply (zModElim_3 σ q q₂ N)) (famProductSubmodules_5 fun _ : Fin N => h) X hX
  have key : (comapSubmodule (zModElim_3 σ q q₂ N) (FamilyOperations.uniqueApplySymmApply _)
      (FamImpl.productSubmodules fun _ : Fin N => FamImpl.box (FamImpl.productSubmodules F₁) (FamImpl.productSubmodules F₂))).Y X = (FamImpl.productSubmodules (famZMod_20 F₁ F₂ N)).Y X := by
    rw [famIdentity_29 (famZMod_20 F₁ F₂ N) X hX]
    show boxSum Finset.univ (fun i => (FamImpl.box (FamImpl.productSubmodules F₁) (FamImpl.productSubmodules F₂)).Y fun o => zModElim_3 σ q q₂ N (X o) i) =
      boxSum Finset.univ (fun i => (FamImpl.productSubmodules fun s : σ ⊕ σ => famZMod_20 F₁ F₂ N (s.swap, i)).Y
        fun o s => X o (s.swap, i))
    congr 1
    funext i
    have hZImpl : IsUniformLocal fun o => zModElim_4 σ q q₂ N (X o) i :=
      ((iffCardSubmoduleIndep (E := fun i o => zModElim_4 σ q q₂ N (X o) i)).mp
        (FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (zModElim_4 σ q q₂ N)) X hX)).1 i
    have e0 := ArtinLSeries.MeanFixTheory.comapSubmoduleGtRec (q := fun _ : σ => q) (q' := fun _ : σ => q₂) F₁ F₂ _ hZImpl
    calc (FamImpl.box (FamImpl.productSubmodules F₁) (FamImpl.productSubmodules F₂)).Y (fun o => zModElim_3 σ q q₂ N (X o) i)
        = (FamImpl.productSubmodules fun s => Sum.rec (motive := fun s => FamImpl w (ZMod (Sum.elim (fun _ : σ => q)
            (fun _ : σ => q₂) s))) F₁ F₂ s).Y (fun o => zModElim_4 σ q q₂ N (X o) i) := dist_le_zero.mp e0
      _ = _ := by
        show boxSum Finset.univ _ = boxSum Finset.univ _
        congr 1
        funext s
        cases s <;> rfl
  rw [← key]
  exact h2

theorem elimGt_32 {sc : UltrafilterTendstoAtTopRepData} {y : FamImpl w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} (N : ℕ)
    (h : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (Sum.elim p₁ p₂)
      (comapSubmodule (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (ResidueGeometry.uniqueApplySymmApply _) y) lo U δ) :
    ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun k : (σ ⊕ σ) × Fin N => Sum.elim p₂ p₁ k.1) (famBox_9 N y) lo U δ := by
  intro Q _ hQq hlo J
  have hi := fun i : Fin N => h (fun s => Q (s.swap, i)) (fun s => by
      cases s with
      | inl α => exact hQq (Sum.inr α, i)
      | inr α => exact hQq (Sum.inl α, i))
    (fun s => hlo _) (swapElim_3 J i)
  have h2 := actGt_12 (Nat.cast_nonneg _) hi
  have h3 := actGt h2 (FamilyOperations.uniqueApplySymmApply (zModElim_4 σ q q₂ N))
  have h4 := actGt_3 h3 (swapInProof_2 (Γ := fun k => ZMod (Q k)))
  have hfam : (fun i : Fin N => FamImpl.productSubmodules fun s : σ ⊕ σ => (J (s.swap, i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) =
      fun i => FamImpl.productSubmodules fun s => (swapElim_3 J i s).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    funext i
    exact congrArg FamImpl.productSubmodules (funext fun s => by cases s <;> rfl)
  have h5 := actInProof_29 (finiteIndexInProof := FamImpl.productSubmodules fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) (y' := famBox_9 N y) h4
    (fun A hA => by
      rw [famIdentity_29 _ A hA]
      exact congrArg (fun G : ∀ i : Fin N, FamImpl w (∀ s : σ ⊕ σ, ZMod (Q (s.swap, i))) =>
        (FamImpl.productSubmodules G).Y fun o i s => A o (s.swap, i)) hfam)
    (fun _ _ => rfl)
  have hcard : ((Fintype.card ((σ ⊕ σ) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ ⊕ σ) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine actInProof_31 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩ <;> rfl

theorem ofApplyZMod {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {q₃ : ℕ} [NeZero q₃] {b : σ → MatrixInProof} {c : ℝ≥0} {δ₁ : ℝ}
    {y : FamImpl w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    (hU : ∀ ζ : ∀ α, NeZeroFamZModCellData w sc q₃ ((b α).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le boxInProof_17 y (FamImpl.smul c (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (δ₁ * Real.sqrt (Fintype.card σ))) (N : ℕ) :
    ∀ ζ : ∀ k : σ × Fin N, NeZeroFamZModCellData w sc q₃ ((b k.1).of_applyInProof h η), (∀ k, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ k)) →
      Le (zMod_50 (elimAlgebraMap_2 (σ₀ := σ) (boxInProof σ q₃ N))) (famBox_9 N y) (FamImpl.smul c (FamImpl.productSubmodules fun k => (ζ k).toFamImpl))
        (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  intro ζ hG
  have hi := fun i : Fin N => hU (fun α => ζ (α, i)) fun α => hG (α, i)
  have h2 := actGt_12 (Nat.cast_nonneg _) hi
  have h3 := actGt h2 (FamilyOperations.uniqueApplySymmApply (boxInProof_28 σ q₃ N))
  have h4 := actGt_3 h3 (zModElim_3 σ q q₂ N)
  have h5 := actInProof_29 (finiteIndexInProof := famBox_9 N y) (y' := FamImpl.smul c (FamImpl.productSubmodules fun k => (ζ k).toFamImpl)) h4
    (fun _ _ => rfl)
    (fun D hD => by
      show c • (FamImpl.productSubmodules fun k => (ζ k).toFamImpl).Y D =
        boxSum Finset.univ fun i => c • (FamImpl.productSubmodules fun α => (ζ (α, i)).toFamImpl).Y fun o => boxInProof_28 σ q₃ N (D o) i
      rw [famIdentity_28 _ D hD]
      show c • boxSum Finset.univ (fun i => (FamImpl.productSubmodules fun α => (ζ (α, i)).toFamImpl).Y fun o α => D o (α, i)) = _
      rw [ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity_3]
      rfl)
  have hcard : ((Fintype.card (σ × Fin N) : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine actInProof_31 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩
  · exact congrArg (fun t => a (Sum.inl α, i) + t)
      (Int.cast_natCast (R := ZMod (elimInProof_64 σ q q₂ (Sum.inl α, i).1)) (x (α, i)).val).symm
  · exact (add_zero (a (Sum.inr α, i))).symm.trans
      (congrArg (fun t => a (Sum.inr α, i) + t) (Int.cast_zero (R := ZMod (elimInProof_64 σ q q₂ (Sum.inr α, i).1))).symm)

end ArtinLSeries.RampProfiles.NEqSqrtTheory

