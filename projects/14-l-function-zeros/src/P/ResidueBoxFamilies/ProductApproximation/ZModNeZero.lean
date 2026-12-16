module

public import P.ResidueBoxFamilies.ProductApproximation.FamZMod3
public import P.ResidueBoxFamilies.ProductApproximation.FamZMod2
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.IsAlgebraicCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def univFilter_16 (σ₁ σ₀ : Type) [Fintype σ₁] [Fintype σ₀] : Finset (σ₁ ⊕ σ₀) :=
  Finset.univ.filter fun α => α.isRight

def elimInl_5 (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) : σ₁ ⊕ σ₀ → ℕ := Sum.elim (fun i => q (Sum.inl i)) q'

instance instNeZeroElimInl {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (α : σ₁ ⊕ σ₀) : NeZero (elimInl_5 q q' α) := by
  cases α <;> simp only [elimInl_5, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

variable (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ)

def zModUnivFilter (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) :
    ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') k)
  | (Sum.inl i, l) => ((p.1 (i, l)).val : ZMod _)
  | (Sum.inr i, l) => ((p.2 (i, l)).val : ZMod _)

variable [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

private theorem zModEqX_5 {m n : ℕ} [NeZero m] (h : m = n) (x : ZMod m) :
    (((x.val : ZMod n)).val : ZMod m) = x := by
  subst h
  simp

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem artinLSeriesEqInl (i : σ₁) (l : Fin N) :
    isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [isClosedLe, univFilter_16]

omit [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] in
private theorem univFilterIdentity_8 (i : σ₀) (l : Fin N) :
    isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') (Sum.inr i, l) = q' i := by
  simp [isClosedLe, univFilter_16, elimInl_5]

private def zModInl_6 (b : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') k)) :
    (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1)) :=
  (fun k => ((b (Sum.inl k.1, k.2)).val : ZMod _), fun k => ((b (Sum.inr k.1, k.2)).val : ZMod _))

private def zModInl_4 :
    ((∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) ≃
      ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (isClosedLe N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') k) where
  toFun := zModUnivFilter N q q'
  invFun := zModInl_6 N q q'
  left_inv p := Prod.ext (funext fun k => zModEqX_5 (artinLSeriesEqInl N q q' k.1 k.2).symm (p.1 k))
    (funext fun k => zModEqX_5 (univFilterIdentity_8 N q q' k.1 k.2).symm (p.2 k))
  right_inv b := by
    funext k
    rcases k with ⟨i | i, l⟩
    · exact zModEqX_5 (artinLSeriesEqInl N q q' i l) (b (Sum.inl i, l))
    · exact zModEqX_5 (univFilterIdentity_8 N q q' i l) (b (Sum.inr i, l))

theorem submoduleCondition_20 : SubmoduleCondition_3 (zModUnivFilter N q q') :=
  ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (zModInl_4 N q q')

def famZMod_12 {w : PairMemDomUpperData} (submoduleInProof_35 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (submoduleInProof_35 α)]
    (y : FamImpl w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    FamImpl w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) :=
  push (comapSubmodule (zModUnivFilter N q q') (submoduleCondition_20 N q q')
    (famZMod_13 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 y ρ))

variable {N}

def elimAlgebraMap_2 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ) : Δ → (σ₁ ⊕ σ₀) × Fin N → ℤ
  | d, (Sum.inl i, l) => t d (i, l)
  | _, (Sum.inr _, _) => 0

def zMod_65 {Q : σ₁ × Fin N → ℕ} {P : (σ₁ ⊕ σ₀) × Fin N → ℕ} (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) :
    ∀ k, ZMod (Q k) :=
  fun k => B k + ((X (Sum.inl k.1, k.2)).val : ZMod (Q k))

end ArtinLSeries.CutOutInWeightImpl.IsAlgebraicCondition
