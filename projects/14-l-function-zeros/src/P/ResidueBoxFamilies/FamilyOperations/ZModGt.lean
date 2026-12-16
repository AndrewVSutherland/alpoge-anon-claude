module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem famIdentity_27 {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, FamImpl w (ZMod (Q s)))
    (X : MixedSampleSpace → ∀ s, ZMod (Q s)) (hX : IsUniformLocal X) :
    (FamImpl.box (FamImpl.productSubmodules fun i => F (Sum.inl i)) (FamImpl.productSubmodules fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) = (FamImpl.productSubmodules F).Y X := by
  have hZ' := (iffCardSubmoduleIndep (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨matrixCondition_4 w.A.prod ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := spanIdentity_30 hK hmem
  have hL : (FamImpl.box (FamImpl.productSubmodules fun i => F (Sum.inl i)) (FamImpl.productSubmodules fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) =
      boxSum Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        boxSum Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (FamImpl.productSubmodules F).Y X = boxSum Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit]

theorem zModGt_88 {Q q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (q s)] :
    SubmoduleCondition_3 (fun z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) => zMod_2 z.1 z.2) := by
  intro c
  have e : {z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) // zMod_2 z.1 z.2 = c} ≃ (∀ s, ZMod (q s)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun s => c s - ((b s).val : ZMod (Q s)), b), by
        funext s; simp [zMod_2]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext s; simp [zMod_2]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

instance instNeZeroElim {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem zModGt_47 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)]
    (F : ∀ s, FamImpl w (ZMod (Q s))) (y : FamImpl w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) {δ : ℝ}
    (h : Le (fun (b : (∀ α, ZMod (Q (Sum.inl α))) × (∀ α, ZMod (Q (Sum.inr α))))
        (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zMod_2 b.1 d.1, zMod_2 b.2 d.2))
      (FamImpl.box (FamImpl.productSubmodules fun α => F (Sum.inl α)) (FamImpl.productSubmodules fun α => F (Sum.inr α))) y δ) :
    Le zMod_2 (FamImpl.productSubmodules F)
      (comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (ResidueGeometry.uniqueApplySymmApply _) y) δ := by
  obtain ⟨-, hle⟩ := h
  refine ⟨fun d => ?_, fun A X modInProof => ?_⟩
  · have e : (fun a : (∀ s, ZMod (Q s)) => zMod_2 a d) =
        ⇑(Equiv.addRight (fun s => ((d s).val : ZMod (Q s)))) := by
      funext a; rfl
    exact e ▸ Equiv.bijective _
  · have hU : IsUniformLocal (fun o => ((Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o),
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o))) :=
      comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.prodCongr (Equiv.sumPiEquivProdPi fun s => ZMod (Q s))
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)))) _ modInProof
    have key := hle (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o))
      (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) hU
    have hA : IsUniformLocal A := comapGt FamilyOperations.toFunInvFunMap_2 _ modInProof
    have hA' : IsUniformLocal (fun o => zMod_2 (A o) (X o)) :=
      comapGt (zModGt_88 (Q := Q) (q := Sum.elim q q')) _ modInProof
    rw [← famIdentity_27 F A hA, ← famIdentity_27 F (fun o => zMod_2 (A o) (X o)) hA']
    exact key

end ArtinLSeries.MeanFixTheory
