module
public import P.SmallPlaneModels.SectionLatticeNorms.SizeSizeZero
public import P.SmallPlaneModels.SectionLatticeNorms.InjectiveNeZero
import all P.SmallPlaneModels.SectionLatticeNorms.SubringEqSubmodule

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem sizeMaxLePow_5 {A : Matrix m n F} {v : m → F} {c : n → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (sizeMax F J).size (A k l) ≤ G^[i] b) (hvImpl : ∀ k, (sizeMax F J).size (v k) ≤ G^[i] b)
    (hli : LinearIndependent F A.col) (h : A *ᵥ c = v) (l : n) : (sizeMax F J).size (c l) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := injectiveNeZero A hli
  have hM : ∀ k l, (sizeMax F J).size ((A.submatrix I id) k l) ≤ G^[i] b := fun k l => hA (I k) l
  have hMc : A.submatrix I id *ᵥ c = v ∘ I := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congr_fun h (I k)
  have hcrImpl : (A.submatrix I id).cramer (v ∘ I) = (A.submatrix I id).det • c := by
    rw [← hMc, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hclImpl : c l = (A.submatrix I id).cramer (v ∘ I) l / (A.submatrix I id).det := by
    rw [hcrImpl, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h₁ := (sizeMax F J).sizeLePow_24 hG hn hM (fun k => hvImpl (I k)) l
  have h₂ := (sizeMax F J).valuationBound_19 hG hn hM
  rw [hclImpl]
  exact hG.up ((sizeMaxBound _ _).trans (hG.add_memInProof h₁ h₂)) (by omega)

theorem sizeMaxEqV {A : Matrix m n F} {v : m → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (sizeMax F J).size (A k l) ≤ G^[i] b) (hvImpl : ∀ k, (sizeMax F J).size (v k) ≤ G^[i] b)
    (h : ∃ c, A *ᵥ c = v) : ∃ c : n → F, (∀ l, (sizeMax F J).size (c l) ≤ G^[i + 5] b) ∧ A *ᵥ c = v := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨t, hli, hcols⟩ := colIdentity_8 A
  obtain ⟨y, hy⟩ := bIdentity_25 hcols hc₀
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hy' := sizeMaxLePow_5 hG ht (fun k l => hA k l) hvImpl hli hy
  refine ⟨isLe t y, fun l => ?_, by rw [submatrixInProof_5, hy]⟩
  by_cases hl : l ∈ t
  · simpa [isLe, hl] using hy' ⟨l, hl⟩
  · simp only [isLe, hl, dite_false]
    exact (sizeMax F J).sizeLePow hG (i := i + 5) (b := b)

end Arithmetic.CurveReduction
