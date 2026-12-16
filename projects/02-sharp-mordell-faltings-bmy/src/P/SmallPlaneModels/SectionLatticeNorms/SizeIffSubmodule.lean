module
public import P.SmallPlaneModels.SectionLatticeNorms.SizeMaxEqV
import all P.SmallPlaneModels.SectionLatticeNorms.SubringEqSubmodule

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem sizeIffSubmodule {A : Matrix m n F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (sizeMax F J).size (A k l) ≤ G^[i] b) :
    ∃ z : n → n → F, (∀ a l, (sizeMax F J).size (z a l) ≤ G^[i + 7] b) ∧
      ∀ c, A *ᵥ c = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  classical
  obtain ⟨t, hli, hcol⟩ := colIdentity_8 A
  set B := A.submatrix id ((↑) : t → n)
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hB : ∀ k l, (sizeMax F J).size (B k l) ≤ G^[i] b := fun k l => hA k l
  choose y hy using hcol
  have finsuppSingle_53 : ∀ a l, (sizeMax F J).size (y a l) ≤ G^[i + 5] b := fun a l =>
    sizeMaxLePow_5 hG ht hB (fun k => hA k a) hli (hy a) l
  refine ⟨fun a => Pi.single a 1 - isLe t (y a), fun a l => ?_, fun x => ?_⟩
  · have h1 : (sizeMax F J).size ((Pi.single a (1 : F) : n → F) l) ≤ G^[i + 5] b := by
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
    have h2 : (sizeMax F J).size (isLe t (y a) l) ≤ G^[i + 5] b := by
      by_cases hl : l ∈ t
      · simpa [isLe, hl] using finsuppSingle_53 a ⟨l, hl⟩
      · simp [isLe, hl]
    exact hG.up ((sizeMax F J).coordLeWithZero hG h1 h2) (by omega)
  constructor
  · intro hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr hli (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, colIdentity_6 A]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • isLe t (y a) = 0 := by
      funext k
      by_cases hk : k ∈ t
      · simpa [isLe, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [isLe, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - isLe t (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    have hle : Submodule.span F (Set.range fun a => (Pi.single a 1 - isLe t (y a) : n → F)) ≤
        LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [Matrix.mulVec_sub, submatrixInProof_5, hy, B]
    simpa using hle hx

end Arithmetic.CurveReduction
