module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial

namespace MvPolynomialSpecialisesCondition

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def mvPolynomialInProof_210 (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem aevalEqMatrix_11 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (mvPolynomialInProof_210 T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [mvPolynomialInProof_210, AlgHom.map_det]
  rfl

theorem sumIdentity_633 {F : Type} [Field F] (v a : ι → F) (hvImpl : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [hvImpl _ (Subtype.prop _)]

theorem aevalIff_91 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (mvPolynomialInProof_210 T ρ) ≠ 0 := by
  rw [aevalEqMatrix_11]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h hdetImpl
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvImpl := h v hvT fun i hi => by
      rw [sumIdentity_633 T v _ hvT]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun hvImpl l.1
    simpa [v, l.2] using this
  · intro hdetImpl v hvT hvImpl
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := hvImpl i.1 i.2
      rw [sumIdentity_633 T v _ hvT] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hu
    funext l
    by_cases hl : l ∈ T
    · exact hvT l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end MvPolynomialSpecialisesCondition

open MvPolynomialSpecialisesCondition in
theorem aevalIff_11 : MvPolynomialSpecialisesCondition := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (aevalIff_91 T ρ w).mpr fun h => ?_⟩
  exact (aevalIff_91 T ρ x).mp hx.2 (hwx _ h)

end Arithmetic.V.EffectiveForm.Field
