import P.ArithmeticVariants.GrowthSteps.MvPolynomialAlgebraicIndependent
import P.ArithmeticVariants.GrowthSteps.DomainGtForm

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.FinsetProdPowSubTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace SubringAlgebraMapCondition_2

theorem derivationEqAeval_9 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : derivationInProof_2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [derivationInProof_2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [derivationInProof_2, subst] at hp ⊢ <;> rw [hp]

end SubringAlgebraMapCondition_2

open SubringAlgebraMapCondition_2 in
theorem hzeroDerivation_2 : SubringAlgebraMapCondition_2 := by
  intro F γ ι K _ _ _ _ _ A φ c isAdicCompleteIdeal_2 hCNotMemAdjoin hφc T ρ xA x sumSubtypeAddSumSubtype_2 hzeroImpl hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => derivationInProof_2 isAdicCompleteIdeal_2 xA (pderiv (.inr l.1) (ρ i.1))
  have hvalImpl : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = derivationInProof_2 (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [derivationEqAeval_9, pderivIdentity_5]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hvalImpl, wittVectorEqDerivation]
    have e1 : (A.subtype ∘ isAdicCompleteIdeal_2) = algebraMap F K ∘ c := funext hCNotMemAdjoin
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hvalImpl, wittVectorEqDerivation]
    have e1 : (φ ∘ isAdicCompleteIdeal_2) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext sumSubtypeAddSumSubtype_2
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have hFieldEqPow : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a hvT
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hvT i i.2, zero_mul]), zero_add]
  have hdetImpl : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvImpl, hJvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hv0Impl := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun hJvImpl ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply hvImpl; funext l
    simpa [dite_eq_right l.2] using congrFun hv0Impl l.1
  have hMapMatrixNeMatrix : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply hdetImpl; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨hzeroImpl, fun v hvT hvImpl => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hMapMatrixNeMatrix (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := hvImpl i.1 i.2
    rw [hFieldEqPow v _ hvT] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact hvT l hl
  · exact congrFun hw ⟨l, hl⟩

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
