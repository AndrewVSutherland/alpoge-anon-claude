import P.MilnorWoodMethod.HolomorphicFormNorms.Derivation
import P.MilnorWoodMethod.HolomorphicFormNorms.MvPolynomialNeBijOn

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space)

variable {B Y : Type} [TopologicalSpace Y] {n : ℕ}

def subalgebraInProof_187 (l : TopologicalSpaceMvPolynomial) {U : SpaceMvPolynomialIsCoveringMapOnData Y n} (hU : U.MvPolynomialEvalCondition) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | U.MvPolynomialEvalCondition_3 f}
  mul_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).2
  add_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).1
  algebraMap_mem' c := (l n Y U hU).2.2.1 _ _ ((l n Y U hU).1 (MvPolynomial.C c)) fun _ _ => MvPolynomial.eval_C c

theorem evalGt_36 {T : SpaceMvPolynomialIsCoveringMapOnData Y n} {S : Subalgebra ℂ (B → ℂ)} {q : Y → B} {t : Y → ℂ}
    (hS : ∀ f ∈ S, T.OpensDifferentiableAtToMulData fun z => f (q z)) (ht : T.OpensDifferentiableAtToMulData t) (Q : S[X]) :
    T.OpensDifferentiableAtToMulData fun z => Q.eval₂ (derivationInProof_2 S (q z)) (t z) := fun O σ hσ => by
  simp only [eval₂_eq_sum_range, Function.comp_def]
  exact DifferentiableOn.fun_sum fun i _ => (hS _ (Q.coeff i).2 O σ hσ).mul ((ht O σ hσ).pow i)

theorem submoduleSubalgebra_3 : ModelConditionCondition_61 := by
  intro l e isHomogeneousIdentity du finrankEqSubmodule fb submoduleInProof_2 g B _ U C G hg hU hC hc
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, E, Q, N, hu, H⟩ := latticeLeSubmodule e isHomogeneousIdentity du hg (subalgebraInProof_187 l.detIdentityZeroLeOne hU)
    (fun x => ⟨(hC x).1, (hC x).2.1, (hC x).2.2.1⟩) hc
  choose φ f a D hplImpl ha hE H using H
  have hsum : ∀ x t, ∑ i : Fin (E.natDegree + 1), (E.coeff i).1 x * t ^ (i : ℕ) = E.eval₂ (derivationInProof_2 _ x) t := fun x t => by
    rw [eval₂_eq_sum_range, Finset.sum_range]
    rfl
  obtain ⟨T, hT, hp, hY, hB, hNeInProof, mvPowerSeriesPderiv⟩ := submoduleInProof_2 _ _ E.natDegree B U u (fun i => (E.coeff i).1) hk hU hu
    (fun i => (E.coeff i).2) fun x _ => ⟨by
      obtain ⟨t, ht⟩ := hE x
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x t ▸ ht)
      exact ⟨i, left_ne_zero_of_mul hi⟩, fun t ht => (H x t (hsum x t ▸ ht)).1⟩
  replace H := fun (z : B × ℂ × ℂ) (hz : z ∈ T.Ω) => H z.1 z.2.1 (hsum z.1 z.2.1 ▸ hNeInProof z hz)
  have ht : T.OpensDifferentiableAtToMulData fun z => z.2.1 := by simpa [hp] using ((l.detIdentityZeroLeOne 2 _ T hT.2.1).1 (MvPolynomial.X 1)).1
  have hQ := evalGt_36 (S := subalgebraInProof_187 l.detIdentityZeroLeOne hU) (fun f hf => hB f hf.1) ht
  let h (i : Fin g) (z : B × ℂ × ℂ) : ℂ :=
    (∑ j, (N i j).eval₂ (derivationInProof_2 _ z.1) z.2.1 * z.2.2 ^ (j : ℕ)) / (Q i).eval₂ (derivationInProof_2 _ z.1) z.2.1
  have hh : ∀ i, T.OpensDifferentiableAtToMulData (h i) := fun i O σ hσ =>
    (DifferentiableOn.fun_sum fun j _ => (hQ (N i j) O σ hσ).mul ((hY.1 O σ hσ).pow j)).mul
      ((hQ (Q i) O σ hσ).inv fun ξ hξ => ((H _ (hσ.2.2 ξ hξ).1).2 i).1)
  refine ⟨T, h, hT, hh, fun x hx M hM => ?_⟩
  have hF := ((finrankEqSubmodule 0 B _ U T Prod.fst hT).2.2 x hx).1
  obtain ⟨w, hw, hbij⟩ := mvPolynomialNeBijOn e.leadingInProof_2 e.submoduleField_2 (e.arithmeticCondition_3.1 g _ (hC x).1) hk (hplImpl x).1
    (hplImpl x).2.1 (hC x).2.2.2 hx (hplImpl x).2.2.1 hp mvPowerSeriesPderiv fun z hz => (H z hz).1
  refine fb g _ (C x) (φ x) (f x) (a x) (D x) M _ _ w h (hC x).1 (hC x).2.2.2 hk (hplImpl x).1 (hplImpl x).2.1 (ha x) hM hF hbij
    ((l.detIdentityZeroLeOne 1 _ _ hF).2.2.1 _ _ (hT.sliceIdentitySliceInclusion l.slice hx hY) fun z hz => (hw z hz).2.symm)
    fun i => ⟨hT.sliceIdentity_3 l.slice hx (hh i), fun z hz => ?_⟩
  obtain rfl : z.1 = x := hz.2
  have hz' : (mvPolynomialAeval_12 U T Prod.fst z.1).p z 0 = z.2.1 := by simp [mvPolynomialAeval_12, hp]
  rw [hz', ← ((H z hz.1).2 i).2 (w z) (hw z hz).1, (hw z hz).2]

end Arithmetic.MilnorWood.FormsL2Norm
