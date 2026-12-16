module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLePow3
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.ValueNeZero

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : ValuationCondition G)
  {i b : ℕ}
include hG

theorem TranscendentalTranscendentalMonic.sizeMaxLePow_3 {x y : K} {E N : F[X][Y]} (h : TranscendentalTranscendentalMonic x y E)
    (hE : (sizeMax F J).finsuppEqAdd.size E ≤ G^[i] b) (hN : N.degree < E.natDegree)
    (hu : SizeMaxSizeCondition F J x y (G^[i] b) (aevalAeval x y N)) :
    (sizeMax F J).finsuppEqAdd.size N ≤ G^[i + 60] b := by
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, hPQ⟩ := hu
  have := h.instFiniteDimensionalFractionRing
  have rEPred_3 : E.natDegree ≤ G^[i] b := (sizeMax F J).starRingEndEqPadicAlgCl.minpolyBound hG hE
  have hNatDegreeEqLeAntisymm : Q.natDegree ≤ G^[i] b := (sizeMax F J).starRingEndEqPadicAlgCl.minpolyBound hG hQ
  obtain ⟨u, v, -, -, huv, -, hvImpl⟩ := (sizeMax F J).starRingEndEqPadicAlgCl.degreeEqResultant hG hE hQ rEPred_3 hNatDegreeEqLeAntisymm le_rfl le_rfl
    (Or.inl h.natDegreePos.ne')
  have hr0 : resultant E Q E.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have hn := h.aevalEqNorm Q le_rfl
    rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact hAevalGtElim hn
  have key : N * C (resultant E Q E.natDegree Q.natDegree) = (P * v) %ₘ E := by
    refine sub_eq_zero.1 (h.uEqZero ?_ ?_)
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C hr0]
        exact hN
      · exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    · have hE0 := h.aeval_eq_zero
      have hB := congrArg (aevalAeval x y) huv
      have hmodImpl := congrArg (aevalAeval x y) (modByMonic_add_div (P * v) E)
      simp only [map_add, map_mul, map_sub, hE0, zero_mul, add_zero, zero_add] at hB hmodImpl ⊢
      linear_combination (-(aevalAeval x y N)) * hB + (aevalAeval x y v) * hPQ - hmodImpl
  have hPv : (sizeMax F J).finsuppEqAdd.size (P * v) ≤ G^[i + 10] b :=
    (sizeMax F J).finsuppEqAdd.mulLeMax hG (hG.up hP (by omega)) hvImpl
  have hmodImpl : (sizeMax F J).finsuppEqAdd.size ((P * v) %ₘ E) ≤ G^[i + 18] b :=
    (sizeMax F J).starRingEndEqPadicAlgCl.sizeLePow_7 hG hPv (hG.up hE (by omega))
  have hres : (sizeMax F J).starRingEndEqPadicAlgCl.size (resultant E Q E.natDegree Q.natDegree) ≤ G^[i + 5] b :=
    (sizeMax F J).starRingEndEqPadicAlgCl.sizeLePow_17 hG hE hQ rEPred_3 hNatDegreeEqLeAntisymm
  have hcoefImpl : ∀ j, (sizeMax F J).starRingEndEqPadicAlgCl.size (N.coeff j) ≤ G^[i + 35] b := fun j => by
    have hc := (sizeMax F J).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hmodImpl j
    have hj : N.coeff j * resultant E Q E.natDegree Q.natDegree = ((P * v) %ₘ E).coeff j := by
      rw [← key, coeff_mul_C]
    exact sizeMaxLePow_2 hG hr0 hj hc (hG.up hres (by omega))
  have hNdImpl : N.natDegree ≤ G^[i + 35] b :=
    hG.up ((natDegree_le_of_degree_le hN.le).trans rEPred_3) (by omega)
  exact hG.up ((sizeMax F J).starRingEndEqPadicAlgCl.sizeLePow_11 hG hNdImpl hcoefImpl) (by omega)

end Arithmetic.CurveReduction
