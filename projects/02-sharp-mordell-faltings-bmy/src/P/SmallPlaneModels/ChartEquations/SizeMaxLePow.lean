module
public import P.SmallPlaneModels.SectionLatticeNorms.SizeMaxEqSum
public import P.SmallPlaneModels.ChartEquations.SizeLePow2
public import P.SmallPlaneModels.ChartEquations.DegreeLtDegreeCoeffConditionLaData
public import P.SmallPlaneModels.ChartEquations.LaK
import all P.SmallPlaneModels.ChartEquations.LaK

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace BaseRedAlgebraMapOnFunData

variable {g d c : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K}
  {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem sizeCondition_5 (hG : ValuationCondition G) (hc : c ≤ G^[i] b) {n k l : ℕ} (hn : n ≤ G^[i] b)
    (existsDenCast : k + l ≤ n) : SizeCondition_2 X.F J e n (G^[i + 3] b)
      (arithmeticInProof_11 e la 1 ^ k * arithmeticInProof_11 e la 2 ^ l * arithmeticInProof_11 e la 0 ^ (n - k - l)) := by
  have hlinImpl : ∀ j : Fin 3, SizeCondition_2 X.F J e 1 c (arithmeticInProof_11 e la j) := fun j =>
    SizeCondition_2.evalLtTaylor (l := fun a => (la j a : ℕ)) fun a => Nat.lt_succ_iff.mp (la j a).isLt
  have h := (((hlinImpl 1).pow k).mul ((hlinImpl 2).pow l)).mul ((hlinImpl 0).pow (n - k - l))
  rw [show k + l + (n - k - l) = n by omega] at h
  refine h.mono ?_
  have h1 : k * c ≤ G^[i + 1] b := hG.mulLeMax ((show k ≤ n by omega).trans hn) hc
  have h2 : l * c ≤ G^[i + 1] b := hG.mulLeMax ((show l ≤ n by omega).trans hn) hc
  have h3 : (n - k - l) * c ≤ G^[i + 1] b := hG.mulLeMax ((show n - k - l ≤ n by omega).trans hn) hc
  exact hG.add_memInProof (hG.add_memInProof h1 h2) (hG.up h3 (by omega))

theorem sizeCondition_3 (hG : ValuationCondition G) (hc : c ≤ G^[i] b) {n : ℕ} (hn : n ≤ G^[i] b) {q : X.F[X][Y]}
    (hq : (sizeMax X.F J).finsuppEqAdd.size q ≤ G^[i] b) :
    SizeCondition_2 X.F J e n (G^[i + 10] b) (rangeNatDegree_3 n q (arithmeticInProof_11 e la 0) (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2)) := by
  unfold rangeNatDegree_3
  have htermImpl : ∀ l ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1 - l),
      SizeCondition_2 X.F J e n (G^[i + 4] b) (algebraMap X.F X.K ((q.coeff l).coeff k) * arithmeticInProof_11 e la 1 ^ k *
        arithmeticInProof_11 e la 2 ^ l * arithmeticInProof_11 e la 0 ^ (n - k - l)) := by
    intro l hl k hk
    rw [Finset.mem_range] at hl hk
    have hm := sizeCondition_5 (X := X) (J := J) (e := e) (la := la) hG hc hn (show k + l ≤ n by omega)
    have hcf : (sizeMax X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 3] b :=
      hG.up ((sizeMax X.F J).aevalIdentityLeMax hG ((sizeMax X.F J).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hq l) k) (by omega)
    have h := (hm.smul hcf).mono (hG.add_memInProof (i := i + 3) le_rfl le_rfl)
    convert h using 1
    rw [Algebra.smul_def]
    ring
  have hinner : ∀ l ∈ Finset.range (n + 1), SizeCondition_2 X.F J e n (G^[i + 6] b)
      (∑ k ∈ Finset.range (n + 1 - l), algebraMap X.F X.K ((q.coeff l).coeff k) * arithmeticInProof_11 e la 1 ^ k *
        arithmeticInProof_11 e la 2 ^ l * arithmeticInProof_11 e la 0 ^ (n - k - l)) := by
    intro l hl
    refine (SizeCondition_2.mprInProof (htermImpl l hl)).mono ?_
    rw [Finset.card_range]
    exact hG.mulLeMax (hG.up ((Nat.sub_le _ _).trans (hG.succLeCastSucc hn)) (by omega)) (hG.succLeCastSucc le_rfl)
  refine (SizeCondition_2.mprInProof hinner).mono (hG.up ?_ (show i + 8 ≤ i + 10 by omega))
  rw [Finset.card_range]
  exact hG.mulLeMax (hG.up (hG.succLeCastSucc hn) (by omega)) (hG.succLeCastSucc le_rfl)

variable (hG : ValuationCondition G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.SpanEqSubmoduleSpanReductionData J e)
  (hE : X.AlgebraMapMapRingHomCondition e la E)
include hG hg hgb hd hc he hE

theorem AlgebraMapMapRingHomCondition.sizeMaxLePow {q : X.F[X][Y]} (hq : q.degree < (8 * g - 8 : ℕ))
    (coeffCondition_101 : CoeffCondition_5 (8 * g - 8) q)
    (h : SizeCondition_2 X.F J e (8 * g - 8) (G^[i] b)
      (rangeNatDegree_3 (8 * g - 8) q (arithmeticInProof_11 e la 0) (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2))) :
    (sizeMax X.F J).finsuppEqAdd.size q ≤ G^[i + 20] b := by
  classical
  have hs0 : arithmeticInProof_11 e la 0 ≠ 0 := hE.lamNeZero.1
  have hnl : 8 * g - 8 ≤ G^[i + 3] b :=
    hG.coordLeWithZero (hG.mulLeMax (hG.subalgebraBound (by norm_num)) (hG.up hgb (by omega)))
  have hfam : Nat.card (Fin (corollariesLogCotangent g d)) ≤ G^[i + 6] b :=
    hG.cardLePow_4 (hG.up (hG.mulLeMax (hG.up (hG.succLeCastSucc hd) (show i + 1 ≤ i + 3 by omega))
      (hG.mulLeMax (hG.subalgebraBound (by norm_num)) (hG.up (hG.coordLeWithZero hgb) (by omega)))) (by omega))
  have hcard : Nat.card (CardZModCondition (8 * g - 8)) ≤ G^[i + 6] b :=
    hG.cardLePow_19 _ (hG.up (hG.cardBound_20 (hG.cardLePow_4 (hG.succLeCastSucc hnl))
      (hG.cardLePow_4 (hG.up hnl (by omega)))) (by omega))
  have hmono : ∀ p : CardZModCondition (8 * g - 8), SizeCondition_2 X.F J e (8 * g - 8) (G^[i + 6] b)
      (arithmeticInProof_11 e la 1 ^ (p.1.1 : ℕ) * arithmeticInProof_11 e la 2 ^ (p.1.2 : ℕ) *
        arithmeticInProof_11 e la 0 ^ (8 * g - 8 - p.1.1 - p.1.2)) := fun p =>
    (sizeCondition_5 hG (hG.up hc (show i ≤ i + 3 by omega)) hnl p.2).mono (hG.up le_rfl (by omega))
  have hmem := submoduleMembership_95 q (coeff_eq_zero_of_degree_lt hq) (arithmeticInProof_11 e la)
  obtain ⟨cf, hcf, hsum⟩ := AbelianVarietyCondition.sizeMaxEqSum hG he.reductionInProof_2 hfam (hG.up hnl (by omega)) hcard hmono
    (h.mono (hG.up le_rfl (by omega))) hmem
  have hkeyImpl := aevalAevalEqSum cf (arithmeticInProof_11 e la) hs0
  have hq' := coeffCondition_101.aevalIdentity_66 hs0 (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2)
  have heq : q = arithmeticInProof_185 cf := by
    rw [← sub_eq_zero]
    refine hE.fieldIdentity_2.uEqZero ?_ ?_
    · rw [hE.natDegreeEqDegree hg]
      exact (degree_sub_le _ _).trans_lt (max_lt hq (degreeLtN cf))
    · rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ (pow_ne_zero (8 * g - 8) hs0) ?_
      simp only [arithmeticInProof_6, arithmeticInProof_10] at hkeyImpl ⊢
      rw [hkeyImpl, ← hsum, hq']
  have hcoefImpl : ∀ k l, (sizeMax X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 17] b := by
    intro k l
    rw [heq, arithmeticInProof_185, finsetSum_coeff, finsetSum_coeff]
    refine (sizeMax X.F J).infinitePlaceLeLogHeight hG (hG.univLePow (hG.up hcard (by omega))) fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hG.up (hcf p) (by omega)
      · exact (sizeMax X.F J).sizeLePow hG
    · rw [coeff_zero]
      exact (sizeMax X.F J).sizeLePow hG
  exact hG.up ((sizeMax X.F J).sizeLePow_38 hG coeffCondition_101 (hG.up hnl (by omega)) hcoefImpl) (by omega)

end BaseRedAlgebraMapOnFunData

end Arithmetic.CurveReduction
