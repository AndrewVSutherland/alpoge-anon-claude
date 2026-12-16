module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.RationalMapPullbacks.EIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.CountEqProd
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction

namespace DegreeLeOfNatDegreeLeSumIcoEqSumTheory

open BinaryForms
open scoped Matrix

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem coeffIdentity_377 (l l' f : K[X]) {d e j : ℕ} (hf : f.natDegree ≤ d) (hj : j < e) :
    ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      (∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i))) *
        (l ^ j * l' ^ (e - 1 - j)) := by
  have e1 : ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      ∑ m ∈ Finset.range (e + d), C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m)) :=
    Fin.sum_univ_eq_sum_range (fun m => C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m))) (e + d)
  have e2 : ∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i)) =
      ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i))) (d + 1)
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (show j ≤ e + d by omega),
    Finset.sum_eq_zero (s := Finset.range j), zero_add, Finset.sum_Ico_eq_sum_range]
  · beta_reduce
    refine (Finset.sum_subset (Finset.range_mono (show d + 1 ≤ e + d - j by omega)) ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        show e + d - 1 - (j + i) = (d + 1 - 1 - i) + (e - 1 - j) by omega]
      ring
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_X_pow', if_neg (by omega), C_0, zero_mul]

theorem matrixIdentity_423 (g : Matrix (Fin 2) (Fin 2) K) {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) (e : ℕ) :
    symPowMatrix g (e + d) * polyMulMatrix q e (e + d) =
      polyMulMatrix (∑ i : Fin (d + 1), C (q.coeff i) * (rowPolynomial g 0 ^ (i : ℕ) * rowPolynomial g 1 ^ (d + 1 - 1 - i)))
        e (e + d) * symPowMatrix g e := by
  have hcols : symPowMatrix g e =
      ComapEqTruncTheory.detNeZero_2 (fun j : Fin e => rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)) e := by
    have h1 := ComapEqTruncTheory.truncEqDistBound g e e
    rwa [ComapEqTruncTheory.powerSeriesIdentity_4, ComapEqTruncTheory.oneIdentity_11, Matrix.one_mul] at h1
  rw [hcols, ComapEqTruncTheory.mulIdentity_126 _ (fun j => ComapEqTruncTheory.natDegreeLtE g j)]
  ext r j
  have hcol : (symPowMatrix g (e + d) * polyMulMatrix q e (e + d)) r j =
      (symPowMatrix g (e + d) *ᵥ ValInjValAddNatTheory.prodGt (e + d) (q * X ^ (j : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, polyMulMatrix, ValInjValAddNatTheory.prodGt]
  rw [hcol, ValInjValAddNatTheory.matrixEqProdGt_2]
  simp only [ValInjValAddNatTheory.prodGt, ComapEqTruncTheory.detNeZero_2]
  rw [coeffIdentity_377 _ _ _ hq j.2]

theorem comapSubmoduleIdentity_105 {U : ℕ → M.Sub Unit} (hU : Monotone U) {q : K[X]} (hq : q.coeff 0 ≠ 0)
    (e d : ℕ) :
    (DetFinTwoValSuccTheory.maximalIdealMembership U (e + d)).comap (polyMulMatrix q e (e + d)) = DetFinTwoValSuccTheory.maximalIdealMembership U e := by
  apply le_antisymm
  · rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction] at hx
    have hx' := ZeroFreeHalfPlane.iffUnfoldForallCongr.1 hx
    refine ZeroFreeHalfPlane.iffUnfoldForallCongr.2 ?_
    have key : ∀ n : ℕ, ∀ m : Fin e, (m : ℕ) = n → (fun _ : Unit => x m) ∈ (U m).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hm
        have hlt : (m : ℕ) < e + d := by omega
        have hout := hx' ⟨m, hlt⟩
        have hsum : (fun _ : Unit => arithmeticAction M.W (polyMulMatrix q e (e + d)) x ⟨m, hlt⟩) =
            ∑ i : Fin e, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) := by
          funext u
          rw [Finset.sum_apply]
          rfl
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hout
        have hrestImpl : ∑ i ∈ Finset.univ.erase m, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) ∈
            (U m).1 := by
          refine Submodule.sum_mem _ fun i hi => ?_
          by_cases hi' : (i : ℕ) < m
          · exact Submodule.smul_mem _ _
              (SubmoduleSystem.Sub.iffIffConst.1 (hU (le_of_lt hi')) (ih i (by omega) i rfl))
          · have hNeInProof : (i : ℕ) ≠ m := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
            rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
            exact Submodule.zero_mem _
        have hm0 : (q * X ^ (m : ℕ)).coeff m = q.coeff 0 := by
          rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
        have hdiff := Submodule.sub_mem _ hout hrestImpl
        rw [add_sub_cancel_right, hm0] at hdiff
        exact (Submodule.smul_mem_iff _ hq).1 hdiff
    exact fun m => key m m rfl
  · rw [← SubmoduleSystem.Sub.comapSubmoduleIff]
    refine DetFinTwoValSuccTheory.sumArithmeticActionLe hU fun i j hij => ?_
    show (q * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', if_neg (by omega)]

theorem comapSubmoduleIdentity_90 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (h0 : ∑ i ∈ Finset.range (d + 1), f.coeff i * (onePointMatrix g).1 ^ i * (onePointMatrix g).2 ^ (d - i) ≠ 0) (e : ℕ) :
    (DetFinTwoValSuccTheory.existsIdealMvPolynomial g U (e + d)).comap (polyMulMatrix f e (e + d)) = DetFinTwoValSuccTheory.existsIdealMvPolynomial g U e := by
  classical
  obtain ⟨y, hy⟩ := ValInjValAddNatTheory.xEqMatrix hg (ValInjValAddNatTheory.prodGt (d + 1) f)
  obtain ⟨q, hPolynomialIntegral, rfl⟩ := ValInjValAddNatTheory.degreeEqProdGt y
  have hNatDegreeStrictBound : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).1 hPolynomialIntegral N (by omega)
  have hfd : f.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_le_of_natDegree_le hf).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have hq0Impl : q.coeff 0 ≠ 0 := by
    intro hq0Impl
    apply h0
    have hL : (monomialRow (onePointMatrix g) (d + 1) *ᵥ ValInjValAddNatTheory.prodGt (d + 1) f) () =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (onePointMatrix g).1 ^ i * (onePointMatrix g).2 ^ (d - i) := by
      rw [Finset.sum_range]
      simp only [Matrix.mulVec, dotProduct, monomialRow, ValInjValAddNatTheory.prodGt, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : (g 0 0 * (onePointMatrix g).1 + g 0 1 * (onePointMatrix g).2, g 1 0 * (onePointMatrix g).1 + g 1 1 * (onePointMatrix g).2) =
        ((0 : K), g.det) := by
      simp only [onePointMatrix, Matrix.det_fin_two, Prod.mk.injEq]
      constructor <;> ring
    rw [← hL, hy, Matrix.mulVec_mulVec, BinaryForms.matrixIdentity_38, hp]
    simp only [Matrix.mulVec, dotProduct, monomialRow, ValInjValAddNatTheory.prodGt]
    rw [Fin.sum_univ_succ]
    simp [hq0Impl]
  have hfSImpl : f = ∑ i : Fin (d + 1), C (q.coeff i) * (rowPolynomial g 0 ^ (i : ℕ) * rowPolynomial g 1 ^ (d + 1 - 1 - i)) := by
    have hy' := hy
    rw [ValInjValAddNatTheory.matrixEqProdGt_2] at hy'
    exact ValInjValAddNatTheory.fIdentity_4 hfd (ValInjValAddNatTheory.matrixMatrixLtE_2 g _) hy'
  have hF : ∀ n, IsUnit (symPowMatrix g n).det := fun n => (matrixNeZero_2 hg n).isUnit
  have key : symPowMatrix g (e + d) * polyMulMatrix q e (e + d) = polyMulMatrix f e (e + d) * symPowMatrix g e := by
    rw [matrixIdentity_423 g hNatDegreeStrictBound e, ← hfSImpl]
  have keyImpl : (symPowMatrix g (e + d))⁻¹ * polyMulMatrix f e (e + d) = polyMulMatrix q e (e + d) * (symPowMatrix g e)⁻¹ := by
    calc (symPowMatrix g (e + d))⁻¹ * polyMulMatrix f e (e + d)
        = (symPowMatrix g (e + d))⁻¹ * (polyMulMatrix f e (e + d) * symPowMatrix g e) * (symPowMatrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = polyMulMatrix q e (e + d) * (symPowMatrix g e)⁻¹ := by
          rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + d)), Matrix.one_mul]
  simp only [DetFinTwoValSuccTheory.existsIdealMvPolynomial]
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ (hF (e + d))) (Matrix.nonsing_inv_mul _ (hF (e + d))),
    SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    SubmoduleSystem.Sub.comapEqV, keyImpl, ← SubmoduleSystem.Sub.comapEqV, comapSubmoduleIdentity_105 hU hq0Impl]

end DegreeLeOfNatDegreeLeSumIcoEqSumTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)
variable {k : ℕ}

theorem submoduleSystemIdentity_57 (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e d : ℕ)
    (F : (𝓞 L)[X]) (hF : F.natDegree ≤ d) (h0 : rangeCoeff F d (BinaryForms.onePointMatrix (E.g v)) ≠ 0) :
    SubmoduleSystem.Sub.comap (toF (BinaryForms.polyMulMatrix F e (e + d))) (subInProof_90 E z v a (e + d)) = subInProof_90 E z v a e := by
  have hU : Monotone fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    intro i j hij
    apply (z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hmapImpl : (toF (BinaryForms.polyMulMatrix F e (e + d)) : Matrix (Fin (e + d)) (Fin e) L) =
      BinaryForms.polyMulMatrix (F.map (algebraMap (𝓞 L) L)) e (e + d) := by
    rw [toF, BinaryForms.matrixIdentity_66]
  have hdegImpl : (F.map (algebraMap (𝓞 L) L)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hF
  have h0Impl : ∑ i ∈ Finset.range (d + 1), (F.map (algebraMap (𝓞 L) L)).coeff i *
      (BinaryForms.onePointMatrix (E.g v)).1 ^ i * (BinaryForms.onePointMatrix (E.g v)).2 ^ (d - i) ≠ 0 := by
    convert h0 using 1
    unfold rangeCoeff
    simp only [Polynomial.coeff_map]
  rw [hmapImpl]
  exact DegreeLeOfNatDegreeLeSumIcoEqSumTheory.comapSubmoduleIdentity_90 (E.det v) hU hdegImpl h0Impl e

theorem submoduleSystemIdentity_59 (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    SubmoduleSystem.Sub.comap (toF (BinaryForms.polyMulMatrix (normLeN E v) e (e + 1))) (subInProof_90 E z v (a + 1) (e + 1)) = subInProof_90 E z v a e := by
  have hmapImpl : (toF (BinaryForms.polyMulMatrix (normLeN E v) e (e + 1)) : Matrix (Fin (e + 1)) (Fin e) L) =
      BinaryForms.polyMulMatrix (BinaryForms.rowPolynomial (E.g v) 0 ^ 1) e (e + 1) := by
    rw [toF, BinaryForms.matrixIdentity_66, pow_one, normLeN, BinaryForms.ValInjValAddNatTheory.matrixMatrixIdentity, E.cast v]
  rw [hmapImpl]
  have hs := ZeroFreeHalfPlane.subEqE (M := h.W.M) (E.det v) 1
    (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - (j : ℝ))) e (e + 1) rfl
  have hUeqImpl : (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  beta_reduce at hs
  rw [hUeqImpl] at hs
  exact hs

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
