module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.MvPowerSeriesHf
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

private theorem mvPolynomialIdentity_9 {ι R F A : Type} [Fintype ι] [CommRing R] [Field F]
    [CommRing A] [Algebra R F] [Algebra F A] [Algebra R A] [IsScalarTower R F A]
    (D : Derivation F A A) (w : ι → A) (P : MvPolynomial ι R) :
    D (aeval w P) = ∑ i, aeval w (pderiv i P) * D (w i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R F A]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, apply_ite (aeval w),
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private theorem detMemS_5 {m F A : Type} [Fintype m] [DecidableEq m] [Field F]
    [CommRing A] [Algebra F A] (S : Subalgebra F A) (M : Matrix m m A) (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S := by
  have hM : M = (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)).map S.val := by
    ext i j
    rfl
  rw [hM, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact Subtype.prop _

private theorem matrixNeZero_19 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : Arithmetic.V.EffectiveForm.AevalPderivCondition T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨v, hvImpl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun hZInProof ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply hvImpl
  funext j
  simpa [V, j.2] using congrFun hV j.1

private theorem mvPowerSeriesEqAeval_3 {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι ℤ) : MvPowerSeries.constantCoeff (aeval w P) = aeval x P := by
  rw [map_aeval, aeval_def]
  simp only [hw0]
  congr 1

theorem RegAt.evalGt_2 {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    {mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ} {x : ι → F} (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) {f : MvPowerSeries T F} (hf : RegAt x w f)
    (t : T) : RegAt x w (MvPowerSeries.pderiv t f) := by
  classical
  set D := MvPowerSeries.pderiv (R := F) t with hD
  have aevalEqEvalEval : ∀ P : MvPolynomial ι F, aeval w P ∈ subalgebraMvPowerSeries x w := fun P =>
    regAtIff.2 ⟨P, 1, by simp, by simp⟩
  have hAevalIdentity_214 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ subalgebraMvPowerSeries x w := fun P => by
    rw [← aeval_map_algebraMap F]
    exact aevalEqEvalEval _
  have transcendentalAlgebraMap_9 : ∀ l ∈ T, D (w l) ∈ subalgebraMvPowerSeries x w := by
    intro l hl
    have h := hwTImpl ⟨l, hl⟩
    simp only at h
    rw [h, map_add, Derivation.map_algebraMap, zero_add, hD, MvPowerSeries.pderiv_X,
      Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let J : Matrix {l // l ∉ T} {l // l ∉ T} (MvPowerSeries T F) :=
    Matrix.of fun j i => aeval w (MvPolynomial.pderiv (i : ι) (mvPolynomialInProof_19 j))
  let u : {l // l ∉ T} → MvPowerSeries T F := fun i => D (w i)
  let b : {l // l ∉ T} → MvPowerSeries T F :=
    fun j => -∑ l : {l // l ∈ T}, aeval w (MvPolynomial.pderiv (l : ι) (mvPolynomialInProof_19 j)) * D (w l)
  have formallyUnramifiedInProof_5 : J.mulVec u = b := by
    funext j
    have h0 := mvPolynomialIdentity_9 D w (mvPolynomialInProof_19 j)
    rw [hw j j.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, J, u, b]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; convert h0.symm)
  have hdet0 : MvPowerSeries.constantCoeff J.det ≠ 0 := by
    rw [RingHom.map_det]
    convert matrixNeZero_19 hx using 2
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, J]
    exact mvPowerSeriesEqAeval_3 hw0 _
  have hJmem : ∀ j i, J j i ∈ subalgebraMvPowerSeries x w := fun j i => hAevalIdentity_214 _
  have hdetImpl : J.det ∈ subalgebraMvPowerSeries x w := detMemS_5 _ J hJmem
  have hadj : ∀ i j, J.adjugate i j ∈ subalgebraMvPowerSeries x w := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine detMemS_5 _ _ fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hJmem k l
  have hb : ∀ j, b j ∈ subalgebraMvPowerSeries x w := fun j =>
    neg_mem (Subalgebra.sum_mem _ fun l _ => mul_mem (hAevalIdentity_214 _) (transcendentalAlgebraMap_9 l l.2))
  have hDepPos_3 : ∀ i : {l // l ∉ T}, D (w i) ∈ subalgebraMvPowerSeries x w := by
    intro i
    have key : J.det • u = J.adjugate.mulVec b := by
      rw [← formallyUnramifiedInProof_5, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hi := congrFun key i
    simp only [Pi.smul_apply, smul_eq_mul, u] at hi
    have : D (w i) = (J.det)⁻¹ * (J.adjugate.mulVec b) i := by
      rw [← hi, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hdet0, one_mul]
    rw [this]
    refine mul_mem (regAtIff.2 ((regAtIff.1 hdetImpl).fderivIdentity hw0 hdet0)) ?_
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hadj i j) (hb j)
  have hallImpl : ∀ l, D (w l) ∈ subalgebraMvPowerSeries x w := by
    intro l
    by_cases hl : l ∈ T
    · exact transcendentalAlgebraMap_9 l hl
    · exact hDepPos_3 ⟨l, hl⟩
  have hAevalIdentity_225 : ∀ P : MvPolynomial ι F, D (aeval w P) ∈ subalgebraMvPowerSeries x w := fun P => by
    rw [mvPolynomialIdentity_9 D w P]
    exact Subalgebra.sum_mem _ fun l _ => mul_mem (aevalEqEvalEval _) (hallImpl l)
  obtain ⟨G, H, hH, hMvPowerSeries_15⟩ := hf
  have hHc : MvPowerSeries.constantCoeff (aeval w H) ≠ 0 := by
    have h :=
      mvPowerSeriesEqEval hw0 (f := aeval w H) (G := H) (H := 1) (by simp)
    rw [map_one, mul_one] at h
    rw [h]
    exact hH
  have hDf : D f = (D (aeval w G) - f * D (aeval w H)) * (aeval w H)⁻¹ := by
    have h := congrArg D hMvPowerSeries_15
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [← h, add_sub_cancel_left, mul_comm (aeval w H), mul_assoc,
      MvPowerSeries.mul_inv_cancel _ hHc, mul_one]
  rw [← regAtIff, hDf]
  refine mul_mem (sub_mem (hAevalIdentity_225 G) (mul_mem ⟨G, H, hH, hMvPowerSeries_15⟩ (hAevalIdentity_225 H))) ?_
  exact regAtIff.2 ((regAtIff.1 (aevalEqEvalEval H)).fderivIdentity hw0 hHc)

end Corollaries.GeneratedCotangent
