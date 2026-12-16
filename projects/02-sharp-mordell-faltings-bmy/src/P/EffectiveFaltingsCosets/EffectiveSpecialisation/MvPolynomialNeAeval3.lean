module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.PderivEqPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private def matrixMvPolynomial_36 {ι : Type} (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) :
    Matrix {i : ι // i ∉ T} {i : ι // i ∉ T} (MvPolynomial ι ℤ) :=
  fun i j => pderiv (j : ι) (mvPolynomialInProof_19 i)

private def mvPolynomialInProof_886 {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (t : T) (j : ι) : MvPolynomial ι ℤ :=
  if hj : j ∈ T then (if j = (t : ι) then (matrixMvPolynomial_36 T mvPolynomialInProof_19).det else 0)
  else ∑ i, (matrixMvPolynomial_36 T mvPolynomialInProof_19).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (mvPolynomialInProof_19 i)

private theorem boundedDegreeCard_25 {σ n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
    (M : Matrix n n (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded g (M i j)) (i j : n) :
    Bounded (Fintype.card n * (g + Fintype.card n)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  apply Bounded.det
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
    · exact boundedDegreeMvPolynomial_3 g
  · exact h a b

theorem mvPolynomialNeAeval_6 {ι F : Type} [Fintype ι] [Field F]
    (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : AevalPderivCondition T mvPolynomialInProof_19 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded m (mvPolynomialInProof_19 i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → MvPowerSeries T F)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) :
    ∃ (endInProof_3 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ), Bounded (4 * (m + 1) ^ 2) endInProof_3 ∧
      (∀ t j, Bounded (4 * (m + 1) ^ 2) (N t j)) ∧ aeval x endInProof_3 ≠ 0 ∧
      ∀ t j, aeval w endInProof_3 * MvPowerSeries.pderiv t (w j) = aeval w (N t j) := by
  classical
  set k := Fintype.card {i : ι // i ∉ T}
  have hk : k ≤ m := (Fintype.card_subtype_le _).trans hcard
  have hnum : k * (2 * m + k) + 2 * m + k ≤ 4 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add_left hk (2 * m))
    nlinarith
  have hJImpl : ∀ i j, Bounded (2 * m) (matrixMvPolynomial_36 T mvPolynomialInProof_19 i j) :=
    fun i j => Bounded.evalGt_2 _ (hm i i.2)
  have hdetImpl : Bounded (k * (2 * m + k)) (matrixMvPolynomial_36 T mvPolynomialInProof_19).det := Bounded.det _ hJImpl
  refine ⟨(matrixMvPolynomial_36 T mvPolynomialInProof_19).det, mvPolynomialInProof_886 T mvPolynomialInProof_19, Bounded.mono (by omega) hdetImpl, ?_, ?_, ?_⟩
  · intro t j
    unfold mvPolynomialInProof_886
    split_ifs with hj hjtImpl
    · exact Bounded.mono (by omega) hdetImpl
    · exact boundedDegreeMvPolynomial_3 _
    · have := Bounded.mprInProof (Finset.univ : Finset {i : ι // i ∉ T})
        (fun i => (matrixMvPolynomial_36 T mvPolynomialInProof_19).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (mvPolynomialInProof_19 i))
        (fun i _ => Bounded.mul (boundedDegreeCard_25 _ hJImpl _ _)
          (Bounded.existsCharZeroIsAlgClosed (Bounded.evalGt_2 _ (hm i i.2))))
      rw [Finset.card_univ] at this
      exact Bounded.mono (by omega) this
  · intro h0
    rw [AlgHom.map_det] at h0
    obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv0Impl
    let u : ι → F := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
    have hu : u = 0 := by
      refine hx.2 u (fun l hl => by simp [u, hl]) (fun i hi => ?_)
      have hviImpl := congrFun hvImpl ⟨i, hi⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply,
        matrixMvPolynomial_36, Pi.zero_apply] at hviImpl
      simp only [u, Finset.coe_mem, dite_true, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← hviImpl]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.2, mul_comm]
    funext j
    simpa [u, j.2] using congrFun hu j
  · intro t j
    set J' := (aeval w).mapMatrix (matrixMvPolynomial_36 T mvPolynomialInProof_19) with hJ'
    have hdT : ∀ l : T, MvPowerSeries.pderiv t (w l) = if l = t then 1 else 0 := by
      intro l
      rw [hwTImpl l, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X,
        Pi.single_apply]
    unfold mvPolynomialInProof_886
    split_ifs with hj hjtImpl
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, hdT]
      simp [hjtImpl]
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, hdT]
      simp [Subtype.ext_iff, hjtImpl]
    have hAevalIdentity_6 : Matrix.mulVec J' (fun j : {i : ι // i ∉ T} => MvPowerSeries.pderiv t (w j)) =
        fun i : {i : ι // i ∉ T} => -aeval w (pderiv (t : ι) (mvPolynomialInProof_19 i)) := by
      funext i
      have hc := pderivEqPolynomial (mvPolynomialInProof_19 i) w t
      rw [hw i i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at hc
      simp only [hdT, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hc
      rw [eq_neg_iff_add_eq_zero, add_comm, hc]
      rfl
    have hcrImpl := congrFun (congrArg (fun v => Matrix.mulVec J'.adjugate v) hAevalIdentity_6) ⟨j, hj⟩
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at hcrImpl
    rw [AlgHom.map_det, ← hJ', hcrImpl, map_sum, hJ', ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul,
      map_neg]

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
