module
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.ProductApproximation.FinProdFinEquivMin
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.ProductApproximation.OneBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.ProductApproximation.MatrixLeMul
public import P.ResidueConePoints.GaloisConjugateShifts.ValueEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData ArtinLSeries.CutOutInWeightImpl.PermCondition

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

def toFunRev (β : ℝ) (r h₀ N₂ : ℕ) (Φ : Type) :
    (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) ≃ (SubringOrderExponentTestData Φ β r × Fin N₂) × Fin (2 ^ h₀) where
  toFun a := ((((a.1.2.1, Fin.rev a.2), (PostCarrier.finProdFinEquivInProof_3 β r h₀ a.1.1).1), a.1.2.2), (PostCarrier.finProdFinEquivInProof_3 β r h₀ a.1.1).2)
  invFun x := (((PostCarrier.finProdFinEquivInProof_3 β r h₀).symm (x.1.1.2, x.2), (x.1.1.1.1, x.1.2)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨t, φ, n⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, n⟩, lv⟩ := x
    simp

theorem matrixGt_78 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {h₀ N₂ : ℕ}
    (a : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (toFunRev β r h₀ N₂ Φ a) =
      FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) a := by
  obtain ⟨⟨t, φ, n⟩, s⟩ := a
  show matrixInProof_171 h₀ (matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η)
      (((φ, Fin.rev s), (PostCarrier.finProdFinEquivInProof_3 β r h₀ t).1), (PostCarrier.finProdFinEquivInProof_3 β r h₀ t).2) = _
  rw [matrixInProof_643 hN φ (Fin.rev s) (PostCarrier.finProdFinEquivInProof_3 β r h₀ t).1 (PostCarrier.finProdFinEquivInProof_3 β r h₀ t).2]
  unfold FilterExpCondition.matrixInProof_106 FilterExpCondition.artinLSeries_10 PostCarrier.rangeFilter_10
  congr 1
  funext k
  have hs := s.isLt
  simp only [Prod.mk.eta, Fin.val_rev]
  omega

theorem expBound_165 {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 20) :
    Real.exp ((FilterExpCondition.logInProof_3 η : ℝ) * η) ≤ 2 := by
  have h1 : ((FilterExpCondition.logInProof_3 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold FilterExpCondition.logInProof_3
    exact Int.ceil_lt_add_one _
  have h2 : (FilterExpCondition.logInProof_3 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η < 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval' hη (by linarith)
  have h4 : 1 / (1 - η) ≤ 20 / 19 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    linarith
  have h5 : Real.exp ((FilterExpCondition.logInProof_3 η : ℝ) * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp ((FilterExpCondition.logInProof_3 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h2.le
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have memComplSingletonIff_4 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [memComplSingletonIff_4] at h5
  linarith

theorem expNonneg_13 {η : ℝ} (hη : 0 < η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem matrixNonneg_48 (P : MatrixInProof) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₁ : ℤ) : 0 ≤ MatrixInProof.wt P η m 0 k₁ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (P _ k).2 (expNonneg_13 hη k)

theorem matrixLeM_3 {P : MatrixInProof} (hP : ∀ j k, P j k ≤ 1) {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 20) (m : ℕ) :
    MatrixInProof.wt P η m 0 (FilterExpCondition.logInProof_3 η) ≤ m := by
  have hK : (0 : ℤ) ≤ FilterExpCondition.logInProof_3 η := by
    unfold FilterExpCondition.logInProof_3
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 : MatrixInProof.wt P η m 0 (FilterExpCondition.logInProof_3 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (FilterExpCondition.logInProof_3 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold MatrixInProof.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (expNonneg_13 hη k) h'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, GaloisConjugateShifts.FlatCondition.SubalgebraEndIdemSupportIdentityData_3.icoEqExp_2 η _ hK] at h1
  have h2 := expBound_165 hη hOneBound_22
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((FilterExpCondition.logInProof_3 η : ℝ) * η))]

theorem mvPolynomialMatrix_5 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {h₀ N₂ e : ℕ} {D R o ε : ℝ}
    (s : mvPolynomialInProof_2 w sc h η (matrixInProof_171 h₀ fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (fun _ => 2 ^ e) D R o ε) :
    Nonempty (mvPolynomialInProof_2 w sc h η (FilterExpCondition.matrixInProof_106 r fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1)
      (fun _ => 2 ^ e) D R o ε) := by
  obtain ⟨s', -⟩ := ofApplyGt (toFunRev β r h₀ N₂ Φ) s
  obtain ⟨s'', -⟩ := mvPolynomialInProof_2.existsMvPolynomial (funext fun a => matrixGt_78 hN a) s'
  exact ⟨s''⟩

theorem matrixBound_132 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {h₀ N₂ : ℕ} (α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α).SubringLamCondition r 0
        (FilterExpCondition.logInProof_3 η) ∧
      0 ≤ MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0
        (FilterExpCondition.logInProof_3 η) ∧
      MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0
        (FilterExpCondition.logInProof_3 η) ≤ r := by
  have hη := hN.hValuePos_2
  have hOneBound_22 : η ≤ 1 / 20 := by
    have := hN.hLe_3
    have := hN.hLe_12
    linarith
  have hok : (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α).SubringLamCondition r 0
      (FilterExpCondition.logInProof_3 η) := by
    have h := matrixInProof_405 h₀ (P := fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1)
      (fun p => logHPos hN p.1) (toFunRev β r h₀ N₂ Φ α)
    rwa [matrixGt_78 hN α] at h
  exact ⟨hok, matrixNonneg_48 _ hη r _, matrixLeM_3 hok.2.1 hη hOneBound_22 r⟩

theorem matrixMatrix_12 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {h₀ N₂ : ℕ} :
    (2 : ℝ) ^ h₀ * ∑ p : SubringOrderExponentTestData Φ β r × Fin N₂, MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η) ≤
      ∑ α : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
          MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) α) η r 0
            (FilterExpCondition.logInProof_3 η) +
        r * Fintype.card (SubringOrderExponentTestData Φ β r × Fin N₂) := by
  have hη := hN.hValuePos_2
  have hOneBound_22 : η ≤ 1 / 20 := by
    have := hN.hLe_3
    have := hN.hLe_12
    linarith
  have hK : (0 : ℤ) ≤ FilterExpCondition.logInProof_3 η := by
    unfold FilterExpCondition.logInProof_3
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hE := expBound_165 hη hOneBound_22
  have hMatrixIdentity_10 : ∀ p : SubringOrderExponentTestData Φ β r × Fin N₂, (matrixInProof_167 (β := β) h η p.1).SubringLamCondition r 0 (FilterExpCondition.logInProof_3 η) :=
    fun p => logHPos hN p.1
  have hP1 : ∀ p : SubringOrderExponentTestData Φ β r × Fin N₂, ∀ j k, matrixInProof_167 (β := β) h η p.1 j k ≤ 1 := fun p => (hMatrixIdentity_10 p).2.1
  have hstepImpl : ∀ p : SubringOrderExponentTestData Φ β r × Fin N₂, (2 : ℝ) ^ h₀ * MatrixInProof.wt (matrixInProof_167 (β := β) h η p.1) η r 0 (FilterExpCondition.logInProof_3 η) ≤
      ∑ l : Fin (2 ^ h₀), MatrixInProof.wt (matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (p, l)) η r 0
        (FilterExpCondition.logInProof_3 η) + r := by
    intro p
    have h1 := matrixIdentity_648 h₀ (m := r) (k₀ := 0) (k₁ := FilterExpCondition.logInProof_3 η)
      (P := fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) hP1 η p
    have h2 := matrixLeExp_2 h₀ (P := fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1)
      hMatrixIdentity_10 hη.le hK p
    simp only [Int.cast_zero, zero_mul, Real.exp_zero] at h2
    try dsimp only at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((FilterExpCondition.logInProof_3 η : ℝ) * η) - 1 ≤ 1)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hstepImpl p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ x : (SubringOrderExponentTestData Φ β r × Fin N₂) × Fin (2 ^ h₀),
        MatrixInProof.wt (matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) x) η r 0 (FilterExpCondition.logInProof_3 η) =
      ∑ p : SubringOrderExponentTestData Φ β r × Fin N₂, ∑ l : Fin (2 ^ h₀),
        MatrixInProof.wt (matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (p, l)) η r 0 (FilterExpCondition.logInProof_3 η) :=
    Fintype.sum_prod_type _
  have e2 : ∑ a : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        MatrixInProof.wt (matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (toFunRev β r h₀ N₂ Φ a)) η r 0
          (FilterExpCondition.logInProof_3 η) =
      ∑ x : (SubringOrderExponentTestData Φ β r × Fin N₂) × Fin (2 ^ h₀),
        MatrixInProof.wt (matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) x) η r 0 (FilterExpCondition.logInProof_3 η) :=
    Equiv.sum_comp (toFunRev β r h₀ N₂ Φ)
      (fun x => MatrixInProof.wt (matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) x) η r 0 (FilterExpCondition.logInProof_3 η))
  have e3Impl : ∑ a : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        MatrixInProof.wt (matrixInProof_171 h₀ (fun p : SubringOrderExponentTestData Φ β r × Fin N₂ => matrixInProof_167 (β := β) h η p.1) (toFunRev β r h₀ N₂ Φ a)) η r 0
          (FilterExpCondition.logInProof_3 η) =
      ∑ a : (Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        MatrixInProof.wt (FilterExpCondition.matrixInProof_106 r (fun t : Fin (PostCarrier.topEqMatrix_2 β r h₀) × (Φ × Fin N₂) => PostCarrier.rangeFilter_10 η β r h₀ t.1) a) η r 0
          (FilterExpCondition.logInProof_3 η) :=
    Finset.sum_congr rfl fun a _ => by rw [matrixGt_78 hN a]
  linarith

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.SExpBoundDivOneSubOfIntervalTheory
