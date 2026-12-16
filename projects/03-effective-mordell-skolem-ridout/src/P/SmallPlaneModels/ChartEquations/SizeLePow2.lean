module
public import P.SmallPlaneModels.ChartEquations.FinsuppEqAdd
public import P.SmallPlaneModels.ChartEquations.ArithmeticPolynomial
public import P.SmallPlaneModels.ChartEquations.Arithmetic
public import P.SmallPlaneModels.ChartEquations.ElimAevalAeval
public import P.SmallPlaneModels.ChartEquations.LogConditionLeafData

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace ProjectiveVarietiesCondition_2

private theorem bivariateEqCoeff {R : Type} [CommRing R] (u : R[X][Y]) (j k : ℕ) :
    ((Bivariate.swap u).coeff j).coeff k = (u.coeff k).coeff j := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem natDegreeLeB_3 {S : Type} [Semiring S] {p : S[X]} {B : ℕ} (h : ∀ k, p.coeff k ≠ 0 → k ≤ B) :
    p.natDegree ≤ B :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    by_contra h'
    have := h N h'
    omega

variable {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) {G : ℕ → ℕ} (hG : ValuationCondition G) {i b n d : ℕ} {u v w q : R[X][Y]}
include hG

private theorem sizeLePow_49 (hB : ∀ k l, (u.coeff l).coeff k ≠ 0 → k ≤ G^[i] b ∧ l ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.finsuppEqAdd.size u ≤ G^[i + 2] b := by
  refine ν.sizeLePow_35 hG (natDegreeLeB_3 fun l hl => ?_) (fun l => natDegreeLeB_3 fun k hk => (hB k l hk).1) hc
  by_contra h
  exact hl (Polynomial.ext fun k => by_contra fun hk => h (hB k l hk).2)

private theorem kLePow_4 (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) {k l : ℕ} (h : (u.coeff l).coeff k ≠ 0) :
    k ≤ G^[i + 1] b ∧ l ≤ G^[i + 1] b := by
  have hl : u.coeff l ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨(le_natDegree_of_ne_zero h).trans (ν.minpolyBound hG (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hu l)),
    hG.up ((le_natDegree_of_ne_zero hl).trans (ν.starRingEndEqPadicAlgCl.minpolyBound hG hu)) (by omega)⟩

private theorem sizeLePow_47 (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) (k l : ℕ) : ν.size ((u.coeff l).coeff k) ≤ G^[i + 2] b :=
  ν.aevalIdentityLeMax hG (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hu l) k

theorem elimBound_10 (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) : ν.finsuppEqAdd.size (Bivariate.swap u) ≤ G^[i + 6] b := by
  refine hG.up (ν.sizeLePow_49 hG (i := i + 2) (fun k l h => ?_) (fun k l => ?_)) (by omega)
  · rw [bivariateEqCoeff] at h
    obtain ⟨h1, h2⟩ := ν.kLePow_4 hG hu h
    exact ⟨hG.up h2 (by omega), hG.up h1 (by omega)⟩
  · rw [bivariateEqCoeff]
    exact ν.sizeLePow_47 hG hu l k

theorem sizeLePow_27 (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) : ν.finsuppEqAdd.size (arithmeticGt_5 u) ≤ G^[i + 16] b := by
  unfold arithmeticGt_5
  exact hG.up (ν.elimBound_10 hG (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG (ν.elimBound_10 hG hu))) (by omega)

theorem sizeLePow_51 (hq : ν.finsuppEqAdd.size q ≤ G^[i] b) (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) :
    ν.finsuppEqAdd.size (arithmeticGt_4 q u) ≤ G^[i + 18] b := by
  unfold arithmeticGt_4
  exact hG.up (ν.finsuppEqAdd.coordLeWithZero hG
    (ν.finsuppEqAdd.mulLeMax hG (hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG hq) (by omega)) (ν.sizeLePow_27 hG hu))
    (ν.finsuppEqAdd.mulLeMax hG (ν.sizeLePow_27 hG hq) (hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG hu) (by omega)))) (by omega)

theorem sizeLePow_15 (hq : ν.finsuppEqAdd.size q ≤ G^[i] b) (hu : ν.finsuppEqAdd.size u ≤ G^[i] b)
    (hvImpl : ν.finsuppEqAdd.size v ≤ G^[i] b) : ν.finsuppEqAdd.size (arithmeticGt q u v) ≤ G^[i + 20] b := by
  unfold arithmeticGt
  exact hG.up (ν.finsuppEqAdd.coordLeWithZero hG
    (ν.finsuppEqAdd.mulLeMax hG (hG.up hu (by omega)) (ν.sizeLePow_51 hG hq hvImpl))
    (ν.finsuppEqAdd.mulLeMax hG (hG.up hvImpl (by omega)) (ν.sizeLePow_51 hG hq hu))) (by omega)

omit ν in
theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.cardLePow_21 (hd : d ≤ G^[i] b) : Nat.card (ArithmeticCarrier_4 d) ≤ G^[i + 2] b := by
  have h1 : Nat.card (ArithmeticCarrier_4 d) ≤ (d + 1) * (d + 1) :=
    (Finite.card_subtype_le _).trans (by simp)
  have h2 : (d + 1) * (d + 1) ≤ G^[i + 1] b := by
    rw [← sq]
    exact hG.powBoundInProof_33 (by omega) (by omega)
  exact hG.up (h1.trans h2) (by omega)

theorem sizeLePow_43 {A : ArithmeticCarrier_4 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.finsuppEqAdd.size (arithmeticGt_3 A) ≤ G^[i + 4] b := by
  unfold arithmeticGt_3
  have hc : (Finset.univ : Finset (ArithmeticCarrier_4 d)).card ≤ G^[i + 2] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.cardLePow_21 hd
  refine hG.up (ν.finsuppEqAdd.infinitePlaceLeLogHeight hG hc fun t _ => ?_) (by omega)
  have h1 : t.1.1.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.1.isLt).trans hd
  have h2 : t.1.2.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.2.isLt).trans hd
  exact ν.starRingEndEqPadicAlgCl.sizeLePow_6 hG (hG.up h2 (by omega)) (ν.sizeLePow_6 hG h1 (hA t))

theorem sizeLePow_19 {A : ArithmeticCarrier_4 d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.finsuppEqAdd.size (arithmeticGt_6 A) ≤ G^[i + 5] b := by
  unfold arithmeticGt_6
  have h1 := ν.sizeLePow_43 hG (A := fun t => if t.1.2.val < d then A t else 0) hd
    (fun t => ν.sizeLePow_10 hG (hA t) (ν.sizeLePow hG))
  have h2 := ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (ν.starRingEndEqPadicAlgCl.sizeLePow_4 hG (i := i + 2) (b := b)) (hG.up hd (show i ≤ i + 3 by omega))
  exact ν.finsuppEqAdd.add_memInProof hG h2 h1

theorem sizeLePow_42 (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) (t : ArithmeticCarrier_4 d) :
    ν.size (coeffInProof_6 d u t) ≤ G^[i + 2] b := by
  unfold coeffInProof_6
  exact ν.sizeLePow_47 hG hu _ _

theorem sizeLePow_61 {k l : ℕ} (hk : k ≤ G^[i] b) (hl : l ≤ G^[i] b) :
    ν.finsuppEqAdd.size (monomial l (monomial k (1 : R))) ≤ G^[i + 2] b :=
  ν.starRingEndEqPadicAlgCl.sizeLePow_6 hG (hG.up hl (by omega)) (ν.sizeLePow_6 hG hk (ν.logBound_2 hG))

theorem sizeLePow_44 (hn : n ≤ G^[i] b) (a : Fin (n + 1) × Fin (n - 1)) :
    ν.finsuppEqAdd.size (arithmeticPolynomial R n a) ≤ G^[i + 2] b := by
  unfold arithmeticPolynomial
  exact ν.sizeLePow_61 hG ((Nat.lt_succ_iff.mp a.1.isLt).trans hn)
    ((a.2.isLt.le.trans (Nat.sub_le n 1)).trans hn)

theorem sizeLePow_53 {S : Type} [CommRing S] [Algebra R S] (μ : ProjectiveVarietiesCondition_2 S)
    (hμ : ∀ r, μ.size (algebraMap R S r) ≤ ν.size r) {x y z : S} (hd : d ≤ G^[i] b)
    (hq : ν.finsuppEqAdd.size q ≤ G^[i] b) (hx : μ.size x ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) (hz : μ.size z ≤ G^[i] b) :
    μ.size (rangeNatDegree_3 d q x y z) ≤ G^[i + 8] b := by
  unfold rangeNatDegree_3
  have hd1Impl : d + 1 ≤ G^[i + 1] b :=
    le_trans (by simp) (hG.powBoundInProof_33 (i := i) (b := b) (x := d + 1) (y := 1) (by omega) (by omega))
  refine hG.up (μ.infinitePlaceLeLogHeight hG (i := i + 7) ?_ fun j hj => μ.infinitePlaceLeLogHeight hG (i := i + 6) ?_ fun k hk => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up hd1Impl (by omega)
  · rw [Finset.card_range]
    exact hG.up ((Nat.sub_le _ _).trans hd1Impl) (by omega)
  · have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have hjd : j ≤ G^[i + 2] b := hG.up ((show j ≤ d by omega).trans hd) (by omega)
    have factorialInProof_2 : k ≤ G^[i + 2] b := hG.up ((show k ≤ d by omega).trans hd) (by omega)
    have distMvPolynomial : d - k - j ≤ G^[i + 2] b := hG.up ((show d - k - j ≤ d by omega).trans hd) (by omega)
    have ha : μ.size (algebraMap R S ((q.coeff j).coeff k)) ≤ G^[i + 2] b := (hμ _).trans (ν.sizeLePow_47 hG hq k j)
    have hy' := μ.derivIdealSheafIterate_pow_le hG (hG.up hy (show i ≤ i + 2 by omega)) factorialInProof_2
    have hz' := μ.derivIdealSheafIterate_pow_le hG (hG.up hz (show i ≤ i + 2 by omega)) hjd
    have hx' := μ.derivIdealSheafIterate_pow_le hG (hG.up hx (show i ≤ i + 2 by omega)) distMvPolynomial
    have h1 := μ.mulLeMax hG (hG.up ha (show i + 2 ≤ i + 3 by omega)) hy'
    have h2 := μ.mulLeMax hG h1 (hG.up hz' (by omega))
    exact μ.mulLeMax hG h2 (hG.up hx' (by omega))

theorem sizeLePow_30 (hd : d ≤ G^[i] b) (hq : ν.finsuppEqAdd.size q ≤ G^[i] b) (hw : ν.finsuppEqAdd.size w ≤ G^[i] b)
    (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) (hvImpl : ν.finsuppEqAdd.size v ≤ G^[i] b) :
    ν.finsuppEqAdd.size (rangeNatDegree_3 d q w u v) ≤ G^[i + 8] b := by
  have hμ : ∀ r, ν.finsuppEqAdd.size (algebraMap R R[X][Y] r) ≤ ν.size r := fun r => by
    rw [show algebraMap R R[X][Y] r = C (C r) by simp [Polynomial.algebraMap_apply]]
    exact (ν.starRingEndEqPadicAlgCl.sizeBound_12 _).trans (ν.sizeBound_12 r)
  exact ν.sizeLePow_53 hG ν.finsuppEqAdd hμ hd hq hw hu hvImpl

theorem sizeLePow_18 {ι : Type} [Fintype ι] [DecidableEq ι] {r : arithmeticAbelianHeights_3 ι → R} (hι : Nat.card ι ≤ G^[i] b)
    (hr : ∀ t, ν.size (r t) ≤ G^[i] b) (a : ArithmeticCarrier_5 ι) : ν.starRingEndEqPadicAlgCl.size (arithmeticInProof_43 r a) ≤ G^[i + 5] b := by
  simp only [arithmeticInProof_43, RootParFinrankBoundJacData.mvPolynomialWittVector_6]
  have hc : (Finset.univ : Finset ι).card ≤ G^[i + 3] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.up hι (by omega)
  refine hG.up (ν.starRingEndEqPadicAlgCl.logLeCard hG hc fun l _ => ?_) (by omega)
  unfold RootParFinrankBoundJacData.arithmeticInProof_53
  refine ν.starRingEndEqPadicAlgCl.sizeLePow_10 hG ?_ ?_
  · exact hG.up (ν.starRingEndEqPadicAlgCl.coordLeWithZero hG (ν.sizeLePow_4 hG (i := i)) (hG.up (ν.sizeLePow_2 hG (hr _)) (by omega))) (by omega)
  · exact ν.starRingEndEqPadicAlgCl.coordLeWithZero hG (ν.starRingEndEqPadicAlgCl.logBound_2 hG)
      (ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ν.sizeLePow_2 hG (hr _)) (show i ≤ i + 1 by omega)) (ν.sizeLePow_4 hG (i := i)))

theorem sizeLePow_38 (hu : CoeffCondition_5 d u) (hd : d ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.finsuppEqAdd.size u ≤ G^[i + 2] b := by
  refine ν.sizeLePow_49 hG (fun k l h => ?_) hc
  have := hu k l h
  exact ⟨(show k ≤ d by omega).trans hd, (show l ≤ d by omega).trans hd⟩

end ProjectiveVarietiesCondition_2

end Arithmetic.CurveReduction
