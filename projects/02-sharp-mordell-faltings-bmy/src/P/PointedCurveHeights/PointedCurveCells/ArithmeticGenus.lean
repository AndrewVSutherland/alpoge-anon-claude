import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveCells.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveCells.CoeffTerminationBy
import P.PointedCurveHeights.PointedCurveCells.BaseChangeBind
import P.PointedCurveHeights.PointedCurveCells.SmallLePow

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
open HahnSeries (single)
open DecreasingByTerminationByTheory CoprimeSelfAddRightCoprimeOneRightTheory

variable {R : Type} [CommRing R]

private def aevalEqAlgebraMap (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R) : MvPolynomialPolynomialConstBallData R g :=
  ⟨S, coeffTerminationBy g (algebraMapIdentity hF hP g S t x)⟩

private theorem hchainBaseChange {R' : Type} [CommRing R'] {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.AnalyticAtSubringCondition) (ρ : R →+* R') :
    (C.map ρ).AnalyticAtSubringCondition := by
  obtain ⟨⟨h0, hMatrixBound, h2g⟩, hchain, hlowImpl, hAddBound_17⟩ := hC
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · show (C.f 0).map ρ = 1
    rw [h0, ← BaseChange.arithmeticGenusEq, map_one]
  · show (C.f j).map ρ = 0
    rw [hMatrixBound j hj, ← BaseChange.arithmeticGenusEq, map_zero]
  · show (C.f (2 * g)).map ρ = _
    rw [h2g, BaseChange.singleIdentity_28, map_one]
  · obtain ⟨hm, F, hF⟩ := hchain j hj
    exact ⟨coeffCondition_21 ρ hm, _, mvPolynomialInProof_220 ρ hF⟩
  · obtain ⟨hm, F, hF⟩ := hlowImpl h hh
    have e : (C.map ρ).f (2 * g + 1) + (C.map ρ).f h = (C.f (2 * g + 1) + C.f h).map ρ := by
      rw [← BaseChange.arithmeticGenusEq, map_add]; rfl
    rw [e]
    exact ⟨coeffCondition_21 ρ hm, _, mvPolynomialInProof_220 ρ hF⟩
  · show (C.f j).map ρ = (C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ - ∑ l ∈ Finset.range j,
      ((C.f (2 * g)).map ρ * (C.f (j - 2 * g)).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ
    rw [hAddBound_17 j hj]
    simp only [← BaseChange.arithmeticGenusEq, map_sub, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BaseChange.arithmeticGenusEq, BaseChange.submoduleSystemIdentity_3, ← map_mul, BaseChange.arithmeticGenusEq,
      HahnSeries.map_coeff]
    rfl


private theorem arithmeticGenus_13 (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {g : ℕ} {S : Finset ℕ} {t : R} (x : ℕ × ℤ → R)
    (hg : 0 < g) (hS : CardCondition_8 g S) (ht : small g * t = 1) : (aevalEqAlgebraMap hF hP g S t x).AnalyticAtSubringCondition := by
  have hf : ∀ j ≤ 4 * g + 1, (aevalEqAlgebraMap hF hP g S t x).f j = algebraMapIdentity hF hP g S t x j :=
    fun j hj => inrReduceIteEq _ hj
  have hgeImpl : ∀ j, 2 * g ≤ j → j ≤ 4 * g + 1 → (aevalEqAlgebraMap hF hP g S t x).f j = differentialEqAevalAeval hF hP g t x (j - 2 * g) := by
    intro j h1 h2
    have hjSImpl : j ∉ S := fun h => by have := (hS.2 j h).2; omega
    rw [hf j h2]
    simp [algebraMapIdentity, hjSImpl, show j ≠ 0 by omega, show ¬ j < 2 * g by omega]
  have hm0 : CoeffCondition_2 (2 * g) (differentialEqAevalAeval hF hP g t x 0) := by simpa using coeffCondition_34 hF hP x hg ht (k := 0) (by omega)
  have hm1 : CoeffCondition_2 (2 * g + 1) (differentialEqAevalAeval hF hP g t x 1) := coeffCondition_34 hF hP x hg ht (k := 1) (by omega)
  have hr0 := mvPolynomialGtAdd hF hP x hg ht (k := 0) (by omega)
  simp only [add_zero, zero_add] at hr0
  have h2g : (aevalEqAlgebraMap hF hP g S t x).f (2 * g) = differentialEqAevalAeval hF hP g t x 0 := by
    rw [hgeImpl _ le_rfl (by omega), Nat.sub_self]
  have hIccIdentity_2 : (aevalEqAlgebraMap hF hP g S t x).f (2 * g + 1) = differentialEqAevalAeval hF hP g t x 1 := by
    rw [hgeImpl _ (by omega) (by omega)]; congr 1; omega
  refine ⟨⟨?_, fun j hj => ?_, ?_⟩, fun j hj => ?_, fun h hh => ?_, fun j hj => ?_⟩
  · rw [hf 0 (by omega)]; simp [algebraMapIdentity]
  · have hj' : j ∈ S := hj
    have := (hS.2 j hj').1
    rw [hf j (by have := (hS.2 j hj').2; omega)]
    simp [algebraMapIdentity, hj', show j ≠ 0 by omega]
  · rw [h2g]; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ 2 * g := by have := hj.2; omega
    rw [hgeImpl (2 * g + k) (by omega) (by omega), hgeImpl (2 * g + k + 1) (by omega) (by omega),
      show 2 * g + k - 2 * g = k by omega, show 2 * g + k + 1 - 2 * g = k + 1 by omega]
    exact ⟨coeffCondition_34 hF hP x hg ht (k := k + 1) (by omega), _, mvPolynomialGtAdd hF hP x hg ht hk⟩
  · rw [h2g, hIccIdentity_2]
    by_cases h0 : h = 0
    · subst h0
      rw [hf 0 (by omega)]
      simp only [algebraMapIdentity, ite_true]
      refine ⟨coeffCondition_29 (by omega) hm1, bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] _, ?_, supportLtMul (by omega) (by omega) hr0.2⟩
      rw [aeval_bind₁]
      have e : (fun i => aeval ![differentialEqAevalAeval hF hP g t x 0, differentialEqAevalAeval hF hP g t x 1 + 1]
          (![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] i)) = ![differentialEqAevalAeval hF hP g t x 0, differentialEqAevalAeval hF hP g t x 1] := by
        funext i; fin_cases i <;> simp
      rw [e]; exact hr0.1
    by_cases hmSImpl : h ∈ S
    · rw [hf h (by omega)]
      simp only [algebraMapIdentity, h0, hmSImpl, ite_true, ite_false, add_zero]
      exact ⟨hm1, _, hr0⟩
    · rw [hf h (by omega)]
      simp only [algebraMapIdentity, h0, hmSImpl, hh, ite_true, ite_false, add_sub_cancel]
      exact ⟨(coeffConditionMvPolynomial_2 hF hP (by omega) (by omega) (coprimeInProof_5 _) (smallEqOne_2 ht (by omega) (by omega))
        hm0 (coeffConditionRangeSingle _ _ _)).1, _, (coeffConditionMvPolynomial_2 hF hP (by omega) (by omega) (coprimeInProof_5 _)
        (smallEqOne_2 ht (by omega) (by omega)) hm0 (coeffConditionRangeSingle _ _ _)).2⟩
  · show coeffTerminationBy g (algebraMapIdentity hF hP g S t x) j = coeffTerminationBy g (algebraMapIdentity hF hP g S t x) (2 * g) *
      coeffTerminationBy g (algebraMapIdentity hF hP g S t x) (j - 2 * g) - ∑ l ∈ Finset.range j, (coeffTerminationBy g (algebraMapIdentity hF hP g S t x)
        (2 * g) * coeffTerminationBy g (algebraMapIdentity hF hP g S t x) (j - 2 * g)).coeff (-(l : ℤ)) •
          coeffTerminationBy g (algebraMapIdentity hF hP g S t x) l
    rw [inrReduceIteEq (j := 2 * g) _ (by omega), rangeIdentity_131 _ hg hj]

private theorem nonnegativeGtMvPolynomialEq (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {R' : Type} [CommRing R'] (ρ : R →+* R')
    {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1)
    (hy : CoeffCondition_2 a y) (hu : CoeffCondition_2 b u) {z' : R'⸨X⸩} {F' : MvPolynomial (Fin 2) R'} (hz' : CoeffCondition_2 b z')
    (hF' : MvPolynomialAevalCondition_4 a b (y.map ρ) z' F')
    (hc : ∀ w : ℕ, 1 ≤ w → w ≤ a * b → z'.coeff ((w : ℤ) - b) = ρ (u.coeff ((w : ℤ) - b))) :
    (coeffConditionMvPolynomial_6 hF hP a b ta y u).map ρ = z' := by
  obtain ⟨hzmImpl, hzr⟩ := coeffConditionMvPolynomial_2 hF hP ha hb hab ht hy hu
  have nonnegativeGt := mvPolynomialInProof_515 hF ha hb hab hy hu
  have subringIdentity_57 : CoeffCondition_2 a (y.map ρ) := coeffCondition_21 ρ hy
  have h1 : SupportConditionAevalCondition a b (y.map ρ) z' (MvPolynomial.map ρ (mvPolynomialInProof_617 hF a b y u)) := by
    refine ((hF R a b y u ha hb hab hy hu).2 _ nonnegativeGt).1 R' ρ (y.map ρ) z' subringIdentity_57 hz' fun w hw => ⟨by simp, ?_⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw1
    · simp [hz'.1, hu.1]
    · exact hc w hw1 hw
  have h2 : F' = MvPolynomial.map ρ (mvPolynomialInProof_617 hF a b y u) :=
    (hF R' a b (y.map ρ) z' ha hb hab subringIdentity_57 hz').1.unique (hahnSeriesCoeffZero hF') h1
  have ht' : (a : R') * ρ ta = 1 := by rw [← map_natCast ρ, ← map_mul, ht, map_one]
  exact (hP R' a b (ρ ta) (y.map ρ) _ ha hb ht' subringIdentity_57 h1.1).1.unique ⟨coeffCondition_21 ρ hzmImpl, mvPolynomialInProof_220 ρ hzr⟩
    ⟨hz', h2 ▸ hF'⟩

private theorem rangeIdentity_227 {R' : Type} [CommRing R'] {g : ℕ} (C' : MvPolynomialPolynomialConstBallData R' g) (hvImpl : C'.IsAdmissibleImpl) {j : ℕ}
    (hj : 4 * g ≤ j) : C'.f j = C'.f (2 * g) * C'.f (j - 2 * g) - ∑ l ∈ Finset.range j,
      (C'.f (2 * g) * C'.f (j - 2 * g)).coeff (-(l : ℤ)) • C'.f l := by
  set P := C'.f (2 * g) * C'.f (j - 2 * g) with hP
  have hmem : P ∈ C'.ring := mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hmonImpl : CoeffCondition_2 j P := by
    have := NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition.coeffCondition_2
      (NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition.coeffCondition_3 C' hvImpl (le_refl (2 * g)))
      (NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition.coeffCondition_3 C' hvImpl (show 2 * g ≤ j - 2 * g by omega))
    rwa [show 2 * g + (j - 2 * g) = j by omega] at this
  have hexpImpl := (NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition.valuationSubringAtPrimeIff C' hvImpl P).1 hmem
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1)), Finset.sum_range_succ, hmonImpl.1, one_smul]
    at hexpImpl
  · linear_combination -hexpImpl + hP
  · intro l hl
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlj
    exact hl (by rw [hmonImpl.2 _ (by omega), zero_smul])

private theorem coeffConditionCoeffConditionEq (hs : NormalForms.NormedAddCommGroupInnerProduct_4) (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (C' : MvPolynomialPolynomialConstBallData R' g) (hd : IsDomain R') (hvImpl : C'.IsAdmissibleImpl) (hn : C'.SubMatrixLowRelEqCases) (hOrderDistinct : C'.cardLeDistBound = S)
    (hc : ∀ p ∈ rangeIccInProof g, C'.c p.1 p.2 = ρ (x p)) : (aevalEqAlgebraMap hF hP g S t x).map ρ = C' := by
  have hmonImpl : ∀ j, 2 * g ≤ j → CoeffCondition_2 j (C'.f j) := fun j hj =>
    NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition.coeffCondition_3 C' hvImpl hj
  have hring : ∀ j, C'.f j ∈ C'.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hrel : ∀ a b (y z : R'⸨X⸩), 0 < a → 0 < b → a.Coprime b → CoeffCondition_2 a y → CoeffCondition_2 b z → y ∈ C'.ring →
      z ∈ C'.ring → ∃ F, MvPolynomialAevalCondition_4 a b y z F := fun a b y z ha hb hab hy hz hy' hz' =>
    (hs.relation R' a b y z ha hb hab hy hz).2.2.2 g C' hd hvImpl hy' hz'
  have prodMulDistribHprod : ∀ (j : ℕ) (w : ℤ), j < 4 * g + 2 → -(2 * g : ℤ) ≤ w → w ≤ ((4 * g + 2) ^ 2 : ℕ) →
      C'.c j w = ρ (x (j, w)) := by
    intro j w hj hw1 hw2Impl
    refine hc (j, w) ?_
    simp only [rangeIccInProof, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    push_cast at hw2Impl ⊢
    exact ⟨hj, hw1, hw2Impl⟩
  have hchain : ∀ k ≤ 2 * g + 1, (differentialEqAevalAeval hF hP g t x k).map ρ = C'.f (2 * g + k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.add_zero, hn.1]; exact BaseChange.singleIdentity_28 ρ _ 1 |>.trans (by rw [map_one])
    | succ k ih =>
      have ih := ih (by omega)
      have hk0Impl : 0 < 2 * g + k := by omega
      have hcop : (2 * g + k).Coprime (2 * g + k + 1) :=
        Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      have hm1 : CoeffCondition_2 (2 * g + k) (C'.f (2 * g + k)) := hmonImpl _ (by omega)
      have hm2Impl : CoeffCondition_2 (2 * g + k + 1) (C'.f (2 * g + k + 1)) := hmonImpl _ (by omega)
      obtain ⟨F', hF'⟩ := hrel _ _ _ _ hk0Impl (by omega) hcop hm1 hm2Impl (hring _) (hring _)
      rw [← ih] at hF'
      rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
      show (coeffConditionMvPolynomial_6 hF hP (2 * g + k) (2 * g + k + 1) (smallInProof_4 g t (2 * g + k)) (differentialEqAevalAeval hF hP g t x k)
        (rangeSingle (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))).map ρ = _
      refine nonnegativeGtMvPolynomialEq hF hP ρ hk0Impl (by omega) hcop (smallEqOne_2 ht hk0Impl (by omega))
        (coeffCondition_34 hF hP x hg ht (by omega)) (coeffConditionRangeSingle _ _ _) hm2Impl hF' ?_
      · intro w hw1 hw2Impl
        have hwb : w ≤ (4 * g + 2) ^ 2 := hw2Impl.trans (by nlinarith)
        rw [rangeSingleIdentity _ _ _ hw1 hwb]
        exact prodMulDistribHprod (2 * g + k + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
  have hlowImpl : ∀ h, 0 < h → h < 2 * g → h ∉ S →
      (smallRangeSingle hF hP g t x h).map ρ = C'.f (2 * g + 1) + C'.f h := by
    intro h h0 h2 hS'
    have hh : h ∉ C'.cardLeDistBound := hOrderDistinct ▸ hS'
    have hnot : ∀ i, 2 * g ≤ i → i ∉ C'.cardLeDistBound := fun i hi hi' => by
      have := (hvImpl.range i hi').2; omega
    have hz : CoeffCondition_2 (2 * g + 1) (C'.f (2 * g + 1) + C'.f h) := by
      have hm := hmonImpl (2 * g + 1) (by omega)
      refine ⟨?_, fun n hn => ?_⟩
      · rw [HahnSeries.coeff_add, hm.1, hvImpl.mvPolynomialEqCoeff h hh (2 * g + 1) (hnot _ (by omega))]
        simp only [show 2 * g + 1 ≠ h by omega, ↓reduceIte, add_zero]
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
        rw [HahnSeries.coeff_add, hm.2 _ hn, hvImpl.mvPolynomialEqCoeff h hh i (hnot _ (by omega))]
        simp only [show i ≠ h by omega, ↓reduceIte, add_zero]
    have h0Impl : 0 < 2 * g := by omega
    have hcop : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    obtain ⟨F', hF'⟩ := hrel _ _ _ _ h0Impl (by omega) hcop (hmonImpl _ le_rfl) hz (hring _) (add_mem (hring _) (hring _))
    have h00Impl := hchain 0 (by omega)
    rw [Nat.add_zero] at h00Impl
    rw [← h00Impl] at hF'
    refine nonnegativeGtMvPolynomialEq hF hP ρ h0Impl (by omega) hcop (smallEqOne_2 ht h0Impl (by omega))
      (coeffCondition_34 hF hP x hg ht (k := 0) (by omega)) (coeffConditionRangeSingle _ _ _) hz hF' ?_
    · intro w hw1 hw2Impl
      have hwb : w ≤ (4 * g + 2) ^ 2 := hw2Impl.trans (by nlinarith)
      rw [rangeSingleIdentity _ _ _ hw1 hwb, map_add, HahnSeries.coeff_add]
      have e1 := prodMulDistribHprod (2 * g + 1) w (by omega) (by omega) (by exact_mod_cast hwb)
      have e2 := prodMulDistribHprod h ((w : ℤ) + h - (2 * g + 1)) (by omega) (by omega)
        (by have : (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) := by exact_mod_cast hwb
            omega)
      simp only [MvPolynomialPolynomialConstBallData.c] at e1 e2
      rw [show (w : ℤ) + h - (2 * g + 1) - (h : ℕ) = (w : ℤ) - ((2 * g + 1 : ℕ) : ℤ) by push_cast; ring] at e2
      rw [e1, e2]
  have hallImpl : ∀ j, (coeffTerminationBy g (algebraMapIdentity hF hP g S t x) j).map ρ = C'.f j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · rw [inrReduceIteEq _ hj]
      unfold algebraMapIdentity
      by_cases h0 : j = 0
      · subst h0; simp only [↓reduceIte]; rw [hvImpl.one]; ext n; simp [HahnSeries.coeff_one]
      simp only [h0, ↓reduceIte]
      by_cases hjSImpl : j ∈ S
      · simp only [hjSImpl, ↓reduceIte]; rw [hvImpl.zero j (hOrderDistinct ▸ hjSImpl)]; ext n; simp
      simp only [hjSImpl, ↓reduceIte]
      by_cases hj2 : j < 2 * g
      · simp only [hj2, ↓reduceIte]
        rw [← BaseChange.arithmeticGenusEq, map_sub, BaseChange.arithmeticGenusEq,
          BaseChange.arithmeticGenusEq, hlowImpl j (by omega) hj2 hjSImpl, hchain 1 (by omega)]
        ring
      · simp only [hj2, ↓reduceIte]
        rw [hchain _ (by omega)]
        congr 1; omega
    · replace hj : 4 * g + 1 < j := by omega
      rw [rangeIdentity_131 _ hg hj, rangeIdentity_227      C' hvImpl (show 4 * g ≤ j by omega), ← BaseChange.arithmeticGenusEq,
        map_sub, map_mul, map_sum]
      have e2 : BaseChange.toFunAlgebraMap ρ    (algebraMapIdentity hF hP g S t x (2 * g)) = C'.f (2 * g) := by
        rw [BaseChange.arithmeticGenusEq,         ← inrReduceIteEq (algebraMapIdentity hF hP g S t x) (show 2 * g ≤ 4 * g + 1 by omega)]
        exact ih _ (by omega)
      have e3Impl : BaseChange.toFunAlgebraMap ρ (coeffTerminationBy g (algebraMapIdentity hF hP g S t x) (j - 2 * g)) = C'.f (j - 2 * g) :=
        ih _ (by omega)
      rw [e2, e3Impl]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [BaseChange.arithmeticGenusEq, BaseChange.submoduleSystemIdentity_3, ih l (Finset.mem_range.1 hl), ← HahnSeries.map_coeff,
        ← BaseChange.arithmeticGenusEq, map_mul,  e3Impl, BaseChange.arithmeticGenusEq,
        ← inrReduceIteEq (algebraMapIdentity hF hP        g S t x) (show 2 * g ≤ 4 * g + 1 by omega), ih _ (by omega)]
  obtain ⟨hBeforeIdentity, f'⟩ := C'
  simp only at hOrderDistinct hallImpl
  subst hOrderDistinct
  simp only [aevalEqAlgebraMap, MvPolynomialPolynomialConstBallData.map]
  congr 1
  funext j
  exact hallImpl j

section Bounds
open SmallIsDomainCondition.ZifyFactorialLeTheory

private theorem nBound_18 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) (n : ℕ) : ν (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : R) + 1) ≤ ν (n : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

private theorem smallLePow_5 (ν : RingSeminorm R) (h1 : ν 1 ≤ 1) {g : ℕ} {t : R} (hLe_124 : ν t ≤ 2)
    (a : ℕ) : ν (smallInProof_4 g t a) ≤ 2 ^ ex^[5] g := by
  unfold smallInProof_4
  have hn : small g / a ≤ small g := Nat.div_le_self _ _
  have hs := smallLePow_4 g
  have h5 : 2 * ex^[4] g + 1 ≤ ex^[5] g := by
    rw [Function.iterate_succ_apply']
    exact addBound_78 _
  have hlt : ex^[5] g < 2 ^ ex^[5] g := Nat.lt_two_pow_self
  have key : ((small g / a : ℕ) : ℝ) * 2 ≤ 2 ^ ex^[5] g := by
    have : (small g / a) * 2 ≤ 2 ^ ex^[5] g := by omega
    exact_mod_cast this
  calc ν (((small g / a : ℕ) : R) * t) ≤ ν ((small g / a : ℕ) : R) * ν t := map_mul_le_mul ν _ _
    _ ≤ ((small g / a : ℕ) : ℝ) * 2 :=
      mul_le_mul (nBound_18 ν h1 _) hLe_124 (apply_nonneg ν _) (Nat.cast_nonneg _)
    _ ≤ 2 ^ ex^[5] g := key

private theorem xLePow (hb : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : Bd ν s y)
    (hs : s ≤ s') : Bd ν s' y :=
  ((hb R ν h1).2.1 s y h).1 s' hs

private theorem normSubLeAddLeAdd (hb : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩} (hs : 1 ≤ s)
    (hy : Bd ν s y) (hz : Bd ν s z) : Bd ν (2 * s) (y - z) := by
  have hz' : Bd ν s (-z) := ((hb R ν h1).2.1 s z hz).2.1
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ 2 ^ s := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := (hb R ν h1).2.2.1 (Fin 2) Finset.univ ![y, -z] s hcard (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using this

private theorem rangeSingle_2 (hb : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {b M s : ℕ} (c : ℕ → R)
    (hbs : b ≤ s) (hM : M + 1 ≤ 2 ^ s) (hc : ∀ w, ν (c w) ≤ 2 ^ s) : Bd ν (2 * s) (rangeSingle b M c) := by
  unfold rangeSingle
  refine (hb R ν h1).2.2.1 ℕ (Finset.range (M + 1)) _ s (by simpa using hM) fun w _ => ?_
  refine (hb R ν h1).1 s _ _ (by omega) ?_
  split_ifs
  · exact h1.trans (one_le_pow₀ (by norm_num))
  · exact hc w

private theorem hformMvPolynomial (hb : SmoothHypersurfacesEffectiveForm) (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {a b : ℕ} {ta : R} {y u : R⸨X⸩}
    (ha : 0 < a) (hb' : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : CoeffCondition_2 a y) (hu : CoeffCondition_2 b u)
    {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {s : ℕ} (habs : a * b ≤ s) (htsImpl : ν ta ≤ 2 ^ s) (hysImpl : Bd ν s y)
    (hus : Bd ν s u) : Bd ν (ex^[6] s) (coeffConditionMvPolynomial_6 hF hP a b ta y u) := by
  have hform := mvPolynomialInProof_515 hF ha hb' hab hy hu
  have hcoeff := ((hF R a b y u ha hb' hab hy hu).2 _ hform).2.2 ν s h1 hysImpl hus habs
  have hspec := coeffConditionMvPolynomial_2 hF hP ha hb' hab ht hy hu
  have hle : s ≤ ex^[3] s := le_trans (Nat.le_add_left s 3) (addLePow_66 3 s)
  have := (hP R a b ta y (mvPolynomialInProof_617 hF a b y u) ha hb' ht hy hform.1).2 _ ν (ex^[3] s) hspec.1 hspec.2 h1
    (htsImpl.trans (pow_le_pow_right₀ (by norm_num) hle)) (xLePow hb h1 hysImpl hle) (habs.trans hle) hcoeff
  rwa [show 6 = 3 + 3 from rfl, Function.iterate_add_apply]

private theorem rangeSingle_3 (hb : SmoothHypersurfacesEffectiveForm) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) {g b : ℕ} (c : ℕ → R)
    (hbg : b ≤ 4 * g + 2) (hc : ∀ w, ν (c w) ≤ 4) : Bd ν (ex^[3] g) (rangeSingle b ((4 * g + 2) ^ 2) c) := by
  have hsq := powBoundInProof_891 g
  have hself : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hgeImpl : 2 ≤ ex^[2] g := le_trans (by omega) (addLePow_66 2 g)
  have hpowImpl : ex^[2] g < 2 ^ ex^[2] g := Nat.lt_two_pow_self
  refine xLePow hb h1 (rangeSingle_2 hb h1 (s := ex^[2] g) c (by omega) (by omega) fun w => ?_) ?_
  · calc ν (c w) ≤ 4 := hc w
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ex^[2] g := pow_le_pow_right₀ (by norm_num) hgeImpl
  · rw [Function.iterate_succ_apply' ex 2 g]
    have := addBound_78 (ex^[2] g)
    omega

private theorem addBoundPowBound (hb : SmoothHypersurfacesEffectiveForm) (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {g : ℕ} {t : R} {x : ℕ × ℤ → R} (hg : 0 < g)
    (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (hLe_124 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) {k : ℕ}
    (hk : k ≤ 2 * g + 1) : Bd ν (ex^[6 * k + 7] g) (differentialEqAevalAeval hF hP g t x k) := by
  induction k with
  | zero =>
    have : 2 * g + 1 ≤ ex^[7] g := (addBound_78 g).trans (powBoundInProof_944 (by norm_num : 1 ≤ 7) g)
    refine (hb R ν h1).1 _ _ _ ?_ (h1.trans (one_le_pow₀ (by norm_num)))
    simp only [Nat.mul_zero, Nat.zero_add]
    push_cast
    omega
  | succ k ih =>
    have hsq := powBoundInProof_891 g
    have hA : ex^[3] g ≤ ex^[6 * k + 7] g := powBoundInProof_944 (by omega) g
    have h2 : ex^[2] g ≤ ex^[6 * k + 7] g := powBoundInProof_944 (by omega) g
    have h5 : ex^[5] g ≤ ex^[6 * k + 7] g := powBoundInProof_944 (by omega) g
    have aevalEqEvalEval := rangeSingle_3 hb h1 (g := g) (b := 2 * g + k + 1) (fun w => x (2 * g + k + 1, w))
      (by omega) fun w => (hx _).trans (by norm_num)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ ex^[6 * k + 7] g :=
      calc (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ = (4 * g + 2) ^ 2 := (pow_two _).symm
        _ ≤ ex^[6 * k + 7] g := hsq.trans h2
    have oneLeExpExp := hformMvPolynomial hb hF hP (a := 2 * g + k) (b := 2 * g + k + 1) (by omega) (by omega)
      (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (smallEqOne_2 ht (by omega) (by omega))
      (coeffCondition_34 hF hP x hg ht (by omega)) (coeffConditionRangeSingle _ _ _) h1 hab
      ((smallLePow_5 ν h1 hLe_124 _).trans (pow_le_pow_right₀ (by norm_num) h5)) (ih (by omega))
      (xLePow hb h1 aevalEqEvalEval hA)
    rw [show 6 * (k + 1) + 7 = 6 + (6 * k + 7) by ring, Function.iterate_add_apply]
    exact oneLeExpExp

private theorem powBoundH1 (hb : SmoothHypersurfacesEffectiveForm) (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {g : ℕ} {t : R} {x : ℕ × ℤ → R}
    (hg : 0 < g) (ht : small g * t = 1) {ν : RingSeminorm R} (h1 : ν 1 ≤ 1) (hLe_124 : ν t ≤ 2)
    (hx : ∀ p, ν (x p) ≤ 2) (h : ℕ) :
    Bd ν (ex^[14] g) (smallRangeSingle hF hP g t x h - differentialEqAevalAeval hF hP g t x 1) := by
  have hsq := powBoundInProof_891 g
  have h0 := addBoundPowBound hb hF hP hg ht h1 hLe_124 hx (k := 0) (by omega)
  have h1Impl := addBoundPowBound hb hF hP hg ht h1 hLe_124 hx (k := 1) (by omega)
  have aevalEqEvalEval := rangeSingle_3 hb h1 (g := g) (b := 2 * g + 1)
    (fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1))) (by omega) fun w =>
      (map_add_le_add ν _ _).trans (by linarith [hx (2 * g + 1, w), hx (h, (w : ℤ) + h - (2 * g + 1))])
  have hab : 2 * g * (2 * g + 1) ≤ ex^[7] g :=
    calc 2 * g * (2 * g + 1) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (4 * g + 2) ^ 2 := (pow_two _).symm
      _ ≤ ex^[7] g := hsq.trans (powBoundInProof_944 (by norm_num) g)
  have oneLeExpExp := hformMvPolynomial hb hF hP (a := 2 * g) (b := 2 * g + 1) (by omega) (by omega)
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)) (smallEqOne_2 ht (by omega) (by omega))
    (coeffCondition_34 hF hP x hg ht (k := 0) (by omega)) (coeffConditionRangeSingle _ _ _) h1 hab
    ((smallLePow_5 ν h1 hLe_124 _).trans (pow_le_pow_right₀ (by norm_num) (powBoundInProof_944 (by omega) g)))
    h0 (xLePow hb h1 aevalEqEvalEval (powBoundInProof_944 (by omega) g))
  have hPolynomialIdentity_9 : Bd ν (ex^[13] g) (smallRangeSingle hF hP g t x h) := by
    rw [show 13 = 6 + 7 from rfl, Function.iterate_add_apply]
    exact oneLeExpExp
  have hs : 1 ≤ ex^[13] g := le_trans (by omega) (addLePow_66 13 g)
  refine xLePow hb h1 (normSubLeAddLeAdd hb h1 hs hPolynomialIdentity_9 h1Impl) ?_
  rw [Function.iterate_succ_apply' ex 13 g]
  have := addBound_78 (ex^[13] g)
  omega

private theorem strongInductionOnUnfold (hb : SmoothHypersurfacesEffectiveForm) (hF : ArithmeticFixedDegreeCarrier_3) (hP : MvPolynomialCoeffConditionCondition) {g : ℕ} {S : Finset ℕ} {t : R}
    {x : ℕ × ℤ → R} (hg : 0 < g) (ht : small g * t = 1) (ν : RingSeminorm R) (h1 : ν 1 ≤ 1)
    (hLe_124 : ν t ≤ 2) (hx : ∀ p, ν (x p) ≤ 2) (j : ℕ) :
    Bd ν (ex^[20 * (g + j + 1)] g) ((aevalEqAlgebraMap hF hP g S t x).f j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  show Bd ν _ (coeffTerminationBy g (algebraMapIdentity hF hP g S t x) j)
  by_cases hj : j ≤ 4 * g + 1
  · rw [inrReduceIteEq _ hj]
    unfold algebraMapIdentity
    split_ifs with h0 hjSImpl hlowImpl
    · rw [← HahnSeries.single_zero_one]
      exact (hb R ν h1).1 _ _ _ (by simp) (h1.trans (one_le_pow₀ (by norm_num)))
    · refine ⟨fun n _ => by simp, fun w => ?_⟩
      simp only [HahnSeries.coeff_zero, map_zero]
      positivity
    · exact xLePow hb h1 (powBoundH1 hb hF hP hg ht h1 hLe_124 hx j) (powBoundInProof_944 (by omega) g)
    · exact xLePow hb h1 (addBoundPowBound hb hF hP hg ht h1 hLe_124 hx (k := j - 2 * g) (by omega))
        (powBoundInProof_944 (by omega) g)
  · rw [rangeIdentity_131 _ hg (by omega)]
    set B := algebraMapIdentity hF hP g S t x
    set S' := ex^[20 * (g + j)] g with hS'
    have hT : ∀ l < j, Bd ν S' (coeffTerminationBy g B l) := fun l hl =>
      xLePow hb h1 (ih l hl) (powBoundInProof_944 (by omega) g)
    have hB2 : Bd ν S' (B (2 * g)) := by
      rw [← inrReduceIteEq B (by omega : 2 * g ≤ 4 * g + 1)]
      exact hT _ (by omega)
    have hP' : Bd ν (2 * S' + 1) (B (2 * g) * coeffTerminationBy g B (j - 2 * g)) :=
      ((hb R ν h1).2.1 S' _ hB2).2.2.2.2.1 _ (hT _ (by omega))
    set S2Impl := ex (2 * S' + 1) with hS2
    have hcoefImpl : ∀ l : ℕ, ν ((B (2 * g) * coeffTerminationBy g B (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ S2Impl := fun l =>
      ((hb R ν h1).2.1 _ _ hP').2.2.2.2.2 _ (by omega)
    have hlt := sStrictBound (2 * S' + 1)
    have hBaseChange_10 : S' ≤ S2Impl := by omega
    have htermImpl : ∀ l ∈ Finset.range j, Bd ν (2 * S2Impl)
        ((B (2 * g) * coeffTerminationBy g B (j - 2 * g)).coeff (-(l : ℤ)) • coeffTerminationBy g B l) := fun l hl =>
      ((hb R ν h1).2.1 S2Impl _ (xLePow hb h1 (hT l (Finset.mem_range.1 hl)) hBaseChange_10)).2.2.2.1 _ (hcoefImpl l)
    have hLeTransIdentity_161 : j ≤ S' := le_trans (by omega) (addLePow_66 (20 * (g + j)) g)
    have hpowImpl : 2 * S2Impl < 2 ^ (2 * S2Impl) := Nat.lt_two_pow_self
    have hsum := (hb R ν h1).2.2.1 ℕ (Finset.range j) _ (2 * S2Impl) (by simp; omega) htermImpl
    have hdiff := normSubLeAddLeAdd hb h1 (s := 2 * (2 * S2Impl)) (by omega) (xLePow hb h1 hP' (by omega)) hsum
    refine xLePow hb h1 hdiff ?_
    have e1 : 8 * S2Impl ≤ ex S2Impl := mulBoundInProof_118 S2Impl
    have e2 : ex S2Impl ≤ ex^[3] S' :=
      monotoneInProof_37 (monotoneInProof_37 (addBound_78 S'))
    have e3Impl : ex^[3] S' ≤ ex^[20 * (g + j + 1)] g := by
      rw [show 20 * (g + j + 1) = 20 + 20 * (g + j) by ring, Function.iterate_add_apply]
      exact powBoundInProof_944 (by norm_num) S'
    omega

end Bounds

theorem arithmeticGenus_4 : ArithmeticGenusCondition_16 := by
  intro hs hb hF hP R _ g S t x hg hS ht
  exact ⟨aevalEqAlgebraMap hF hP g S t x, rfl, fun R' _ ρ => ⟨hchainBaseChange (arithmeticGenus_13 hF hP x hg hS ht) ρ,
    fun C' hd hvImpl hn hOrderDistinct hc => coeffConditionCoeffConditionEq hs hF hP hg ht ρ C' hd hvImpl hn hOrderDistinct hc⟩,
    fun ν h1 hLe_124 hx j => strongInductionOnUnfold hb hF hP hg ht ν h1 hLe_124 hx j⟩

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
