import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveCells.ArithmeticGenus3

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
open NormalForms IterateZeroApplyMonotoneNatOfLeTheory

private def rangeIccImage (g : ℕ) (S : Finset ℕ) (B : ℕ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  ((rangeIccInProof g).image fun q => (0, q.1, 0, q.2)) ∪
  (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
    fun p => (1, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image fun p => (2, p.1, p.2, 0)) ∪
  (((Finset.range (2 * g)).filter fun h => h ∉ S).image fun h => (3, h, 0, 0)) ∪
  ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
    fun p => (4, p.1, p.2.1, p.2.2))

private theorem cardLePow_68 {g : ℕ} {S : Finset ℕ} (hS : CardCondition_8 g S) {B : ℕ}
    (hB : (4 * g + 2) ^ 2 ≤ B) : (rangeIccImage g S B).card ≤ 5 * ((4 * g + 2) ^ 2 * (2 * B + 1)) := by
  have hsq : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hM : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h0 : ((rangeIccInProof g).image fun q => ((0 : ℕ), q.1, (0 : ℕ), q.2)).card ≤
      (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [rangeIccInProof, Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    calc (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) ≤ (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (4 * g + 2) * (4 * g + 2) * (2 * B + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = (4 * g + 2) ^ 2 * (2 * B + 1) := by ring
  have h1 : (((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2)).filter fun p => p.1 ∉ S ∧ p.2 ∉ S).image
      fun p => ((1 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range]
    rw [← pow_two]
    exact hM
  have h2 : (((Finset.range (2 * g) ×ˢ S).filter fun p => p.1 < p.2).image
      fun p => ((2 : ℕ), p.1, p.2, (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, Finset.card_range, hS.1]
    nlinarith
  have h3 : (((Finset.range (2 * g)).filter fun h => h ∉ S).image
      fun h => ((3 : ℕ), h, (0 : ℕ), (0 : ℤ))).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_range]
    omega
  have h4 : ((Finset.range (4 * g + 2) ×ˢ Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(B : ℤ)) B).image
      fun p => ((4 : ℕ), p.1, p.2.1, p.2.2)).card ≤ (4 * g + 2) ^ 2 * (2 * B + 1) := by
    refine Finset.card_image_le.trans ?_
    have e : ((B : ℤ) + 1 - -(B : ℤ)) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [Finset.card_product, Finset.card_range, Int.card_Icc, e, Int.toNat_natCast]
    rw [pow_two, mul_assoc]
  unfold rangeIccImage
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _).trans ?_
  omega

private theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded a P) (hab : a ≤ b) :
    Bounded b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

variable {R : Type} [CommRing R] {g : ℕ}

private def coeffTop (C : MvPolynomialPolynomialConstBallData R g) (x : ℕ × ℤ → R) (ω : ℕ × ℕ × ℕ × ℤ) : R :=
  if ω.1 = 0 then C.c ω.2.1 ω.2.2.2 - x (ω.2.1, ω.2.2.2)
  else if ω.1 = 1 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ)) - if ω.2.2.1 = ω.2.1 then 1 else 0
  else if ω.1 = 2 then (C.f ω.2.1).coeff (-(ω.2.2.1 : ℤ))
  else if ω.1 = 3 then (C.f (C.top + 2 * g - ω.2.1)).coeff (-(C.top : ℤ))
  else (C.sumMemSubmodule_2 ω.2.1 ω.2.2.1).coeff ω.2.2.2

private theorem coeffLePow_10 (hAlgebraMapIdentity_8 : SmoothHypersurfacesEffectiveForm) (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (hg : 0 < g) (S : Finset ℕ)
    (hS : CardCondition_8 g S) (C : MvPolynomialPolynomialConstBallData R g) (hCS : C.cardLeDistBound = S) (x : ℕ × ℤ → R) (hx : ∀ p, ν (x p) ≤ 2)
    (hf : ∀ j, Bd ν (ex^[20 * (g + j + 1)] g) (C.f j)) :
    (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(arithmeticGenus g : ℤ), (C.sumMemSubmodule_2 i j).coeff n = 0) ∧
    ∀ ω ∈ rangeIccImage g S (arithmeticGenus g), ν (coeffTop C x ω) ≤ 2 ^ (ex (arithmeticGenus g) + 1) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hAlgebraMapIdentity_8 R ν hν
  have rEqZero : ∀ j ≤ 8 * g + 2, Bd ν (ex^[20 * (9 * g + 3)] g) (C.f j) := fun j hj =>
    (hy _ _ (hf j)).1 _ (monotoneGtPow_4 g (by omega))
  have hsq : (4 * g + 2) ^ 2 ≤ ex^[20 * (9 * g + 3)] g := powBoundInProof_333 g
  have hB : arithmeticGenus g = 8 * ex (ex (ex^[20 * (9 * g + 3)] g)) := rfl
  rw [hB]
  generalize ex^[20 * (9 * g + 3)] g = s0 at rEqZero hsq ⊢
  have hSubNeSubNeZero : 2 * s0 + 1 ≤ ex s0 := addBound_78 s0
  have hUnionIdentity : 2 * ex s0 + 1 ≤ ex (ex s0) := addBound_78 _
  have hLogIdentity_48 : ex s0 ≤ ex (8 * ex (ex s0)) := monotoneInProof_8 (by omega)
  have h1B : 1 ≤ ex (8 * ex (ex s0)) := by have := addBound_78 (8 * ex (ex s0)); omega
  generalize algebraMapInProof_155 : ex (8 * ex (ex s0)) = eB at hLogIdentity_48 h1B ⊢
  generalize memUnionLeft_4 : ex (ex s0) = s2 at hUnionIdentity algebraMapInProof_155 ⊢
  have hprodImpl : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, Bd ν (ex s0) (C.f i * C.f j) := fun i hi j hj =>
    (hy _ _ ((hy _ _ (rEqZero i (by omega))).2.2.2.2.1 _ (rEqZero j (by omega)))).1 _ hSubNeSubNeZero
  have hpc : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ l : ℕ, ν ((C.f i * C.f j).coeff (-(l : ℤ))) ≤ 2 ^ s2 :=
    fun i hi j hj l => memUnionLeft_4 ▸ (hy _ _ (hprodImpl i hi j hj)).2.2.2.2.2 _ (by omega)
  have hcard : 8 * g + 3 ≤ 2 ^ (2 * s2) := by
    have h1 : s2 < 2 ^ s2 := Nat.lt_two_pow_self
    have h2 : 2 ^ s2 ≤ 2 ^ (2 * s2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hrestImpl : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, Bd ν (8 * s2) (C.sumMemSubmodule_2 i j) := by
    intro i hi j hj
    have htermImpl : ∀ l ∈ Finset.range (8 * g + 3),
        Bd ν (2 * s2) ((C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := fun l hl =>
      (hy _ _ ((hy _ _ (rEqZero l (by simp at hl; omega))).1 s2 (by omega))).2.2.2.1 _ (hpc i hi j hj l)
    have hS2 := hsum ℕ (Finset.range (8 * g + 3)) _ (2 * s2) (by simpa using hcard) htermImpl
    have hP : Bd ν (4 * s2) (C.f i * C.f j) := (hy _ _ (hprodImpl i hi j hj)).1 _ (by omega)
    have hN : Bd ν (4 * s2) (-∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l) := by
      have := (hy _ _ hS2).2.1
      rwa [show 2 * (2 * s2) = 4 * s2 by ring] at this
    have h2 := hsum (Fin 2) Finset.univ ![C.f i * C.f j, -∑ l ∈ Finset.range (8 * g + 3),
      (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l] (4 * s2)
      (by simp; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 4 * s2)))
      (by
        intro k _
        fin_cases k
        · exact hP
        · exact hN)
    have : 2 * (4 * s2) = 8 * s2 := by ring
    rw [this, Fin.sum_univ_two] at h2
    simpa [MvPolynomialPolynomialConstBallData.sumMemSubmodule_2, sub_eq_add_neg] using h2
  refine ⟨fun i hi j hj n hn => (hrestImpl i hi j hj).1 n (by exact_mod_cast hn), ?_⟩
  have h2B : (2 : ℝ) ≤ 2 ^ eB := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ eB := pow_le_pow_right₀ (by norm_num) h1B
  have hcoImpl : ∀ j ≤ 4 * g + 1, ∀ n : ℤ, n ≤ s0 → ν ((C.f j).coeff n) ≤ 2 ^ eB :=
    fun j hj n hn => ((hy _ _ (rEqZero j (by omega))).2.2.2.2.2 n hn).trans
      (pow_le_pow_right₀ (by norm_num) hLogIdentity_48)
  have hpowImpl : (2 : ℝ) ^ (eB + 1) = 2 ^ eB + 2 ^ eB := by
    ring
  have htop : C.top < 2 * g := by
    unfold MvPolynomialPolynomialConstBallData.top
    rw [Finset.sup_lt_iff (by simp; omega)]
    intro i hi
    exact (hS.2 i (hCS ▸ hi)).2
  intro ω hω
  simp only [rangeIccImage, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc, rangeIccInProof] at hω
  rcases hω with (((⟨q, ⟨hq1Impl, hq2Impl⟩, rfl⟩ | ⟨p, ⟨⟨hp1, hp2⟩, -⟩, rfl⟩) | ⟨p, ⟨⟨hp1, -⟩, hp3⟩, rfl⟩) |
    ⟨h, ⟨hh, -⟩, rfl⟩) | ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
  · simp only [coeffTop, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [hpowImpl]
    gcongr
    · exact hcoImpl _ (by omega) _ (by
      have h : (4 * (g : ℤ) + 2) ^ 2 ≤ (s0 : ℤ) := by exact_mod_cast hsq
      have : (0 : ℤ) ≤ q.1 := by positivity
      linarith [hq2Impl.2])
    · exact (hx _).trans h2B
  · simp only [coeffTop, show (1 : ℕ) ≠ 0 from one_ne_zero, ite_false, ite_true]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [hpowImpl]
    gcongr
    · exact hcoImpl _ (by omega) _ (by omega)
    · split_ifs
      · exact hν.trans (by linarith)
      · rw [map_zero]; positivity
  · simp only [coeffTop, show (2 : ℕ) ≠ 0 from by norm_num, show (2 : ℕ) ≠ 1 from by norm_num, ite_false,
      ite_true]
    exact (hcoImpl _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [coeffTop, show (3 : ℕ) ≠ 0 from by norm_num, show (3 : ℕ) ≠ 1 from by norm_num,
      show (3 : ℕ) ≠ 2 from by norm_num, ite_false, ite_true]
    exact (hcoImpl _ (by omega) _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · simp only [coeffTop, show (4 : ℕ) ≠ 0 from by norm_num, show (4 : ℕ) ≠ 1 from by norm_num,
      show (4 : ℕ) ≠ 2 from by norm_num, show (4 : ℕ) ≠ 3 from by norm_num, ite_false]
    exact ((hy _ _ (hrestImpl _ (by omega) _ (by omega))).2.2.2.2.2 _ (by exact_mod_cast hp3.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

private def toFunMapOne_5 {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* K)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem arithmeticGenusEq_7 {K : Type} [CommRing K] (ρ : R →+* K) (y : R⸨X⸩) :
    toFunMapOne_5 ρ y = y.map ρ := rfl

private theorem arithmeticGenusEq_8 {K : Type} [CommRing K] (ρ : R →+* K) (a : R) (y : R⸨X⸩) :
    toFunMapOne_5 ρ (a • y) = ρ a • toFunMapOne_5 ρ y := by
  ext n
  simp [arithmeticGenusEq_7]

private theorem coeffMapMulEq {K : Type} [CommRing K] (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* K) (i j : ℕ) :
    (C.map ρ).sumMemSubmodule_2 i j = (C.sumMemSubmodule_2 i j).map ρ := by
  have hc : ∀ n, ((C.f i).map ρ * (C.f j).map ρ).coeff n = ρ ((C.f i * C.f j).coeff n) := fun n => by
    rw [← arithmeticGenusEq_7, ← arithmeticGenusEq_7, ← map_mul, arithmeticGenusEq_7, HahnSeries.map_coeff]
  show (C.f i).map ρ * (C.f j).map ρ - ∑ l ∈ Finset.range (8 * g + 3),
      ((C.f i).map ρ * (C.f j).map ρ).coeff (-(l : ℤ)) • (C.f l).map ρ = _
  conv_rhs => rw [MvPolynomialPolynomialConstBallData.sumMemSubmodule_2, ← arithmeticGenusEq_7, map_sub, map_sum, map_mul]
  simp only [arithmeticGenusEq_8]
  simp only [arithmeticGenusEq_7, hc]

private theorem coeffEqZero_60 {K : Type} [CommRing K] {y z : K⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge ijImpl.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem valueEqZero_900 (memUnionLeft_3 : NormedAddCommGroupInnerProduct_4) {K : Type} [Field K] (C : MvPolynomialPolynomialConstBallData K g) (hV : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial)
    {i j : ℕ} (hi : i ≤ 4 * g + 1) (hj : j ≤ 4 * g + 1) : C.sumMemSubmodule_2 i j = 0 := by
  have hlowImpl : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [MvPolynomialPolynomialConstBallData.c] using this
  have hmem : C.f i * C.f j ∈ C.ring :=
    C.ring.mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Algebra.subset_adjoin (Set.mem_range_self j))
  have hexpImpl := ((memUnionLeft_3.genusInProof K g C hV).1 _).1 hmem
  have hprodImpl := coeffEqZero_60 (hlowImpl i) (hlowImpl j)
  unfold MvPolynomialPolynomialConstBallData.sumMemSubmodule_2
  rw [sub_eq_zero]
  conv_lhs => rw [hexpImpl]
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l = 0
  rw [hprodImpl _ (by omega), zero_smul]

private theorem coeffTopIffIsForm (memUnionLeft_3 : NormedAddCommGroupInnerProduct_4) (hTB : LamIdentityAbcStatementCondition) (hTr : CoeffIsAdmissibleCondition) {L : Type} [Field L]
    (hg : 0 < g) {S : Finset ℕ} (hS : CardCondition_8 g S) (C : MvPolynomialPolynomialConstBallData R g) (hCS : C.cardLeDistBound = S) (x : ℕ × ℤ → R) (ρ : R →+* L)
    (hT : (C.map ρ).AnalyticAtSubringCondition)
    (hu : ∀ C' : MvPolynomialPolynomialConstBallData L g, C'.IsAdmissibleImpl → C'.SubMatrixLowRelEqCases → C'.cardLeDistBound = S → (∀ p ∈ rangeIccInProof g, C'.c p.1 p.2 = ρ (x p)) →
      C.map ρ = C')
    (hlowImpl : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, ∀ n < -(arithmeticGenus g : ℤ), (C.sumMemSubmodule_2 i j).coeff n = 0) :
    (∀ ω ∈ rangeIccImage g S (arithmeticGenus g), ρ (coeffTop C x ω) = 0) ↔
      ∃ C' : MvPolynomialPolynomialConstBallData L g, C'.IsFormImpl S ∧ ∀ p ∈ rangeIccInProof g, C'.c p.1 p.2 = ρ (x p) := by
  classical
  have hDf : ∀ j n, ((C.map ρ).f j).coeff n = ρ ((C.f j).coeff n) := fun j n => by simp [MvPolynomialPolynomialConstBallData.map]
  have hc : ∀ j w, (C.map ρ).c j w = ρ (C.c j w) := fun j w => hDf j _
  have hDr : ∀ i j n, ((C.map ρ).sumMemSubmodule_2 i j).coeff n = ρ ((C.sumMemSubmodule_2 i j).coeff n) := fun i j n => by
    rw [coeffMapMulEq]; simp
  have hCastSuccIdentity : (C.map ρ).cardLeDistBound = S := hCS
  have m0 : ∀ q ∈ rangeIccInProof g, ((0, q.1, 0, q.2) : ℕ × ℕ × ℕ × ℤ) ∈ rangeIccImage g S (arithmeticGenus g) :=
    fun q hq => by
      unfold rangeIccImage
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)))
      exact Finset.mem_image_of_mem _ hq
  have m1 : ∀ j < 4 * g + 2, ∀ i < 4 * g + 2, j ∉ S → i ∉ S →
      ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ rangeIccImage g S (arithmeticGenus g) := fun j hj i hi hjSImpl hiS => by
    unfold rangeIccImage
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hi, hjSImpl, hiS], rfl⟩
  have prodEqMul : ∀ j < 2 * g, ∀ i ∈ S, j < i →
      ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) ∈ rangeIccImage g S (arithmeticGenus g) := fun j hj i hiS hji => by
    unfold rangeIccImage
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨(j, i), by simp [hj, hiS, hji], rfl⟩
  have maxLeMaxRightMap : ∀ k < 2 * g, k ∉ S → ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) ∈ rangeIccImage g S (arithmeticGenus g) :=
    fun k hk hkS => by
      unfold rangeIccImage
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨k, by simp [hk, hkS], rfl⟩
  have modelInProof : ∀ i < 4 * g + 2, ∀ j < 4 * g + 2, ∀ n : ℤ, -(arithmeticGenus g : ℤ) ≤ n → n ≤ arithmeticGenus g →
      ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) ∈ rangeIccImage g S (arithmeticGenus g) := fun i hi j hj n hn1 hn2 => by
    unfold rangeIccImage
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(i, j, n), by simp [hi, hj, hn1, hn2], rfl⟩
  have v0 : ∀ a b, coeffTop C x ((0, a, 0, b) : ℕ × ℕ × ℕ × ℤ) = C.c a b - x (a, b) := fun a b => by
    simp [coeffTop]
  have v1 : ∀ j i, coeffTop C x ((1, j, i, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0 := fun j i => by simp [coeffTop]
  have v2 : ∀ j i, coeffTop C x ((2, j, i, 0) : ℕ × ℕ × ℕ × ℤ) = (C.f j).coeff (-(i : ℤ)) := fun j i => by
    simp [coeffTop]
  have v3 : ∀ k, coeffTop C x ((3, k, 0, 0) : ℕ × ℕ × ℕ × ℤ) =
      (C.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) := fun k => by simp [coeffTop]
  have gLePow : ∀ i j n, coeffTop C x ((4, i, j, n) : ℕ × ℕ × ℕ × ℤ) = (C.sumMemSubmodule_2 i j).coeff n := fun i j n => by
    simp [coeffTop]
  constructor
  · intro h
    have h0 : ∀ q ∈ rangeIccInProof g, (C.map ρ).c q.1 q.2 = ρ (x q) := fun q hq => by
      have := h _ (m0 q hq)
      rw [v0, map_sub, sub_eq_zero] at this
      rw [hc]; exact this
    have h1 : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ (C.map ρ).cardLeDistBound → i ∉ (C.map ρ).cardLeDistBound →
        ((C.map ρ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := fun j hj i hi hjSImpl hiS => by
      rw [hCastSuccIdentity] at hjSImpl hiS
      have := h _ (m1 j (by omega) i (by omega) hjSImpl hiS)
      rw [v1, map_sub, sub_eq_zero] at this
      rw [hDf, this]
      split_ifs <;> simp
    have h2 : ∀ j < 2 * g, ∀ i ∈ S, j < i → ((C.map ρ).f j).coeff (-(i : ℤ)) = 0 := fun j hj i hiS hji => by
      have := h _ (prodEqMul j hj i hiS hji)
      rw [v2] at this
      rw [hDf, this]
    have h4 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.map ρ).sumMemSubmodule_2 i j = 0 := by
      intro i hi j hj
      by_contra hNeInProof
      have hordImpl := hTB L g (C.map ρ) hg hT i hi j hj
      have hB : (ex (ex (4 * g)) : ℤ) ≤ arithmeticGenus g := by exact_mod_cast mulBoundInProof_260 g
      have hnz : ((C.map ρ).sumMemSubmodule_2 i j).coeff ((C.map ρ).sumMemSubmodule_2 i j).order ≠ 0 :=
        fun h0 => hNeInProof (HahnSeries.coeff_order_eq_zero.1 h0)
      set o := ((C.map ρ).sumMemSubmodule_2 i j).order with ho
      apply hnz
      rw [hDr]
      rcases lt_or_ge o (-(arithmeticGenus g : ℤ)) with hl | hl
      · rw [hlowImpl i hi j hj _ hl, map_zero]
      · have := h _ (modelInProof i (by omega) j (by omega) o hl (by omega))
        rw [gLePow] at this
        exact this
    have hV : (C.map ρ).IsAdmissibleImpl := hTr L g (C.map ρ) hg (by rw [hCastSuccIdentity]; exact hS) hT h1 h4
    have hE : (C.map ρ).ValuationSubringMvPolynomial := by
      intro j w hw
      by_cases hOrderEqBy : j ∈ (C.map ρ).cardLeDistBound
      · rw [MvPolynomialPolynomialConstBallData.c, hV.zero j hOrderEqBy]; rfl
      obtain ⟨i, hi⟩ : ∃ i : ℕ, w - (j : ℤ) = -(i : ℤ) := ⟨(j - w).toNat, by omega⟩
      have hji : j < i := by omega
      rw [MvPolynomialPolynomialConstBallData.c, hi]
      by_cases hig : i ∈ (C.map ρ).cardLeDistBound
      · have hiS : i ∈ S := hCastSuccIdentity ▸ hig
        exact h2 j (by have := (hS.2 i hiS).2; omega) i hiS hji
      · rw [hV.mvPolynomialEqCoeff j hOrderEqBy i hig]
        simp [show i ≠ j by omega]
    have hN : (C.map ρ).SubMatrixLowRelEqCases := by
      refine ⟨hT.base.2.2, fun k hk hKLeG => ?_⟩
      have := h _ (maxLeMaxRightMap k hk (hCastSuccIdentity ▸ hKLeG))
      rw [v3] at this
      show ((C.map ρ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
      rw [hDf, this]
    exact ⟨C.map ρ, ⟨hV, hE, hN, hCastSuccIdentity⟩, h0⟩
  · rintro ⟨C', ⟨hV', hEImpl, hN', hg'⟩, hc'⟩
    have hD := hu C' hV' hN' hg' hc'
    intro ω hω
    simp only [rangeIccImage, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc] at hω
    rcases hω with ((((⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨p, hp, rfl⟩)
    · rw [v0, map_sub, ← hc, hD, hc' q hq, sub_self]
    · rw [v1, map_sub, ← hDf, hD, hV'.mvPolynomialEqCoeff _ (by rw [hg']; exact hp.2.1) _ (by rw [hg']; exact hp.2.2)]
      split_ifs <;> simp
    · rw [v2, ← hDf, hD]
      have := hEImpl p.1 ((p.1 : ℤ) - p.2) (by omega)
      simpa [MvPolynomialPolynomialConstBallData.c] using this
    · rw [v3, ← hDf, show C.top = (C.map ρ).top from rfl, hD]
      exact hN'.2 k hk.1 (by rw [hg']; exact hk.2)
    · rw [gLePow, ← hDr, hD, valueEqZero_900 memUnionLeft_3 C' hV' hEImpl (by omega) (by omega)]
      rfl

theorem idealMvPolynomial_31 : ArithmeticGenusCondition_11 := by
  intro memUnionLeft_3 intermediateFieldInProof_132 hAlgebraMapIdentity_8 hPCImpl hTB hTr g N S co hg hS hinj hcoImpl
  classical
  set I : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {MvPolynomial.C (small g : ℤ) * X none - 1} with hI
  let γ : Option (Fin N) → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun o => Ideal.Quotient.mk I (X o)
  have hγ : ∀ P, aeval γ P = Ideal.Quotient.mk I P := by
    intro P
    have h : (aeval γ : MvPolynomial (Option (Fin N)) ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
      MvPolynomial.algHom_ext fun o => by simp [γ]
    rw [h]
    rfl
  have hsurj : Function.Surjective (aeval γ : MvPolynomial (Option (Fin N)) ℤ → _ ⧸ I) := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, hγ P⟩
  have ht : (small g : MvPolynomial (Option (Fin N)) ℤ ⧸ I) * γ none = 1 := by
    have h : MvPolynomial.C (small g : ℤ) * X none - 1 ∈ I := Ideal.subset_span rfl
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, sub_eq_zero] at h
    simpa using h
  let xR : ℕ × ℤ → MvPolynomial (Option (Fin N)) ℤ ⧸ I := fun q =>
    if h : q ∈ Set.range co then γ (some h.choose) else 0
  have hxR : ∀ p, xR (co p) = γ (some p) := by
    intro p
    have h : co p ∈ Set.range co := ⟨p, rfl⟩
    simp only [xR, h, ↓reduceDIte]
    rw [hinj h.choose_spec]
  obtain ⟨C, hCS, hmapImpl, hbdImpl⟩ := hPCImpl _ g S (γ none) xR hg hS ht
  obtain ⟨ν, onePoint_30, hHliftNorm, hlift⟩ := intermediateFieldInProof_132.1 _ (Option (Fin N)) γ hsurj
  have hMulLeSub : ∀ p, ν (xR p) ≤ 2 := by
    intro p
    simp only [xR]
    split_ifs
    · exact hHliftNorm _
    · simp
  obtain ⟨hlowImpl, hvalImpl⟩ := coeffLePow_10 hAlgebraMapIdentity_8 ν onePoint_30 hg S hS C hCS xR hMulLeSub (hbdImpl ν onePoint_30 (hHliftNorm none) hMulLeSub)
  set Ω := rangeIccImage g S (arithmeticGenus g)
  have hself : ∀ n, n ≤ ex n := fun n => by have := addBound_78 n; omega
  have hcard : Ω.card ≤ powLeAck_2 g := by
    refine (cardLePow_68 hS ?_).trans (powBoundInProof_368 hg)
    refine (powBoundInProof_333 g).trans ((hself _).trans ((hself _).trans ?_))
    unfold arithmeticGenus
    omega
  have hQ : ∀ ω, ∃ Q : MvPolynomial (Option (Fin N)) ℤ, ω ∈ Ω →
      Bounded (ex (arithmeticGenus g) + 2) Q ∧ aeval γ Q = coeffTop C xR ω := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨Q, hQ1Impl, hQ2Impl⟩ := hlift _ _ (hvalImpl ω h)
      exact ⟨Q, fun _ => ⟨hQ1Impl, hQ2Impl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Q hQ using hQ
  have hP : ∀ ω, ∃ P : MvPolynomial (Fin N) ℤ, ω ∈ Ω →
      Bounded (powLeAck_2 g) P ∧ ∀ (L : Type) [CommRing L] (x : Fin N → L) (t : L), (small g : L) * t = 1 →
        aeval x P = (small g : L) ^ (ex (arithmeticGenus g) + 2) * aeval (fun o : Option (Fin N) => o.elim t x) (Q ω) := by
    intro ω
    by_cases h : ω ∈ Ω
    · obtain ⟨P, hP1, hP2⟩ := intermediateFieldInProof_132.2 (Fin N) (small g) _ (Q ω) (hQ ω h).1
      exact ⟨P, fun _ => ⟨boundedDegree hP1 (smallBound_3 hg), fun L _ x t ht => hP2 L x t ht⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P hP using hP
  refine ⟨fun k => if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact (hP _ (Ω.equivFin.symm ⟨k.1, h⟩).2).1
    · exact ⟨by simp, by simp⟩
  intro L _ _ x
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hst : (small g : L) * (small g : L)⁻¹ = 1 := mul_inv_cancel₀ hs
  let ρ : (MvPolynomial (Option (Fin N)) ℤ ⧸ I) →+* L :=
    Ideal.Quotient.lift I (aeval fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x).toRingHom (by
      intro a ha
      rw [hI, Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      simp [hst])
  have hρ : ∀ F : MvPolynomial (Option (Fin N)) ℤ, ρ (aeval γ F) = aeval (fun o : Option (Fin N) => o.elim (small g : L)⁻¹ x) F := by
    intro F
    rw [hγ]
    rfl
  have aevalInProof_83 : ∀ p, ρ (xR (co p)) = x p := by
    intro p
    rw [hxR]
    have h := hρ (X (some p))
    rw [aeval_X, aeval_X] at h
    exact h
  have key : (∀ k : Fin (powLeAck_2 g), aeval x (if h : k.1 < Ω.card then P (Ω.equivFin.symm ⟨k.1, h⟩) else 0) = 0) ↔
      ∀ ω ∈ Ω, ρ (coeffTop C xR ω) = 0 := by
    have hω : ∀ ω ∈ Ω, (aeval x (P ω) = 0 ↔ ρ (coeffTop C xR ω) = 0) := by
      intro ω h
      rw [(hP ω h).2 L x _ hst, ← (hQ ω h).2, hρ, mul_eq_zero]
      simp [hs]
    constructor
    · intro hk ω h
      have hi := (Ω.equivFin ⟨ω, h⟩).2
      have := hk ⟨_, hi.trans_le hcard⟩
      simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
      exact (hω ω h).1 this
    · intro hk k
      split_ifs with h
      · exact (hω _ (Ω.equivFin.symm ⟨k.1, h⟩).2).2 (hk _ (Ω.equivFin.symm ⟨k.1, h⟩).2)
      · simp
  rw [key, coeffTopIffIsForm memUnionLeft_3 hTB hTr hg hS C hCS xR ρ (hmapImpl L ρ).1
    (fun C' h1 h2 h3 h4 => (hmapImpl L ρ).2 C' inferInstance h1 h2 h3 h4) hlowImpl]
  constructor
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, funext fun p => ?_⟩
    have hp : co p ∈ rangeIccInProof g := by
      rw [← Finset.mem_coe, ← hcoImpl]
      exact ⟨p, rfl⟩
    simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm]
    rw [hc _ hp, aevalInProof_83]
  · rintro ⟨C', hF, hc⟩
    refine ⟨C', hF, fun q hq => ?_⟩
    obtain ⟨p, rfl⟩ : q ∈ Set.range co := by
      rw [hcoImpl]
      exact hq
    rw [aevalInProof_83, ← hc]
    rfl

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
