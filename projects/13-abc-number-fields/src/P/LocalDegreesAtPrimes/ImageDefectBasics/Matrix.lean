import P.LocalDegreesAtPrimes.ImageDefectBasics.ArithmeticAllDegreesFormCondition

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework RadialMetricAction

namespace RangeMaxCondition

private theorem iocEqMin {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integrableIoc_2 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem minNonneg {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← iocEqMin (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem elimRangeMap (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have hbImpl : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    hbImpl, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem rangeLeMul_8 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (hb0Impl : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have distBound_4 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := minNonneg ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, hb0Impl])
    rw [elimRangeMap a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero distBound_4
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem rangeIdentity_103 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem maxEqMin (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : SubmoduleMaskElimMaskData}

private theorem stepNonneg (y : A.M.F) (s : ℝ) : 0 ≤ FiniteMassSubmoduleSystem.rank (y.step s) ∧
    FiniteMassSubmoduleSystem.rank (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top).trans_eq ?_⟩
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.eNNRealLeMetric]
  simp

private theorem monotoneGtStep_2 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    FiniteMassSubmoduleSystem.rank (y.step ((R : ℝ) - j)) :=
  fun _ _ h => FiniteMassSubmoduleSystem.strictMono_rank.monotone (y.anti (by gcongr))

private theorem powEqRange_4 {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) :
    radius y.shiftByNegFirstMoment ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (FiniteMassSubmoduleSystem.rank (y.step ((R : ℝ) - j))) (FiniteMassSubmoduleSystem.rank (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.addEqRange
  have norm := hy.powEqFinrank
  rw [A.eNNRealLeMetric] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * FiniteMassSubmoduleSystem.rank (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * FiniteMassSubmoduleSystem.rank (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [L2Filtration.powIdentity_3 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric),
      rangeIdentity_103 (monotoneGtStep_2 y R),
    coeff, ← mean, norm]
  ring

end RangeMaxCondition

open RangeMaxCondition in
theorem mulOneStep : RangeMaxCondition := by
  intro A y z R' R hy hz
  have my := hy.addEqRange
  have idealMvPolynomial := hz.addEqRange
  rw [A.eNNRealLeMetric, mul_one] at my idealMvPolynomial
  have evalEqFderiv := rangeLeMul_8 (fun j => FiniteMassSubmoduleSystem.rank (y.step ((R' : ℝ) - j)))
      (fun i => FiniteMassSubmoduleSystem.rank (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (stepNonneg y _).1) (fun j => (stepNonneg y _).2)
        (fun i => (stepNonneg z _).1)
    (fun i => (stepNonneg z _).2) (valueNonneg y.shiftByNegFirstMoment) (valueNonneg z.shiftByNegFirstMoment) (powEqRange_4 hy)
        (powEqRange_4 hz)
  simp only [maxEqMin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← idealMvPolynomial] at evalEqFderiv
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [evalEqFderiv]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework NumberField

private abbrev matrixInProof_189 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem matrixIdentity_392 {R : Type} [CommRing R] (a b : R) : matrixInProof_189 (a * b) =
    matrixInProof_189 a * matrixInProof_189 b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem matrixIdentity_791 {R : Type} [CommRing R] (a b : R) : matrixInProof_189 (a + b) =
    matrixInProof_189 a + matrixInProof_189 b := by
  ext i j
  simp

private theorem opSupSupEqRightLe (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.idealMvPowerSeries)
    {S S' : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem matrixBound_69 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (c : A.idealMvPowerSeries) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixInProof_189 c) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U := by
  refine (A.B.matrixSub_2 ℓ _ U).trans ((A.B.grpOver ℓ).mono ?_)
  have e : mvPolynomialFractionRing (matrixInProof_189 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (SubmoduleSystem.Sub.matrixLeS _ _ U).trans (SubmoduleSystem.Sub.matrixEqS U).le

private theorem grpOverIdentity_29 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) : A.B.grpOver ℓ (⊤ : A.M.Sub Unit) =
    (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [A.B.hGrpOverIdentity_2]
  exact (A.natDegreeNeEval_2 ℓ).subIdentity_2

private theorem subIdentityMonoLe (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.grpOver ℓ U ≤
    (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [← grpOverIdentity_29 A ℓ]
  exact (A.B.grpOver ℓ).mono le_top

private theorem isoBound (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (c : A.idealMvPowerSeries) :
    A.B.op ℓ (matrixInProof_189 c) (A.natDegreeNeEval_2 ℓ).T.o ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  rw [← grpOverIdentity_29 A ℓ]
  exact matrixBound_69 A ℓ c ⊤

private theorem matrixEqGrpOver (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixInProof_189 (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ U) = A.B.grpOver ℓ U := by
  have e : matrixInProof_189 (m : A.idealMvPowerSeries) = intMatrixCast A.idealMvPowerSeries ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.grpOver ℓ U ∈ (A.natDegreeNeEval_2 ℓ).T.C Unit := (A.B.hGrpOverIdentity ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hvImpl : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrixInProof_101, A.B.normLeN ℓ _ hC _ hm0, hvImpl, Nat.cast_zero]
  exact ClosedSubmoduleSystem.sIdentity hC

private theorem matrixBound_173 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (c : A.idealMvPowerSeries) {S : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit}
    (h : S ≤ (A.natDegreeNeEval_2 ℓ).T.o) : A.B.op ℓ (matrixInProof_189 c) S ≤ A.B.op ℓ (matrixInProof_189 c) (A.natDegreeNeEval_2 ℓ).T.o :=
  opSupSupEqRightLe A ℓ _ h

private theorem grpOverBound_16 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (α β : A.idealMvPowerSeries) (hαβ : ArithmeticAllDegreesFormCondition_45 ℓ α β)
    (Y Z : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit) (hY : A.B.op ℓ (matrixInProof_189 α) (A.natDegreeNeEval_2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixInProof_189 β) (A.natDegreeNeEval_2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.grpOver ℓ U ≤ (A.B.grpOver ℓ U ⊓ Y) ⊔ (A.B.grpOver ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.idealMvPowerSeries) (W : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit), A.B.op ℓ (matrixInProof_189 c) (A.natDegreeNeEval_2 ℓ).T.o ≤ W →
      A.B.op ℓ (matrixInProof_189 (d * c)) (A.B.grpOver ℓ U) ≤ A.B.grpOver ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (matrixBound_69 A ℓ _ U) ?_
    rw [mul_comm, matrixIdentity_392, A.B.op_mul]
    exact (matrixBound_173 A ℓ c ((matrixBound_69 A ℓ d U).trans (subIdentityMonoLe A ℓ U))).trans hW
  calc A.B.grpOver ℓ U = A.B.op ℓ (matrixInProof_189 (m : A.idealMvPowerSeries)) (A.B.grpOver ℓ U) := (matrixEqGrpOver A ℓ m hm U).symm
    _ = A.B.op ℓ (matrixInProof_189 (x * α) + matrixInProof_189 (y * β)) (A.B.grpOver ℓ U) := by rw [← matrixIdentity_791, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hZImpl))

private theorem relIdentity_81 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (α β : A.idealMvPowerSeries) (hαβ : ArithmeticAllDegreesFormCondition_45 ℓ α β)
    (Y Z : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit) (hY : A.B.op ℓ (matrixInProof_189 α) (A.natDegreeNeEval_2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixInProof_189 β) (A.natDegreeNeEval_2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) Y + (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) Z =
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (Y ⊓ Z) := by
  have cNePow := (A.natDegreeNeEval_2 ℓ).T.relIdentity_5 (A := A.B.grpOver ℓ U) (B := A.B.grpOver ℓ U)
      (a := A.B.grpOver ℓ U ⊓ Y)
    (b := A.B.grpOver ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.natDegreeNeEval_2 ℓ).T.rel_inf, (A.natDegreeNeEval_2 ℓ).T.rel_inf, sup_idem, inf_idem,
    (A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le (grpOverBound_16 A ℓ α β hαβ Y Z hY hZImpl U), zero_add] at cNePow
  rw [cNePow, ← (A.natDegreeNeEval_2 ℓ).T.rel_inf (A.B.grpOver ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem hmPrime {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : ArithmeticAllDegreesFormCondition_45 ℓ a b)
    (hc : ArithmeticAllDegreesFormCondition_45 ℓ a c) : ArithmeticAllDegreesFormCondition_45 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem oneLtNe {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : ArithmeticAllDegreesFormCondition_45 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem relGrpOver_8 : PrimesSubCondition_8 := by
  intro A ℓ k a Y X U hcoImpl hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (Y v) =
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (s.inf Y) ∧ A.B.op ℓ (matrixInProof_189 (∏ v ∈ s, a v)) (A.natDegreeNeEval_2 ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le le_top], le_top⟩
    | insert v s hvImpl ih =>
      have hcop : ArithmeticAllDegreesFormCondition_45 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => hmPrime ℓ) (oneLtNe ℓ _)
          fun w hw => hcoImpl (fun e => hvImpl (e ▸ hw))
      rw [Finset.sum_insert hvImpl, Finset.inf_insert, Finset.prod_insert hvImpl, ih.1]
      refine ⟨relIdentity_81 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [matrixIdentity_392, A.B.op_mul]
        exact (opSupSupEqRightLe A ℓ _ (isoBound A ℓ _)).trans (hY v).1
      · rw [mul_comm, matrixIdentity_392, A.B.op_mul]
        exact (opSupSupEqRightLe A ℓ _ (isoBound A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.natDegreeNeEval_2 ℓ).T.relBound _ (Finset.le_inf fun v _ => (hY v).2)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework

namespace MatrixCondition_38

def matrixInProof_632 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem supportMonomialEqSucc {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * BinaryForms.linearMulMatrix α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, BinaryForms.linearMulMatrix, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end MatrixCondition_38

open MatrixCondition_38 in
theorem matrixCondition_33 : MatrixCondition_38 := by
  intro R _ s Q e
  refine ⟨matrixInProof_632 s Q e, ?_, ?_⟩
  · ext i k
    rw [supportMonomialEqSucc]
    simp only [matrixInProof_632, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have hNeInProof : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right hNeInProof, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have hNeInProof : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hNeInProof]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [matrixInProof_632, ite_eq_left h]⟩
    · exact Or.inl (by simp only [matrixInProof_632, ite_eq_right h])

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end
