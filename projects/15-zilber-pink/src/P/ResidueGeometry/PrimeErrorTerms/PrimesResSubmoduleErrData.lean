module

public import P.ResidueGeometry.PrimeErrorTerms.OnePointZMod
public import P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial
public import P.GaussianGeometryEstimates.PrimeResidueTransfer.BoxCondition
import P.GaussianGeometryMethod.RandomIntegerVariables.Box

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
open RadialMetricAction

theorem locInProof_9 (z : ℝ) : Loc (ResidueGeometry.submoduleInProof_60 z 0) := by
  exact ⟨_, ResidueGeometry.dependsOnSubmodule z 0⟩
theorem measureNonpos {z : ℝ} (hz : 0 ≤ z) : fderivEqAdd (productUniformMeasure.map (ResidueGeometry.submoduleInProof_60 z 0)) (measureInProof_4 z) ≤ 0 := by
  classical
  obtain ⟨I, hI, h⟩ := ResidueGeometry.submoduleInProof_83 (J := 0) le_rfl hz 0
  have hm := measurableInProof (locInProof_9 z)
  refine ciSupLeAbsSubLeIffLe fun A => ?_
  have e := h A
  have c : (↑(ArithmeticAbelianHeightsCondition_6.box z) ∩ A : Set ℤ) = ↑((ArithmeticAbelianHeightsCondition_6.box z).filter (· ∈ A)) :=
    by ext; simp
  rw [inv_zero, zero_pow (by norm_num), abs_nonpos_iff, sub_eq_zero,
    ← ResidueGeometry.submoduleSizeUnivEq (I := I) (A := fun ω => ResidueGeometry.submoduleInProof_60 z 0 ω ∈ A)
      fun x y hxy => by beta_reduce; rw [ResidueGeometry.dependsOnIffElimInr.2 hI hxy]] at e
  rw [map_measureReal_apply hm (.of_discrete), add_zero, ArithmeticAbelianHeightsCondition_6.measureEqUniformOn,
    uniformOnEqNcard (Finset.finite_toSet _), c, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine e.le.trans_eq ?_
  congr 1
  have := Int.floor_nonneg.2 (Real.exp_pos z).le
  rw [ArithmeticAbelianHeightsCondition_6.box, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring
theorem zModLeExp (z : ℝ) (q : ℕ) [NeZero q] : ∃ E : Unit → MixedSampleSpace → ZMod q,
    (IsUniformLocal fun ω α => E α ω) ∧
    (0 ≤ z → (eventProbability fun ω => ∃ α, E α ω ≠ (ResidueGeometry.submoduleInProof_60 z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  obtain ⟨E, hE, hpr⟩ := IndexOfDiscreteTheory.zModLeMeasure (σ := Unit) (q := q) fun _ => locInProof_9 z
  refine ⟨E, hE, fun hz => hpr.trans ?_⟩
  have hq : 1 ≤ q := NeZero.one_le
  have := isProbabilityMeasureMeasure (u := q) (by exact_mod_cast hq)
  have hm := measurableInProof (locInProof_9 z)
  have e : (productUniformMeasure.map fun ω (_ : Unit) => ResidueGeometry.submoduleInProof_60 z 0 ω) =
      (productUniformMeasure.map (ResidueGeometry.submoduleInProof_60 z 0)).map fun x (_ : Unit) => x :=
    (Measure.map_map (Measurable.of_eval fun _ => measurable_id) hm).symm
  have law : fderivEqAdd (productUniformMeasure.map fun ω (_ : Unit) => ResidueGeometry.submoduleInProof_60 z 0 ω)
      (Measure.pi fun _ => measureInProof_4 z) ≤ 0 := by
    rw [e, ← ArithmeticAbelianHeightsCondition_6.measureIdentity_20]
    exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans (measureNonpos hz)
  have := measureBound (fun _ : Unit => z) (fun _ => q) fun _ => hq
  simp only [Fintype.sum_unique] at this
  linarith [IndexOfDiscreteTheory.measureBound_2 (σ := Unit) (fun _ => locInProof_9 z) (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq)
    (Measure.pi fun _ => measureInProof_4 z), measureLeExp z hq]

abbrev subringMembership (J : ℝ) : ℝ := (Real.log J)⁻¹ ^ 2
theorem valueNonneg_19 {J : ℝ} (h : 3 ≤ Real.log J) : 0 < subringMembership J ∧ subringMembership J < 1 / 4 := by
  have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h
  have h0 := inv_pos.2 (by linarith : (0 : ℝ) < Real.log J)
  exact ⟨pow_pos h0 2, by nlinarith⟩
abbrev idealNeZero (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).card
abbrev PrimesResCarrier (A : ArithmeticGaussianGeometry) (n : ℕ) (J : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 → ResidueGeometry.ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n
    (subringMembership J) Λ

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {n : ℕ} {J : ℝ} {Λ : Finset ℝ} (𝒥 : PrimesResCarrier A n J Λ)

open Classical in
def RedAlgebraMapMapAlgebraMapOnFunData (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ) (y : A.M.F) (supportLeLog : Finset ℕ) : Prop :=
  A.IsFiniteStepGenerated y ∧ y.firstMoment = 0 ∧ y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ResidueGeometry.lo (subringMembership J) l * ResidueGeometry.windowMass (subringMembership J) * z +
      Real.log J ^ C ∧
    (supportLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 * idealNeZero J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ supportLeLog → ∀ (E : MixedSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset MixedAlphabetIndex), IsUniformLocal E →
      SamplePartition.IsSupportedOn (Setoid.ker E) I → SamplePartition.IsSupportedOn (Setoid.ker L) I → ResidueGeometry.sizeInProof_3 I (fun ω => E ω ≠ L ω) ≤
        J⁻¹ ^ 4 →
      dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E)
          fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * (Real.log J)⁻¹ ^ 5

abbrev zilberPinkHeightsIdentity (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ResidueGeometry.lo (subringMembership J) l ^ 2 * ResidueGeometry.windowMass (subringMembership J)
abbrev subringMembership_3 (J : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, ResidueGeometry.lo (subringMembership J) l * ResidueGeometry.windowMass (subringMembership J)

structure PrimesResLargeErrData (b C : ℕ) (J : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n) : Prop where
  largeImpl : 3 ≤ Real.log J
  mem : ∀ l ∈ Λ, 0 < l ∧ ResidueGeometry.hiEnd (subringMembership J) l ≤ Real.log J ^ b
  card : (Λ.card : ℝ) ≤ 2 * Real.log J ^ 2
  matrixNeZero : ∃ 𝒥 : PrimesResCarrier A n J Λ, (∀ P h h', (𝒥 P h h').SubmoduleZModCondition_2 ∧ @ζ P = @tendstoGtElimDistinct _ _ _ _ _ _ _
    (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ),
      C * Real.log J ≤ z → z ≤ 2 * J → ResidueGeometry.MeasureUniformOnCondition J z L →
      ∃ y supportLeLog, RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog

structure PrimesResSubmoduleErrData (c : ℝ) (b C : ℕ) (J κ : ℝ) (ζ : ∀ P : Nat.Primes, BotStepLinesCases (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : MixedSampleSpace → ℤ) (y : A.M.F) (supportLeLog : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.firstMoment| ≤ 4 * Real.log J ^ 2
  valueNonneg_13 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √(Real.log J)) * (j + 1) * κ * z +
      2 * Real.log J ^ 2 * (Real.log J ^ b * Real.log J ^ C + 2 * c * (Real.log J ^ (b + 5)) ^ 2)
  hCardLeLog : (supportLeLog.card : ℝ) ≤ 2 * (Real.log J)⁻¹ ^ 3 * idealNeZero J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ supportLeLog →
    ∀ E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun ω α => E α ω) →
    (eventProbability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → dist (A.reduceFiltration P y)
      (ζ P E (Pi.single ((), j) 1)) ≤
      2 * Real.log J ^ 2 * (2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) +
        √(8 * Real.log J ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : MixedSampleSpace → ℤ} {y : A.M.F} {supportLeLog : Finset ℕ}

theorem RedAlgebraMapMapAlgebraMapOnFunData.existsComputableEffectiveCase (h : RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog) : y.LowStepFtopData (Real.log J + 2) := by
  refine ⟨fun a ha => top_unique ?_, fun a ha => le_bot_iff.1 ?_⟩
  · rw [← h.2.2.2.1]; exact y.anti ha
  · rw [← h.2.2.1]; exact y.anti ha.le
open Classical in
theorem RedAlgebraMapMapAlgebraMapOnFunData.polynomialIdentity (h : RedAlgebraMapMapAlgebraMapOnFunData d 𝒥 C l j z L y supportLeLog) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ supportLeLog)
    {E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    (hat : (eventProbability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.reduceFiltration P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
      2 * (Real.log J)⁻¹ ^ 5 := by
  have hE1 : IsUniformLocal (E ()) := ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE (Equiv.funUnique Unit _)
  obtain ⟨I, hI, hI'⟩ := ResidueGeometry.ExportDependsOnTheory.existsDependsOn hE1.1 hL
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I hE1 (ResidueGeometry.dependsOnIffElimInr.1 hI)
    (ResidueGeometry.dependsOnIffElimInr.1 hI') ?_
  rw [← ResidueGeometry.submoduleSizeUnivEq (A := fun ω => E () ω ≠ (L ω : ZMod _))
    (I := I) fun x y hxy => by beta_reduce; rw [hI hxy, hI' hxy]]
  exact (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => ⟨(), hω⟩).trans hat
open Classical in
theorem toNNRealIdentity_10 (η : ℝ) (j : Fin n) :
    (fun q : Unit × Λ × Fin n => (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) (q.1, q.2.2) *
      (ResidueGeometry.lo η q.2.1).toNNReal) =
      ∑ l : Λ, (ResidueGeometry.lo η l).toNNReal • fun q : Unit × Λ × Fin n => if q.2 = (l, j) then
        (1 : ℝ≥0) else 0 := by
  funext ⟨u, l, i⟩
  simp [Pi.single_apply, Finset.sum_apply, ite_and]
theorem sqrtBound_4 {t : ℝ} (ht : 3 ≤ t) (b : ℕ) {N : ℕ} (hN : (N : ℝ) ≤ 2 * t ^ 2) :
    N * (⌈t ^ b * (t + 2)⌉₊ + 1) ≤ ⌊t ^ (b + 5)⌋₊ := by
  have ht0Impl : (0 : ℝ) ≤ t := by linarith
  have hb : 1 ≤ t ^ b := one_le_pow₀ (by linarith)
  have h3 : 2 * t + 8 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht)) ht0Impl]
  apply Nat.le_floor
  push_cast
  rw [pow_add]
  nlinarith [mul_le_mul hN (add_le_add_right (Nat.ceil_lt_add_one
      (mul_nonneg (pow_nonneg ht0Impl b) (by linarith : (0 : ℝ) ≤ t + 2))).le 1) (by positivity)
        (by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg t) (zero_le_one.trans hb)),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 hb)]
theorem PrimesResLargeErrData.existsErrLog {c : ℝ} (hA : d.NumberFieldAlgebraMapCondition c) {b : ℕ} {ζ} (h : PrimesResLargeErrData d b C J Λ ζ)
    (j : Fin n)
    (hz : C * Real.log J ≤ z) (hz' : z ≤ 2 * J) (size : ResidueGeometry.MeasureUniformOnCondition J z L) : ∃ y supportLeLog err,
      (A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊Real.log J ^ (b + 5)⌋₊) ∧ PrimesResSubmoduleErrData d c b C J (zilberPinkHeightsIdentity J Λ) ζ j z L y
        supportLeLog err := by
  obtain ⟨𝒥, measurableSetInProof_35, lifts⟩ := h.matrixNeZero
  choose y supportLeLog hy using fun l : Λ => lifts l j z L hz hz' size
  have t0 : (0 : ℝ) < Real.log J := by linarith [h.largeImpl]
  have hη := valueNonneg_19 h.largeImpl
  have c0 := mul_nonneg zero_le_two hA.nonneg
  have q5 : 0 ≤ 2 * (Real.log J)⁻¹ ^ 5 := mul_nonneg zero_le_two (pow_nonneg (inv_nonneg.2 t0.le) 5)
  have lam : ∀ l : Λ, 0 ≤ ResidueGeometry.lo (subringMembership J) l ∧ ResidueGeometry.lo (subringMembership J) l ≤ Real.log J ^ b :=
    fun l =>
    ⟨mul_nonneg (h.mem l l.2).1.le (by linarith [hη.2]),
      le_trans (mul_le_mul_of_nonneg_left (by linarith [hη.1]) (h.mem l l.2).1.le) (h.mem l l.2).2⟩
  set t : Λ → ℝ≥0 := fun l => (ResidueGeometry.lo (subringMembership J) l).toNNReal
  have ht : ∀ l, (t l : ℝ) = ResidueGeometry.lo (subringMembership J) l := fun l => Real.coe_toNNReal _ (lam l).1
  choose y' closeInProof hHy_3 hHy_2 errInProof_20 using fun l => supportMonomialLeDist d (hy l).1 (hy l).existsComputableEffectiveCase (t l)
  have hcard : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * Real.log J ^ 2 := by simpa using h.card
  have hs := sqrtBound_4 h.largeImpl b hcard
  have hρ := Nat.floor_le (pow_nonneg t0.le (b + 5))
  obtain ⟨Y, err, naturalInProof_2, hY⟩ := existsErrSupportMonomial d y' hA
    (Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith [h.largeImpl]))) closeInProof
      (fun l => (hHy_3 l).mono
      (Nat.add_le_add_right (Nat.ceil_mono (by
        rw [ht]; exact mul_le_mul_of_nonneg_right (lam l).2 (by linarith))) 1)) Finset.univ hs
  refine ⟨Y, Finset.univ.biUnion supportLeLog, err, ⟨hY.fin, naturalInProof_2.mono hs⟩, ?_, hY.valueNonneg_13, fun T => ?_,
    ?_, ?_⟩
  ·
    have e : ∀ l, |(y' l).firstMoment| ≤ 2 := fun l => by
      simpa [L2Filtration.mulIdentity_2, (hy l).2.1] using
        (L2Filtration.subLeDist_2 (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 A) (y' l) (t l • y l)).trans (errInProof_20 l)
    have := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => e l)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    rw [hY.mean]; linarith
  ·
    have hD : ∀ l : Λ, d.D (y' l) ≤ (1 + 3 / √(Real.log J)) * (j + 1) *
        (ResidueGeometry.lo (subringMembership J) l ^ 2 * ResidueGeometry.windowMass (subringMembership J)) * z + Real.log J ^ b * Real.log J ^ C :=
      fun l => by
        have := (hHy_2 l).trans (mul_le_mul_of_nonneg_left (hy l).2.2.2.2.1 (t l).2)
        rw [ht] at this
        linarith [mul_le_mul_of_nonneg_right (lam l).2 (pow_nonneg t0.le C)]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hD l
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => ResidueGeometry.lo (subringMembership J) l ^ 2 * ResidueGeometry.windowMass (subringMembership J)] at s
    rw [zilberPinkHeightsIdentity]
    linarith [hY.height T, mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg t0.le b) (pow_nonneg t0.le C)),
      mul_le_mul hcard (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hρ 2) c0)
        (mul_nonneg c0 (sq_nonneg _)) (by positivity)]
  ·
    have e : Real.log J ^ 2 * ((Real.log J)⁻¹ ^ 5 * idealNeZero J) = (Real.log J)⁻¹ ^ 3 * idealNeZero J := by
      rw [← mul_assoc, show 5 = 2 + 3 from rfl, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ t0.ne',
        one_pow, one_mul]
    have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (hy l).2.2.2.2.2.1
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have := (Nat.cast_le (α := ℝ)).2 (Finset.card_biUnion_le (s := Finset.univ) (t := supportLeLog))
    push_cast at this
    linarith [mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (pow_nonneg (inv_nonneg.2 t0.le) 5) (Nat.cast_nonneg (idealNeZero J)))]
  ·
    intro P h₁ h₂ hP E hE hat
    have hl : ∀ l : Λ, dist (A.reduceFiltration P (y' l)) ((𝒥 P h₁ h₂).comb E (t l • fun q : Unit × Λ × Fin n =>
        if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤ 2 + Real.log J ^ b * (2 * (Real.log J)⁻¹ ^ 5) :=
          fun l => by
      have e := mul_le_mul_of_nonneg_left ((hy l).polynomialIdentity size.detLog h₁ h₂
        (fun h => hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)) hE hat) (t l).coe_nonneg
      rw [← RadialMetricAction.distIdentity] at e
      have e' : dist (A.reduceFiltration P (y' l)) (t l • A.reduceFiltration P (y l)) ≤ 2 := by
        rw [← ArithmeticGaussianGeometry.resIdentity]
        exact ((ArithmeticGaussianGeometry.distBound_3 (P := P)).dist_le_mul _ _).trans (by simpa using errInProof_20 l)
      rw [(𝒥 P h₁ h₂).spanIdentityEq E _ _ hE]
      have := (dist_triangle _ _ _).trans (add_le_add e' e)
      rw [ht] at this
      linarith [mul_le_mul_of_nonneg_right (lam l).2 q5]
    rw [(measurableSetInProof_35 P h₁ h₂).2]; unfold tendstoGtElimDistinct; rw [toNNRealIdentity_10]
    refine (hY.red P ((𝒥 P h₁ h₂).comb E) _ (by simpa using (𝒥 P h₁ h₂).spanIdentityEq E 0 0 hE)
      fun u v => (𝒥 P h₁ h₂).addIdentity_7 E u v hE).trans ((add_le_add
        (Finset.sum_le_sum fun l _ => hl l)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 8)) (hY.valueNonneg_13 P)))
            (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right hcard (add_nonneg (add_nonneg zero_le_two
      (mul_nonneg (pow_nonneg t0.le b) q5)) (Real.sqrt_nonneg _))
end ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
