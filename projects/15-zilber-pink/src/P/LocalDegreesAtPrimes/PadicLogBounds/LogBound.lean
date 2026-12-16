module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.RationalPointApproximation.LogPowerBounds.DataExtIff
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RangeEqLog
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MDvdMul
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ErrBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GeneralTypeAdjoin
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
public import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.SumEqPrimes
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.RootSharpMordellConjecture

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace IntegralBiUnionFinsetOfRealLeIffLeTheory
open ArithmeticGaussianGeometry BinaryForms

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k)

theorem logIdentity_139 {Q : ℕ} (hQ : 1 ≤ Q) : ht ((Q : ℤ), (1 : ℤ)) = Real.log Q := by
  simp [ht, Int.natAbs_natCast, Nat.max_eq_left hQ]

theorem coeffLeCard {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) {j : ℕ} (hj : j < 2 * E.sumR)
    (s : Finset Nat.Primes) :
    d.deg (E.sections (j + 1)) - d.deg (E.sections j) + FiniteMassSubmoduleSystem.rank (E.sections j) * ht p -
        j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (monomialRow p (j + 1)) (E.sections (j + 1)) -
        2 * lamBinEntropy (2 * j + 1) - 3 * lamBinEntropy (4 * E.sumR + 1) ≤
      d.deg ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) := by
  have hw : ∀ e, A.IsStepGenerated (E.sections e) := fun e => ArithmeticGaussianGeometry.finInProof E.toData E.fin e
  have h1 := d.evalDistinctLeIntegralIdentity (ν := CharZeroInjectiveCondition.triv A) (monomialRow p (j + 1)) (hw (j + 1)) s
    (by simp [CharZeroInjectiveCondition.triv])
  have h2 := IsCoprimePadicValIntTheory.degSuppBound d (CharZeroInjectiveCondition.triv A) hc (hw j)
  have h3 := IsCoprimePadicValIntTheory.integralIdentityLeStep d E hc hp hj
  rw [IsCoprimePadicValIntTheory.addEqEvalDistinct E hp j, IsCoprimePadicValIntTheory.evalDistinctEqStep E hp j] at h1
  simp only [ArakelovDegree.trivEqDeg] at h1 h2
  linarith

theorem stepEqMatrixZMod {p : ℤ × ℤ} (hp : E.subalgebraMvPolynomial (atTopElim p)) (j : ℕ) :
    FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) = E.matrixZMod (j + 1) := by
  rw [← IsCoprimePadicValIntTheory.evalDistinctEqStep E hp j]
  have h0 : atTopElim p ≠ 0 := hp.1
  have := (E.toData.saturatedHull (j + 1)).tendstoNhdsUniqueEq h0
  rw [E.toData.isSaturatedIdentity_2 (j + 1) hp, E.toData.isSaturatedEqMatrixZMod] at this
  simpa [ArithmeticGaussianGeometry.rationalImage, IsCoprimePadicValIntTheory.castRingHomEq] using this

theorem addEqMatrixZMod_2 (j : ℕ) : FiniteMassSubmoduleSystem.rank (E.sections (j + 1)) = FiniteMassSubmoduleSystem.rank (E.sections j) + E.matrixZMod (j + 1) := by
  simp [BinaryForms.Data.matrixZMod]

theorem matrixZModBound_2 (e : ℕ) : e * E.matrixZMod e - (E.toData.saturatedHull e).degree ≤ FiniteMassSubmoduleSystem.rank (E.toData.saturatedHullFamily e e) := by
  have hm := (E.toData.saturatedHull e).monotoneGtMul
  have ht := (E.toData.isSaturated_2 e).tendstoGtAtTop_5
  have := hm.ge_of_tendsto ht e
  rw [E.toData.isSaturatedEqMatrixZMod] at this
  have hb : (E.toData.saturatedHull e).b e = E.toData.saturatedHullFamily e e := rfl
  rw [hb] at this
  linarith

theorem rangeIdentity_53 {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) :
    d.D (E.ringHomBound (atTopElim p)) = ∑ j ∈ Finset.range (2 * E.sumR), -d.deg ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) := by
  have := ResTrivTheory.rangeIdentity_70 d E hc
  rwa [E.toData.stepIdentityUnusedVariablesEq hp] at this

theorem distBound_66 {p : ℚ × ℚ} (hp : p ≠ 0) :
    E.saturatedFiltration.ringHomEqSupport ≤ ∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (-(E.g v 0 1), E.g v 0 0)) - radius (E.saturatedFiltration.fiber p) ^ 2 := by
  have h1 := E.toData.onePointInftyEq
  have h2 := E.saturatedFiltration.powIdentity_8 hp
  have h3 : ∀ v, E.saturatedFiltration.matrixLimUnder (E.g v) (E.z v) (E.R v) ≤ conePairing (E.z v) (E.saturatedFiltration.fiber (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (BinaryForms.limUnderLeMatrix (E.det v) E.saturatedFiltration (E.z v) (E.R v) (E.int v)).2
  simp only [BinaryForms.Data.TotalDegreeTopCondition] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem logLeDeg_3 (hR : 1 ≤ E.sumR) :
    ∑ v, -d.D (E.z v) - 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ d.deg (E.sections (2 * E.sumR)) := by
  have := RedDisjointEmptyLeftTheory.logLeDeg E d hR (e := 2 * E.sumR) (by omega) ∅
  simpa using this

theorem degEqZero_8 : d.deg (E.sections 0) = 0 := by
  have : E.sections 0 = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  rw [this, ← ArakelovDegree.trivEqDeg d, ArakelovDegree.subEqZero_9]

theorem addIdentity_620 (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) (Q : ℕ) (v : Fin k) :
    E.u v ((Q : ℤ), (1 : ℤ)) = (Q : ℤ) + (v : ℕ) := by
  simp [ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.u, hg v]

theorem logBound_303 (d : ArakelovDegree A) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e)
    (he : e ≤ 2 * E.sumR) :
    ∃ s : Finset Nat.Primes, Real.log Q * (FiniteMassSubmoduleSystem.rank (E.saturatedHullFamily e e) - FiniteMassSubmoduleSystem.rank (E.sections e)) ≤
      ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (monomialRow ((Q : ℤ), (1 : ℤ)) e) (E.sections e) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.subalgebraMvPolynomial (atTopElim ((Q : ℤ), (1 : ℤ))) := TranscendentalAevalCondition.dataCast E hg hQ
  obtain ⟨c, hc0, hcs, hτ⟩ := sumEqPrimes E hc hp he₁ he
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (IsCoprimePadicValIntTheory.primesDivisibility (IsCoprimePadicValIntTheory.valueNeZero_23 E hp v)).toFinset with hs
  refine ⟨s, ?_⟩
  have hw : A.IsStepGenerated (E.sections e) := ArithmeticGaussianGeometry.finInProof E.toData E.fin e
  have hfin : ∀ ℓ : Nat.Primes, A.localImageDefectENNReal ℓ (monomialRow ((Q : ℤ), (1 : ℤ)) e) (E.sections e) ≠ ⊤ :=
    fun ℓ => ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v ≤
      A.localImageDefect ℓ (monomialRow ((Q : ℤ), (1 : ℤ)) e) (E.sections e) := fun ℓ => by
    rw [ArithmeticGaussianGeometry.toRealIdentity]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ := by
    intro v
    rw [IsCoprimePadicValIntTheory.logIdentity_5 (s := s) (u := E.u v ((Q : ℤ), (1 : ℤ))) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    rw [addIdentity_620 E hg Q v]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  calc Real.log Q * (FiniteMassSubmoduleSystem.rank (E.saturatedHullFamily e e) - FiniteMassSubmoduleSystem.rank (E.sections e)) = ∑ v, c v * Real.log Q := by
        rw [← hcs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (monomialRow ((Q : ℤ), (1 : ℤ)) e) (E.sections e) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (differentiableOnEqExp ℓ)

theorem monotoneInProof_4 {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : lamBinEntropy m ≤ lamBinEntropy m' := by
  unfold lamBinEntropy
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have hl : Real.log (2 * m) ≤ Real.log (2 * m') := Real.log_le_log (by positivity) (by linarith)
  have hAlgebraMapNeZero : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  exact mul_le_mul hmm hl hAlgebraMapNeZero (by linarith)

theorem degBoundInProof_14 (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j < 2 * E.sumR) :
    d.deg (E.sections (j + 1)) - d.deg (E.sections j) - Real.log Q * (E.toData.saturatedHull (j + 1)).degree -
        5 * lamBinEntropy (4 * E.sumR + 1) ≤ d.deg ((E.ringHomBound (atTopElim ((Q : ℤ), (1 : ℤ)))).step (E.sumR - j)) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.subalgebraMvPolynomial (atTopElim ((Q : ℤ), (1 : ℤ))) := TranscendentalAevalCondition.dataCast E hg hQ
  obtain ⟨s, hs⟩ := logBound_303 E d hg hQ (e := j + 1) (by omega) (by omega)
  have h := coeffLeCard d E hc hp hj s
  rw [stepEqMatrixZMod E hp j, logIdentity_139 hQ] at h
  have h3 := matrixZModBound_2 E (j + 1)
  have h4 := addEqMatrixZMod_2 E j
  have hm : lamBinEntropy (2 * j + 1) ≤ lamBinEntropy (4 * E.sumR + 1) := monotoneInProof_4 (by omega) (by omega)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  push_cast at h5 h
  nlinarith

theorem comapDistinctEqAdd_2 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)) :
    E.toData.sectionCoeffCountAt a = j + 1 := by
  have hc : ⌈a⌉ = (E.sumR : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [BinaryForms.Data.sectionCoeffCountAt, hc]
  omega

theorem rangeBound_6 : ∑ j ∈ Finset.range (2 * E.sumR), (E.toData.saturatedHull (j + 1)).degree ≤ E.saturatedFiltration.ringHomEqSupport := by
  set f : ℝ → ℝ := fun a => (E.saturatedFiltration.step a).degree with hf
  have rEqZero : ∀ a, 0 ≤ f a := fun a => BinaryForms.SaturatedFamily.valueNonneg_33 _
  have hint : Integrable f := BinaryForms.MonotoneOnToRealTheory.integrableGtStep_6 E.saturatedFiltration
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.sumR)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hvalImpl : ∀ j, ∫ a in s j, f a = (E.toData.saturatedHull (j + 1)).degree := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData.saturatedHull (j + 1)).degree)
      (fun a ha => by simp only [hf]; rw [show E.saturatedFiltration.step a = E.toData.saturatedHull (E.toData.sectionCoeffCountAt a) from rfl,
        comapDistinctEqAdd_2 E ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.sumR), (E.toData.saturatedHull (j + 1)).degree
      = ∑ j ∈ Finset.range (2 * E.sumR), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (hvalImpl j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.sumR), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall rEqZero)
    _ = E.saturatedFiltration.ringHomEqSupport := rfl

end IntegralBiUnionFinsetOfRealLeIffLeTheory

theorem logBound_152 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (hA : d.NumberFieldAlgebraMapCondition 2000) {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k)
    {R Q : ℕ} (hk : 1 ≤ k) (hR1 : 1 ≤ R) (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R) (hH : E.H = k)
    (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.ringHomBound (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (atTopElim (-((v : ℕ) : ℤ), 1))) -
        radius (E.ringHomBound (atTopElim (Q, 1))) ^ 2) +
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
  classical
  set p : ℤ × ℤ := ((Q : ℤ), (1 : ℤ)) with hSpanIdentity
  have hc : IsCoprime p.1 p.2 := isCoprime_one_right
  have hp : E.subalgebraMvPolynomial (atTopElim p) := TranscendentalAevalCondition.dataCast E hg hQ
  have hCardLeR : E.sumR = k * R := by
    simp [BinaryForms.Data.sumR, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have flipApply : 1 ≤ E.sumR := by rw [hCardLeR]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hD := IntegralBiUnionFinsetOfRealLeIffLeTheory.rangeIdentity_53 d E hc hp
  have hsum : ∑ j ∈ Finset.range (2 * E.sumR), -d.deg ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (-(d.deg (E.sections (j + 1)) - d.deg (E.sections j)) +
        Real.log Q * (E.toData.saturatedHull (j + 1)).degree + 5 * lamBinEntropy (4 * E.sumR + 1)) :=
    Finset.sum_le_sum fun j hj => by
      have := IntegralBiUnionFinsetOfRealLeIffLeTheory.degBoundInProof_14 d E hg hQ (Finset.mem_range.1 hj)
      linarith
  have hSeqEqRange : ∑ j ∈ Finset.range (2 * E.sumR), (d.deg (E.sections (j + 1)) - d.deg (E.sections j)) =
      d.deg (E.sections (2 * E.sumR)) - d.deg (E.sections 0) := Finset.sum_range_sub (fun j => d.deg (E.sections j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.sumR), (-(d.deg (E.sections (j + 1)) - d.deg (E.sections j)) +
        Real.log Q * (E.toData.saturatedHull (j + 1)).degree + 5 * lamBinEntropy (4 * E.sumR + 1)) =
      -(d.deg (E.sections (2 * E.sumR)) - d.deg (E.sections 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.sumR), (E.toData.saturatedHull (j + 1)).degree +
        ((2 * E.sumR : ℕ) : ℝ) * (5 * lamBinEntropy (4 * E.sumR + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hSeqEqRange, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD] at hsum
  have hΓ := IntegralBiUnionFinsetOfRealLeIffLeTheory.logLeDeg_3 d E flipApply
  rw [Finset.sum_neg_distrib] at hΓ
  have hValueNonneg_44 := IntegralBiUnionFinsetOfRealLeIffLeTheory.degEqZero_8 d E
  have torsionPoints := IntegralBiUnionFinsetOfRealLeIffLeTheory.rangeBound_6 E
  have hNatDegreeEqNatDegreeComp := IntegralBiUnionFinsetOfRealLeIffLeTheory.distBound_66 E (p := atTopElim p) hp.1
  rw [E.toData.stepIdentityUnusedVariablesEq hp] at hNatDegreeEqNatDegreeComp
  have elimNode : ∀ v, (-(E.g v 0 1), E.g v 0 0) = atTopElim (-((v : ℕ) : ℤ), 1) := fun v => by
    simp [E.cast v, hg v, intMatrixCast, atTopElim]
  simp only [elimNode] at hNatDegreeEqNatDegreeComp
  have hCastNonnegIdentity := IsCoprimePadicValIntTheory.logBound_9 E.sumR
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hToNNRealEqBy_2 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hMulIdentity_21 : (E.sumR : ℝ) = k * R := by exact_mod_cast hCardLeR
  have coeffCondition_100 : (E.H : ℝ) = k := by exact_mod_cast hH
  have hLogEqBy_4 : 0 ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have hLogLeAdd_3 : Real.log (2 * E.H * E.sumR) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [coeffCondition_100, hMulIdentity_21]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hLogBound_43 : Real.log (2 * E.sumR) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [hMulIdentity_21]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hcast : ((2 * E.sumR : ℕ) : ℝ) = 2 * (E.sumR : ℝ) := by push_cast; ring
  rw [hcast] at hCastNonnegIdentity hsum
  have hk3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hsq : (E.sumR : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [hMulIdentity_21]; ring
  have hA : 90 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤
      90 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left hLogLeAdd_3 (by positivity)
  have hB : 200 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.sumR) ≤
      200 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left hLogBound_43 (by positivity)
  have hC : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) ≤
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    have : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) ≤ 2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 := by
      have hR2Impl : 0 ≤ (R : ℝ) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hLogEqBy_4
  have hMulLeMulOfNonnegLeftIdentity_18 := mul_le_mul_of_nonneg_left (torsionPoints.trans hNatDegreeEqNatDegreeComp) hL
  rw [hValueNonneg_44] at hsum
  linarith

end ZeroFreeHalfPlane
