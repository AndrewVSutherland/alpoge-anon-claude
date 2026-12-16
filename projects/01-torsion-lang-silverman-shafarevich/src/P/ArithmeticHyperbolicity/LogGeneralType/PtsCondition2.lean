import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.LinearIndependentEqDet
import P.ArithmeticHyperbolicity.LogGeneralType.ValueEqZero

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.Log

open Arithmetic.Hyperbolic.StepProofs.PtsConditionCondition.StarApplyMatrixDetTheory Arithmetic.Hyperbolic.Log.MetricBallTheory.PtsConditionCondition.FinConsUnitsSmulTheory

variable {N n : ℕ}

private def fieldDetIdentity (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (y : Space N) (c : Fin n → Space C.R) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)), ∑ j, measurableEqCons y (sumEqRange C.field y (c j)),
    cardEqT (C.finrankEqLogHeight y c) / detIdentity y ^ ((n + 1) * (C.k + 1)), φ y)

private lemma powIdentity_380 (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (c : Fin n → Space C.R)
    {a : ℂ} (ha : a ≠ 0) :
    fieldDetIdentity C δ φ (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = fieldDetIdentity C δ φ y c := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have hform := fun V => ((hb y hy).2 V).2.2 a 0 ha
  have hBallMembership_7 := fun W : Space N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 a 0 ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hny := arithmeticPos_2 hy.1
  simp only [fieldDetIdentity, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 a y ha⟩
  · rw [fieldIdentity_9 C.toPair ha]; simpa using hform (sumEqRange C.field y (c j))
  · rw [fieldIdentity_9 C.toPair ha]; simpa using hBallMembership_7 (sumEqRange C.field y (c j))
  · rw [powIdentity_85 C.toPair ha, normIdentity_17 hG, normIdentity_3, mul_pow, ← pow_mul, norm_pow, ← pow_mul]
    field_simp
    ring_nf

private lemma continuousWithinAtGtPts (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) (c : Fin n → Space C.R) {y : Space N} (hy : y ∈ C.pts) :
    ContinuousWithinAt (fun z => fieldDetIdentity C δ φ z c) C.pts y := by
  obtain ⟨⟨H, hHc, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy0 : y ≠ 0 := hy.1
  simp only [fieldDetIdentity]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have hinImpl : ContinuousWithinAt (fun z => (H z, z)) C.pts y := (hHc y hy).prodMk continuousWithinAt_id
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × Space N =>
        ∑ j, distBound_4 (Matrix.of m.1) (sumEqRange C.field m.2 (c j)) :=
      continuous_finsetSum _ fun j _ =>
        spaceGtDistBound_2.comp (continuous_fst.prodMk ((continuousGt_5 _ _).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt hinImpl).congr (fun z hz => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH z hz).2 _
    · exact Finset.sum_congr rfl fun j _ => (hH y hy).2 _
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt ((fun q : Space N × Space N => measurableEqCons q.1 q.2) ∘
        fun z => (z, sumEqRange C.field z (c j))) y :=
      ContinuousAt.comp (continuousAtGt_3 (V := sumEqRange C.field y (c j)) hy0)
        (continuous_id.prodMk (continuousGt_5 _ _)).continuousAt
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((spaceGt.comp (continuousGt_4 C.toPair c)).continuousAt).div
      (continuousDetIdentity.pow _).continuousAt (pow_ne_zero _ (arithmeticPos_2 hy0).ne')
  · exact (hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt

private lemma oMembership_20 (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y₀ : Space N} {c₀ : Fin n → Space C.R} (h₀ : C.BijectiveOfRealCondition y₀ c₀)
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (fieldDetIdentity C δ φ y₀ c₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.pts → ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ O := by
  have hy₀ : y₀ ∈ C.pts := h₀.1
  have hpos : 0 < cardEqT (C.finrankEqLogHeight y₀ c₀) := ((hG C.P (n + 1)).1 _).2.1.mpr h₀.2
  have h1 : ∀ᶠ z in 𝓝 y₀, 0 < cardEqT (C.finrankEqLogHeight z c₀) :=
    ((spaceGt.comp (continuousGt_4 C.toPair c₀)).tendsto y₀).eventually_const_lt hpos
  have h2 : ∀ᶠ z in 𝓝[C.pts] y₀, fieldDetIdentity C δ φ z c₀ ∈ O :=
    (continuousWithinAtGtPts hF hφ c₀ hy₀).tendsto.eventually_mem hO
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, h2] with z hz1Impl hz2 hzC
  exact ⟨c₀, ⟨hzC, ((hG C.P (n + 1)).1 _).2.1.mp hz1Impl⟩, hz2 hzC⟩

private lemma updateEqSucc (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {y : Space N} {c : Fin n → Space C.R} (hc : C.BijectiveOfRealCondition y c) (j : Fin n)
    (b : Space C.R) (g : Fin (n + 1) → ℂ) (hb : sumEqRange C.value y b = ∑ i, g i • C.finrankEqLogHeight y c i)
    (hg : g j.succ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    C.BijectiveOfRealCondition y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b)) ∧
      cardEqT (C.finrankEqLogHeight y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b))) =
        t ^ 2 * (‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * cardEqT (C.finrankEqLogHeight y c)) ∧
      ∑ i, C.natDegreeIdentity δ φ y (sumEqRange C.field y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) i)) =
        t ^ 2 * C.natDegreeIdentity δ φ y (sumEqRange C.field y b) +
          s ^ 2 * ∑ i ∈ Finset.univ \ {j}, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c i)) := by
  set k : Fin (n + 1) := j.succ with hLogHeight_12
  set c' : Fin n → Space C.R := Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) with hc'
  set d : Fin (n + 1) → ℂ := Fin.cons 1 (Function.update (fun _ => (s : ℂ)) j 1) with hd
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).updateRow k
    ((t : ℂ) • g) with hM₁
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal d * M₁ with hM
  have schemeAt_5 : M₁.det = (t : ℂ) * g k := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k ((t : ℂ) • g)
    have mulLeAdd : (∑ m, ((t : ℂ) • g) m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) m) = (t : ℂ) • g := by
      funext b'
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [mulLeAdd, Matrix.det_one] at h
    simpa [hM₁] using h
  have hprodImpl : ∏ a, d a = (s : ℂ) ^ (n - 1) := by
    rw [hd, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
    simp only [Fin.cons_succ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, one_mul,
      Finset.card_univ_sdiff, Finset.card_singleton, Fintype.card_fin]
  have hdetImpl : M.det = (t : ℂ) * g k * (s : ℂ) ^ (n - 1) := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, hprodImpl, schemeAt_5]; ring
  have hdet0 : M.det ≠ 0 := by
    rw [hdetImpl]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') hg) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  have hfam : (fun a => ∑ b', M a b' • C.finrankEqLogHeight y c b') = C.finrankEqLogHeight y c' := by
    funext a
    simp only [hM, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : (0 : Fin (n + 1)) ≠ k := (Fin.succ_ne_zero j).symm
      simp only [hM₁, Matrix.updateRow_ne h0, hd, Fin.cons_zero, one_mul, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Pair.finrankEqLogHeight]
    · by_cases hi : i = j
      · subst hi
        simp only [hM₁, hLogHeight_12, Matrix.updateRow_self, hd, Fin.cons_succ, Function.update_self, one_mul,
          Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← hb]
        simp [Pair.finrankEqLogHeight, hc']
        rw [← Complex.coe_smul, ← Complex.coe_smul, smulApplySmulEqMulEq_2]
      · have hNeInProof : i.succ ≠ k := fun h => hi (Fin.succ_injective _ h)
        simp only [hM₁, Matrix.updateRow_ne hNeInProof, hd, Fin.cons_succ, Function.update_of_ne hi, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Pair.finrankEqLogHeight, hc', Function.update_of_ne hi]
        rw [← Complex.coe_smul, ← Complex.coe_smul, smulApplySmulEqMulEq_2]
  obtain ⟨hli, transvectionInProof_6⟩ := linearIndependentEqDet hG hc.2 M hdet0
  rw [hfam] at hli transvectionInProof_6
  refine ⟨⟨hc.1, hli⟩, ?_, ?_⟩
  · rw [transvectionInProof_6, hdetImpl]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
    ring
  · have hupd : (fun i => C.natDegreeIdentity δ φ y (sumEqRange C.field y (c' i))) = Function.update
        (fun i => C.natDegreeIdentity δ φ y (sumEqRange C.field y ((s : ℂ) • c i))) j
          (C.natDegreeIdentity δ φ y (sumEqRange C.field y ((t : ℂ) • b))) := by
      funext i
      exact Function.apply_update (fun _ v => C.natDegreeIdentity δ φ y (sumEqRange C.field y v)) _ j _ i
    rw [show ∑ i, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c' i)) =
        ∑ i, (fun i => C.natDegreeIdentity δ φ y (sumEqRange C.field y (c' i))) i from rfl, hupd,
      Finset.sum_update_of_mem (Finset.mem_univ j), Finset.mul_sum]
    simp only [smulApplySmulEqMulEq_2, mulEqMvPolynomial hF hφ hc.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos ht]

private lemma toPairFibre_2 (hG : DepLamAllDepData) (hP : PairPtsCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n}
    {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) (hn : 0 < n) {y : Space N} (hy : y ∈ C.pts)
    (hyi : y ∉ C.valuationBound_6) : C.SpaceConsCondition δ φ y := by
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨htan, -, -, ⟨ce, hce, hFibre_2⟩, -⟩ := C.fibre y hy
  set B : Fin (n + 1) → Space N := Fin.cons y fun j => sumEqRange C.field y (c j) with hB
  set e : Fin (n + 1) → Space C.R := Fin.cons ce c with he
  have heB : ∀ i, sumEqRange C.field y (e i) = B i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, hB] using hce
    · simp [he, hB]
  have logHeightLeFinrank : ∀ i, sumEqRange C.value y (e i) = C.finrankEqLogHeight y c i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, Pair.finrankEqLogHeight] using hFibre_2
    · simp [he, Pair.finrankEqLogHeight]
  have hLinearIndependentIdentity : ¬ LinearIndependent ℂ B := by
    intro h
    refine hyi (((hcb c hc).2).mpr ⟨hy, fun i => ?_, h⟩)
    have h' := htan (e i)
    rw [heB] at h'
    exact h'
  obtain ⟨g, hLogEqBy_10, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hLinearIndependentIdentity
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum := hLogEqBy_10
    rw [Fin.sum_univ_succ] at hsum
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero, hB, Fin.cons_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hy.1
    exact hi₀ (Fin.cases hg0 (fun i => h i) i₀)
  set b : Space C.R := ∑ i, g i • e i with hBEqMatrix
  have hFieldIdentity_7 : sumEqRange C.field y b = 0 := by
    rw [hBEqMatrix, sumIdentity_194]
    simp only [smulApplySmulEqMulEq_2, heB]
    exact hLogEqBy_10
  have hValueEqSum : sumEqRange C.value y b = ∑ i, g i • C.finrankEqLogHeight y c i := by
    rw [hBEqMatrix, sumIdentity_194]
    simp only [smulApplySmulEqMulEq_2, logHeightLeFinrank]
  have h0 : C.natDegreeIdentity δ φ y 0 = 0 := by simpa using valueEqZero_387 hF hφ hy 0
  set K := ∑ i ∈ Finset.univ \ {j}, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c i))
  set E := Real.exp (-φ y) * detIdentity y ^ ((n + 1) * (C.k + 1))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (n / (|K| + 1))
  have hK1 : 0 < |K| + 1 := by have := abs_nonneg K; linarith
  have hs2Impl : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (div_pos hnR hK1).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hnR hK1)
  have transvectionInProof_6 : 0 < cardEqT (C.finrankEqLogHeight y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set X := ‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * cardEqT (C.finrankEqLogHeight y c)
  have hX : 0 < X := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hj
    exact mul_pos (mul_pos (pow_pos this 2) (pow_pos (pow_pos hs 2) _)) transvectionInProof_6
  set t : ℝ := Real.sqrt ((|E| + 1) / X)
  have hE1 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  have ht2Impl : t ^ 2 = (|E| + 1) / X := Real.sq_sqrt (div_pos hE1 hX).le
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hE1 hX)
  obtain ⟨hbasis, hByIdentity_143, hform⟩ := updateEqSucc hG hF hφ hc j b g hValueEqSum hj hs ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [hform, hFieldIdentity_7, h0, mul_zero, zero_add, hs2Impl]
    have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (div_pos hnR hK1).le
    have h2 : n / (|K| + 1) * |K| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith [abs_nonneg K]
    linarith
  · rw [hByIdentity_143, ht2Impl, div_mul_cancel₀ _ hX.ne']
    linarith [le_abs_self E]

private lemma valuationBoundSwap (hG : DepLamAllDepData) (hP : PairPtsCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n}
    {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) (hn : 0 < n) {y : Space N} (hy : y ∈ C.pts)
    {V : Space N} (hV : C.EqnCondition y V) (hneg : C.natDegreeIdentity δ φ y V < 0) : C.SpaceConsCondition δ φ y := by
  by_cases hyi : y ∈ C.valuationBound_6
  swap
  · exact toPairFibre_2 hG hP hF hφ hn hy hyi
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨-, -, -, -, hspanImpl⟩ := C.fibre y hy
  obtain ⟨b, hbV⟩ := hspanImpl.mpr hyi.2 V hV
  obtain ⟨a₀, a, hMvPolynomial, hFieldIdentity_7⟩ := (hcb c hc).1 b
  set g : Fin (n + 1) → ℂ := Fin.cons a₀ a with hgdef
  have hValueEqSum : sumEqRange C.value y b = ∑ i, g i • C.finrankEqLogHeight y c i := by
    rw [hMvPolynomial, Fin.sum_univ_succ]
    simp [hgdef, Pair.finrankEqLogHeight]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hOneIdentity_21 : V = a₀ • y := by
      rw [← hbV, hFieldIdentity_7]
      simp [h]
    rw [hOneIdentity_21, valueEqZero_387 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  have hgjImpl : g j.succ ≠ 0 := by simpa [hgdef] using hj
  set f := C.natDegreeIdentity δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c i))
  set E := Real.exp (-φ y) * detIdentity y ^ ((n + 1) * (C.k + 1))
  have transvectionInProof_6 : 0 < cardEqT (C.finrankEqLogHeight y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set P := ‖g j.succ‖ ^ 2 * ((1 : ℝ) ^ 2) ^ (n - 1) * cardEqT (C.finrankEqLogHeight y c)
  have hP0 : 0 < P := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hgjImpl
    simp only [P, one_pow, mul_one]
    exact mul_pos (pow_pos this 2) transvectionInProof_6
  have hK0 : 0 ≤ |K| + n + 1 := by have := abs_nonneg K; positivity
  have hE1 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hA0Impl : 0 ≤ A := div_nonneg hK0 (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have hQPos : 0 < Q := div_pos hE1 hP0
  set t : ℝ := Real.sqrt (A + Q)
  have ht2Impl : t ^ 2 = A + Q := Real.sq_sqrt (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hbasis, hByIdentity_143, hform⟩ := updateEqSucc hG hF hφ hc j b g hValueEqSum hgjImpl one_pos ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [hform, hbV, ht2Impl, one_pow, one_mul, add_mul]
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQPos.le hneg.le
    have hK := le_abs_self K
    have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [hByIdentity_143]
    change E < t ^ 2 * P
    rw [ht2Impl, add_mul]
    have : 0 ≤ A * P := mul_nonneg hA0Impl hP0.le
    have hE := le_abs_self E
    linarith

private lemma expIff_4 {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {y : Space N}
    (hy : y ∈ C.pts) : C.SpaceConsCondition δ φ y ↔ ∃ c, C.BijectiveOfRealCondition y c ∧
      (fieldDetIdentity C δ φ y c).1 < n ∧ Real.exp (-(fieldDetIdentity C δ φ y c).2.2.2) < (fieldDetIdentity C δ φ y c).2.2.1 := by
  have hpos : 0 < detIdentity y ^ ((n + 1) * (C.k + 1)) := pow_pos (arithmeticPos_2 hy.1) _
  simp only [ConeSpaceToConeEqnData.SpaceConsCondition, fieldDetIdentity, lt_div_iff₀ hpos]

private def expInProof_74 (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma isOpenExp (m η : ℝ) : IsOpen (expInProof_74 m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma expInclusion (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → expInProof_74 m η ⊆ expInProof_74 m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma addLtExp {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private lemma consMemExp {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {y : Space N}
    (hy : y ∈ C.pts) (h : C.SpaceConsCondition δ φ y) :
    ∃ η > 0, ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ expInProof_74 n η := by
  obtain ⟨c, hc, h1, h2⟩ := (expIff_4 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := addLtExp (b := (fieldDetIdentity C δ φ y c).2.1) h1 h2
  exact ⟨η, hη, c, hc, h3, h4⟩

private lemma ptsMembership_2 (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {S : Set (Space N)} (hS : IsCompact S)
    {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.pts → ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.pts →
      ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', existsCongr, ht⟩
    have hminImpl : 0 < min η η' := lt_min hη existsCongr
    refine ⟨min η η', hminImpl, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy hyCImpl
      obtain ⟨c, hc, hOneBound_27⟩ := hy hyCImpl
      exact ⟨c, hc, hmono _ _ hminImpl (min_le_left _ _) hOneBound_27⟩
    · filter_upwards [ht] with y hy hyCImpl
      obtain ⟨c, hc, hOneBound_27⟩ := hy hyCImpl
      exact ⟨c, hc, hmono _ _ hminImpl (min_le_right _ _) hOneBound_27⟩
  · intro x hx
    obtain ⟨η, hη, c₀, hc₀, hSubalgebraEqSubmodule⟩ := h x hx
    have logHeightLeFinrank := oMembership_20 hG hF hφ hc₀ ((hO η).mem_nhds hSubalgebraEqSubmodule)
    refine ⟨interior {y | y ∈ C.pts → ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 logHeightLeFinrank), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma ptsMembership (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n}
    {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.pts, detIdentity y = 1 → ∃ η > 0, ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.pts, ∃ c, C.BijectiveOfRealCondition y c ∧ fieldDetIdentity C δ φ y c ∈ O η := by
  obtain ⟨η, hη, logHeightLeFinrank⟩ := ptsMembership_2 hG hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := arithmeticPos_2 hy.1
  set r : ℝ := Real.sqrt (detIdentity y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have ha : a ≠ 0 := by simp [a, hr.ne']
  have hay : a • y ∈ C.pts := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have hnorm : detIdentity (a • y) = 1 := by
    rw [normIdentity_3]
    have : ‖a‖ = r⁻¹ := by simp [a, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨c, hc, hOneBound_27⟩ := logHeightLeFinrank.self_of_nhdsSet (a • y) ⟨hay, hnorm⟩ hay
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hyyImpl : a⁻¹ • a • y = y := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨fun j => a⁻¹ ^ ((1 : ℤ) - C.e) • c j, ?_, ?_⟩
  · have := powGt_33 hC ha' hc
    rwa [hyyImpl] at this
  · have := powIdentity_380 hG hF hφ hay c ha' (δ := δ)
    rw [hyyImpl] at this
    rwa [this]

private lemma ptsConditionGtA (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hP : PairPtsCondition) (hF : SpaceContinuousOnCondition)
    {C : ConeSpaceToConeEqnData N n} (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.PtsCondition_2 δ fun _ => a := by
  have hConstantCoeffEqZero : ContDiffOnCondition (fun _ : Space N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨m, hm, hallImpl⟩ := ptsMembership hG hC hF (C := C) (δ := δ) hConstantCoeffEqZero
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨c, hc⟩ := (hP N n C.toPair y hy).1
      set j : Fin n := ⟨0, hn⟩
      set K := ∑ i, C.natDegreeIdentity δ (fun _ => 0) y (sumEqRange C.field y (c i))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      set s : ℝ := Real.sqrt (n / (|K| + 1))
      have hs2Impl : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (by positivity)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hb : sumEqRange C.value y (c j) = ∑ i, (Pi.single j.succ (1 : ℂ) : Fin (n + 1) → ℂ) i • C.finrankEqLogHeight y c i := by
        simp [Pi.single_apply, Pair.finrankEqLogHeight]
      obtain ⟨hc', transvectionInProof_6, hsum⟩ := updateEqSucc hG hF hConstantCoeffEqZero hc j (c j) _ hb (by simp) hs hs
      rw [Function.update_eq_self j (fun i => (s : ℂ) • c i)] at hc' transvectionInProof_6 hsum
      have hK : C.natDegreeIdentity δ (fun _ => 0) y (sumEqRange C.field y (c j)) +
          ∑ i ∈ Finset.univ \ {j}, C.natDegreeIdentity δ (fun _ => 0) y (sumEqRange C.field y (c i)) = K := by
        exact (Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
          (fun i => C.natDegreeIdentity δ (fun _ => 0) y (sumEqRange C.field y (c i)))).symm
      have hFieldEqPow : ∑ i, C.natDegreeIdentity δ (fun _ => 0) y (sumEqRange C.field y ((s : ℂ) • c i)) = s ^ 2 * K := by
        rw [hsum, ← hK]; ring
      have hg0 : 0 < cardEqT (C.finrankEqLogHeight y c) := ((hG C.P (n + 1)).1 _).2.1.2 hc.2
      have hByIdentity_143 : 0 < cardEqT (C.finrankEqLogHeight y fun i => (s : ℂ) • c i) := by
        rw [transvectionInProof_6]; simp only [Pi.single_eq_same, norm_one, one_pow, one_mul]; positivity
      have infinitePlaceInProof_41 : 0 < (fieldDetIdentity C δ (fun _ => 0) y fun i => (s : ℂ) • c i).2.2.1 :=
        div_pos hByIdentity_143 (pow_pos (arithmeticPos_2 hy.1) _)
      refine ⟨_, half_pos infinitePlaceInProof_41, _, hc', ?_, half_lt_self infinitePlaceInProof_41⟩
      show ∑ i, C.natDegreeIdentity δ (fun _ => 0) y (sumEqRange C.field y ((s : ℂ) • c i)) < n
      rw [hFieldEqPow, hs2Impl]
      have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
        mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have h2 : n / (|K| + 1) * |K| < n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
      linarith)
  refine ⟨-Real.log m, ⟨contDiffOn_const, fun _ _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨c, hc, hsum, hlt⟩ := hallImpl y hy
  have hform : ∀ V, C.natDegreeIdentity δ (fun _ => -Real.log m) y V = C.natDegreeIdentity δ (fun _ => 0) y V := by
    intro V; simp [ConeSpaceToConeEqnData.natDegreeIdentity, fderivInProof]
  refine (expIff_4 hy).2 ⟨c, hc, ?_, ?_⟩
  · simpa [fieldDetIdentity, hform] using hsum
  · simpa [fieldDetIdentity, Real.exp_log hm] using hlt

private lemma ptsCondition_2 (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n}
    {δ : ℝ} {φ : Space N → ℝ} (h : C.PtsCondition_2 δ φ) : ∀ᶠ δ' in 𝓝 δ, C.PtsCondition_2 δ' φ := by
  obtain ⟨η, hη, hallImpl⟩ := ptsMembership hG hC hF h.1 (isOpenExp n) (expInclusion n)
    (fun y hy _ => consMemExp hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' hLe_2
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := hallImpl y hy
  have hBallMembership_7 : ∀ j, 0 ≤ measurableEqCons y (sumEqRange C.field y (c j)) := fun j =>
    ((hG N 0).2 y hy.1).2 (sumEqRange C.field y (c j)) |>.2.1
  have hj : ∀ j, C.natDegreeIdentity δ' φ y (sumEqRange C.field y (c j)) ≤
      C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)) + η * measurableEqCons y (sumEqRange C.field y (c j)) := by
    intro j
    set V := sumEqRange C.field y (c j)
    have e : C.natDegreeIdentity δ' φ y V = C.natDegreeIdentity δ φ y V + (δ' - δ) * (C.natDegreeIdentity (δ + 1) φ y V - C.natDegreeIdentity δ φ y V) := by
      simp only [ConeSpaceToConeEqnData.natDegreeIdentity]; ring
    have a₀ := ((hb₀ y hy).2 V).1
    have a₁ := ((hb₁ y hy).2 V).1
    have k₁ : (δ' - δ) * (C.natDegreeIdentity (δ + 1) φ y V - C.natDegreeIdentity δ φ y V) ≤ |δ' - δ| * ((|b₀| + |b₁|) * measurableEqCons y V) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [hBallMembership_7 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * measurableEqCons y V) ≤ η * measurableEqCons y V := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLe_2.le (hBallMembership_7 j)
    linarith
  have hsum : ∑ j, C.natDegreeIdentity δ' φ y (sumEqRange C.field y (c j)) ≤ ∑ j, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)) +
      η * |∑ j, measurableEqCons y (sumEqRange C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hBallMembership_7 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (expIff_4 hy).2 ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [fieldDetIdentity]; linarith)) h2

private lemma expIffPts (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) {a : ℂ} (ha : a ≠ 0)
    (h : C.SpaceConsCondition δ φ y) : C.SpaceConsCondition δ φ (a • y) := by
  obtain ⟨c, hc, h1, h2⟩ := (expIff_4 hy).1 h
  have hay : a • y ∈ C.pts := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have e := powIdentity_380 hG hF hφ hy c ha (δ := δ)
  refine (expIff_4 hay).2 ⟨_, powGt_33 hC ha hc, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma existsPtsEqnCondition (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {S : Set (Space N)} (hSC : S ⊆ C.pts) (hS : IsCompact S)
    (h : ∀ y ∈ S, C.SpaceConsCondition δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.pts → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.EqnCondition y V → fderivInProof ψ y V ≤ fderivInProof φ y V + η * measurableEqCons y V) → C.SpaceConsCondition δ ψ y := by
  obtain ⟨η, hη, logHeightLeFinrank⟩ := ptsMembership_2 hG hF hφ hS (isOpenExp n)
    (expInclusion n) (fun y hy => consMemExp (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [logHeightLeFinrank] with y hy hyCImpl ψ hψ hBallMembership_4
  obtain ⟨c, hc, h1, h2⟩ := hy hyCImpl
  have hBallMembership_7 : ∀ j, 0 ≤ measurableEqCons y (sumEqRange C.field y (c j)) := fun j =>
    ((hG N 0).2 y hyCImpl.1).2 (sumEqRange C.field y (c j)) |>.2.1
  have hj : ∀ j, C.natDegreeIdentity δ ψ y (sumEqRange C.field y (c j)) ≤
      C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)) + η * measurableEqCons y (sumEqRange C.field y (c j)) := by
    intro j
    have := hBallMembership_4 (sumEqRange C.field y (c j)) ((C.fibre y hyCImpl).1 (c j))
    simp only [ConeSpaceToConeEqnData.natDegreeIdentity]; linarith
  have hsum : ∑ j, C.natDegreeIdentity δ ψ y (sumEqRange C.field y (c j)) ≤ ∑ j, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)) +
      η * |∑ j, measurableEqCons y (sumEqRange C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hBallMembership_7 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < detIdentity y ^ ((n + 1) * (C.k + 1)) := pow_pos (arithmeticPos_2 hyCImpl.1) _
  refine ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * detIdentity y ^ ((n + 1) * (C.k + 1)) < cardEqT (C.finrankEqLogHeight y c) := by
    have := h2; simp only [fieldDetIdentity] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem ptsCondition : PtsConditionCondition := by
  intro hG hC hP hF N n C δ hn
  refine ⟨ptsConditionGtA hG hC hP hF δ hn, fun φ hφ => ptsCondition_2 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun a ha h => expIffPts hG hC hF hφ hy ha h,
      toPairFibre_2 hG hP hF hφ hn hy, fun V hV hneg => valuationBoundSwap hG hP hF hφ hn hy hV hneg⟩,
    fun φ hφ S hSC hS h => existsPtsEqnCondition hG hF hφ hSC hS h⟩

end Arithmetic.Hyperbolic.Log
