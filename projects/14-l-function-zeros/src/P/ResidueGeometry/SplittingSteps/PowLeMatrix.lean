module

public import P.ResidueGeometry.SplittingSteps.OnePointCore
public import P.ResidueGeometry.SplittingSteps.FibClip

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BotEqZeroGoodReductionTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.WiExistsFinSuccTheory ArtinLSeries.BoxTileEstimates.SubmoduleSystemSubCondition

private def matrixInProof_760 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private theorem matrixEqSupportMonomial_7 : intMatrixCast ℚ matrixInProof_760 = BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint ℚ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [matrixInProof_760, intMatrixCast, BinaryForms.toZeroMatrix]

private theorem primeAlgebraMapNe (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : AlgebraicClosureZMod P) ≠ (b : AlgebraicClosureZMod P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (AlgebraicClosureZMod P)).injective
  simpa [map_intCast] using hab

private def onePoint_16 (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) : Fin (m + 1) → OnePoint (AlgebraicClosureZMod P) :=
  Fin.snoc (α := fun _ => OnePoint (AlgebraicClosureZMod P)) (onePoint_8 P cs) OnePoint.infty

private theorem injectiveOnePoint_3 (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (onePoint_16 P cs) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => simp [onePoint_16, onePoint_8] at hab
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [onePoint_16, onePoint_8] at hab
    | cast b =>
      simp only [onePoint_16, Fin.snoc_castSucc, onePoint_8] at hab
      by_contra hNeInProof
      exact primeAlgebraMapNe P (fun h => hNeInProof (congrArg _ (hinj h))) (OnePoint.coe_injective hab)

open Classical in
private theorem insertIffRange (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) (t : OnePoint (AlgebraicClosureZMod P)) :
    t ∈ insert OnePoint.infty (Finset.univ.image (onePoint_8 P cs)) ↔ t ∈ Set.range (onePoint_16 P cs) := by
  constructor
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Fin.last m, by simp [onePoint_16]⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u.castSucc, by simp [onePoint_16]⟩
  · rintro ⟨u, rfl⟩
    induction u using Fin.lastCases with
    | last => simp [onePoint_16]
    | cast u => simp [onePoint_16]

private theorem logBound_512 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogLePow_23 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have realInProof_46 : (0 : ℝ) < H := by exact_mod_cast hH
  have hIdealEqPosOfNeZero : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul realInProof_46.ne' (by positivity)]
  linarith

private theorem logBound_495 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogLePow_23 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (logBound_512 hH hLogLePow_23 hpos) (by positivity)

private theorem castSuccIdentity_10 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {m : ℕ} (D : BinaryForms.Data w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = zMod_9 (cs v)) (hgl : D.g (Fin.last m) = BinaryForms.toZeroMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ} (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A (m + 1), E.toData = D ∧ (∀ v : Fin m, E.existsIsUnitFactorial v.castSucc = !![1, -cs v; 0, 1]) ∧
      E.existsIsUnitFactorial (Fin.last m) = matrixInProof_760 ∧ 1 ≤ E.H ∧ Real.log E.H ≤ T ^ 2 := by
  classical
  let CoeffWeightedHomogeneousComponent : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  have hH : ∀ v, 1 + (cs v).natAbs ≤ CoeffWeightedHomogeneousComponent := by
    intro v
    have hvImpl : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    simp only [CoeffWeightedHomogeneousComponent]
    omega
  have hHImpl : maxEntryNatAbs matrixInProof_760 ≤ CoeffWeightedHomogeneousComponent := by
    unfold maxEntryNatAbs
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases i <;> fin_cases l <;> simp [matrixInProof_760, CoeffWeightedHomogeneousComponent]
  let existsIsUnitFactorial : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => !![1, -cs v; 0, 1]) matrixInProof_760
  refine ⟨ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.mk D existsIsUnitFactorial ?_ ?_ hfin CoeffWeightedHomogeneousComponent ?_, rfl, fun v => by simp [existsIsUnitFactorial], by simp [existsIsUnitFactorial], by simp [CoeffWeightedHomogeneousComponent], ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simp [existsIsUnitFactorial, hgl, matrixEqSupportMonomial_7]
    | cast v =>
      rw [hg v]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [existsIsUnitFactorial, zMod_9, intMatrixCast]
  · intro v
    induction v using Fin.lastCases with
    | last => simp [existsIsUnitFactorial, matrixInProof_760, Matrix.det_fin_two]
    | cast v => simp [existsIsUnitFactorial, Matrix.det_fin_two]
  · intro v
    induction v using Fin.lastCases with
    | last => simpa [existsIsUnitFactorial] using hHImpl
    | cast v =>
      unfold maxEntryNatAbs
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, l⟩ := q
      have := hH v
      fin_cases i <;> fin_cases l <;> simp [existsIsUnitFactorial] <;> omega
  show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
  rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | hNeInProof
  · rw [h0, Finset.sup_empty]
    simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
    positivity
  · obtain ⟨v, -, hvImpl⟩ := Finset.exists_mem_eq_sup _ hNeInProof (fun v => (cs v).natAbs)
    rw [hvImpl]
    have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [h1]
    exact differentiableOnEqExp v

private theorem extIffLastCases {A : ArithmeticGaussianGeometry} {m : ℕ} (D : BinaryForms.Data A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = zMod_9 (cs v)) (hgl : D.g (Fin.last m) = BinaryForms.toZeroMatrix OnePoint.infty)
    (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.subalgebraMvPolynomial ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  induction v using Fin.lastCases with
  | last =>
    simp [BinaryForms.Data.natDegreeNeEval, hgl, BinaryForms.toZeroMatrix]
  | cast v =>
    have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
    intro h'
    apply h
    simp only [BinaryForms.Data.natDegreeNeEval, hg v, zMod_9] at h'
    simp at h'
    linear_combination h'

open Classical in
theorem resIdentity_49 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {m : ℕ} (D : BinaryForms.Data w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = zMod_9 (cs v)) (hgl : D.g (Fin.last m) = BinaryForms.toZeroMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.EvalGtNcardCondition (existsLinearMapMkContinuous w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P cs v) = w.A.reduceFiltration P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.reduceFiltration P (D.z (Fin.last m)) →
        dist (w.A.reduceFiltration P (D.saturatedFiltration.fiber ((s : ℚ), 1)))
          (frobeniusLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P cs))) z
            ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ^ 2 ≤ 4 * D.sumR * K := by
  classical
  obtain ⟨E, hE, hgzImpl, hLastCases_8, expInProof_149, hLogLePow_23⟩ := castSuccIdentity_10 w D cs hg hgl hfin differentiableOnEqExp
  subst hE
  obtain ⟨evalInProof_2, hEvalGoodReduction, hsum, hred⟩ := w.bGt.goodReduction E
  have hbound : ∑ P ∈ ω.S, evalInProof_2 P * Real.log P ≤ existsLinearMapMkContinuous w E.toData T := by
    refine (hsum ω.S).trans ?_
    unfold existsLinearMapMkContinuous
    have h2 := logBound_495 (R := E.sumR) expInProof_149 hLogLePow_23
    have h3 : 0 ≤ 2 * (E.sumR : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := TotalDegreeRegularCondition.mulGt ω evalInProof_2 hEvalGoodReduction hK hbound
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz hzi
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := injectiveOnePoint_3 P hinj
  have mulLeAdd : ∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (onePoint_16 P cs v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [mvPolynomialInProof_32, hLastCases_8, matrixInProof_760, BinaryForms.homogeneousCoords, onePoint_16]
    | cast v => simp [mvPolynomialInProof_32, hgzImpl v, BinaryForms.homogeneousCoords, onePoint_16, onePoint_8]
  obtain ⟨E', hEImpl⟩ := E.existsResInt P (pairwiseGtMul E P (onePoint_16 P cs) hnd mulLeAdd)
  have h1 : frobeniusLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P cs))) z
      ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = E'.saturatedFiltration.fiber (BinaryForms.homogeneousCoords ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) := by
    refine singleLeSumZeroLeEq (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P cs))) z _ E' (onePoint_16 P cs)
      (insertIffRange P cs) ?_ ?_
    · intro v
      have := mulLeAdd v
      simp only [mvPolynomialInProof_32] at this
      simp only [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, intMatrixCast, Matrix.map_apply]
      exact this
    · intro v
      induction v using Fin.lastCases with
      | last => rw [hEImpl.2.1 (Fin.last m)]; simpa [onePoint_16] using hzi.symm
      | cast v => rw [hEImpl.2.1 v.castSucc]; simpa [onePoint_16] using (hz v).symm
  have hSMemQ : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  have hoff' : E'.subalgebraMvPolynomial (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      simp [BinaryForms.Data.natDegreeNeEval, hEImpl.1, intMatrixCast, Matrix.map_apply, hLastCases_8, matrixInProof_760]
    | cast v =>
      intro h'
      apply primeAlgebraMapNe P (fun h => hsne v h.symm)
      simp only [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v.castSucc, intMatrixCast, Matrix.map_apply, hgzImpl v] at h'
      simp at h'
      linear_combination h'
  have hd := (hred P E' hEImpl).2 (s, 1) hoff'
  have hq : atTopElim (s, 1) = ((s : ℚ), 1) := by simp [atTopElim]
  rw [hq, ← BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData (extIffLastCases E.toData cs hg hgl s hSMemQ)] at hd
  have hptImpl : BinaryForms.homogeneousCoords ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = ((s : AlgebraicClosureZMod P), 1) := by simp [BinaryForms.homogeneousCoords]
  have hHoffIdentity : E'.subalgebraMvPolynomial ((s : AlgebraicClosureZMod P), 1) := by simpa using hoff'
  rw [h1, hptImpl, BinaryForms.Data.stepIdentityUnusedVariablesEq E' hHoffIdentity]
  have hd' : dist (w.A.reduceFiltration P (E.toData.saturatedFiltration.fiber ((s : ℚ), 1))) (E'.ringHomBound ((s : AlgebraicClosureZMod P), 1)) ^ 2 ≤
      4 * E.sumR * evalInProof_2 P := by simpa using hd
  refine hd'.trans ?_
  have := hEvalGoodReduction P
  have hCardLeR : (0 : ℝ) ≤ 4 * E.sumR := by positivity
  nlinarith [hPK.le]

theorem isRatNatAbs (w : ZeroFreeHalfPlane.PairMemDomUpperData) {m : ℕ} (D : BinaryForms.Data w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = zMod_9 (cs v)) (hgl : D.g (Fin.last m) = BinaryForms.toZeroMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (logInProof_155 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    IsRat w.d ((D.saturatedFiltration.fiber ((s : ℚ), 1)).shift (-∑ v, (D.z v).firstMoment)) (2 * (D.sumR : ℝ)) (logInProof_47 w D T) := by
  obtain ⟨E, hE, -, -, expInProof_149, hLogLePow_23⟩ := castSuccIdentity_10 w D cs hg hgl hfin differentiableOnEqExp
  subst hE
  have hoff := extIffLastCases E.toData cs hg hgl s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  have hm : (E.toData.saturatedFiltration.fiber ((s : ℚ), 1)).firstMoment = ∑ v, (E.toData.z v).firstMoment := BinaryForms.Data.sumIdentity_3 E.toData hp0
  have hlab := BinaryForms.Data.onePointInfty E.toData hp0
  have hENNRealGt : ArithmeticProofFramework.totalRank (w.A.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.A.mass
  refine ⟨(ArithmeticGaussianGeometry.massInProof E.toData E.fin hp0).natAbsInProof _, ?_, ?_, ?_⟩
  · rw [ArithmeticProofFramework.L2Filtration.natAbsEqAdd, hENNRealGt, hm]; ring
  · have hr := (ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.leBotIffLtCeil hlab).natAbsInProof (-∑ v, (E.toData.z v).firstMoment)
    have hab : |-∑ v, (E.toData.z v).firstMoment| ≤ (E.toData.sumR : ℝ) := by
      rw [abs_neg, ← hm]; exact ((ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.leBotIffLtCeil hlab).filterLeB hENNRealGt).2
    exact hr.mono (by linarith)
  · have hD1 := w.d.natAbsEqMul_2 1 (-∑ v, (E.toData.z v).firstMoment) (E.toData.saturatedFiltration.fiber ((s : ℚ), 1))
    rw [one_smul, NNReal.coe_one, one_mul] at hD1
    rw [hD1]
    have hfh := w.bGt.clsInProof E (s, 1) isCoprime_one_right (by simpa [atTopElim] using hoff)
    have hq : atTopElim (s, 1) = ((s : ℚ), 1) := by simp [atTopElim]
    rw [hq] at hfh
    rw [BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hoff]
    have hFinrankIdentity : ht (s, 1) ≤ T ^ 2 := by
      unfold ht
      refine le_trans ?_ logInProof_155
      apply Real.log_le_log (by simp)
      simp only [Int.natAbs_one]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      · simp
    have h2 := logBound_495 (R := E.sumR) expInProof_149 hLogLePow_23
    have h5 : (E.sumR : ℝ) ^ 2 * ht (s, 1) ≤ (E.sumR : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left hFinrankIdentity (by positivity)
    unfold logInProof_47
    nlinarith [h2, h5]


open Classical in
theorem powLeMatrix_21 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {m : ℕ} (D : BinaryForms.Data w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = zMod_9 (cs v)) (hgl : D.g (Fin.last m) = BinaryForms.toZeroMatrix OnePoint.infty)
    (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (logInProof_155 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.IsHomogeneousSubalgebraCondition y R B e) (hy0 : y.firstMoment = 0) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : 2 * (D.sumR : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.EvalGtNcardCondition ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P cs v) = w.A.reduceFiltration P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.reduceFiltration P (D.z (Fin.last m)) →
        b ≤ conePairing (frobeniusLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P cs))) z
          ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) (w.A.reduceFiltration P y))
    (hε : ε + existsLinearMapMkContinuous w D T / (K * ω.Λ) + (logInProof_47 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.sumR * K) * radius y - ((radius (D.saturatedFiltration.fiber ((s : ℚ), 1)) + radius y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) y := by
  classical
  set c : ℝ := -∑ v, (D.z v).firstMoment with hc
  have hOnePoint_8 := isRatNatAbs w D cs hg hgl hfin hT differentiableOnEqExp s hs logInProof_155
  have hx : w.IsHomogeneousSubalgebraCondition ((D.saturatedFiltration.fiber ((s : ℚ), 1)).shift c) (2 * (D.sumR : ℝ)) (logInProof_47 w D T) 0 :=
    ⟨_, hOnePoint_8, (dist_self _).le⟩
  have valuationAlgebraMap_5 := resIdentity_49 w ω D cs hg hgl hfin hT differentiableOnEqExp s hK
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω h valuationAlgebraMap_5
  have hb : ω.EvalGtNcardCondition (ε + existsLinearMapMkContinuous w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.sumR * K) * radius y ≤ conePairing (w.A.reduceFiltration P ((D.saturatedFiltration.fiber ((s : ℚ), 1)).shift c)) (w.A.reduceFiltration P y) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hlowImpl⟩, hnr⟩
    have hred : w.A.reduceFiltration P ((D.saturatedFiltration.fiber ((s : ℚ), 1)).shift c) =
        (w.A.reduceFiltration P (D.saturatedFiltration.fiber ((s : ℚ), 1))).shift c :=
      L2Filtration.ext (funext fun a => by simp [ArithmeticGaussianGeometry.reduceFiltration])
    rw [hred, ArithmeticProofFramework.L2Filtration.matrixIdentity_33, (resIdentity_2 P y).1, hy0, mul_zero, add_zero]
    have hnd := injectiveOnePoint_3 P hinj
    let z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F :=
      Function.extend (onePoint_16 P cs) (fun v => w.A.reduceFiltration P (D.z v)) 0
    have hzI : ∀ v, z (onePoint_16 P cs v) = w.A.reduceFiltration P (D.z v) := fun v => hnd.extend_apply _ _ v
    have hz : ∀ v, z (onePoint_8 P cs v) = w.A.reduceFiltration P (D.z v.castSucc) := by
      intro v; simpa [onePoint_16] using hzI v.castSucc
    have hzi : z OnePoint.infty = w.A.reduceFiltration P (D.z (Fin.last m)) := by
      simpa [onePoint_16] using hzI (Fin.last m)
    have h1 := hlowImpl z hz hzi
    have h2 := hnr hinj hsne z hz hzi
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := matrixLeDist_2 (w.A.reduceFiltration P y) (w.A.reduceFiltration P (D.saturatedFiltration.fiber ((s : ℚ), 1)))
      (frobeniusLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P cs))) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
    rw [ArithmeticGaussianGeometry.resIdentity_3, matrixIdentity (w.A.reduceFiltration P y), matrixIdentity (w.A.reduceFiltration P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (valueNonneg y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (ArakelovDegree.valueNonneg_4 w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ logInProof_47 w D T := (ArakelovDegree.valueNonneg_4 w.d hOnePoint_8.fin).trans hOnePoint_8.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.sumR; linarith
  have hMulEqLtOfLtOfLe : 0 < K * ω.Λ := mul_pos hK ω.hValuePos_5
  have htermImpl : 0 ≤ (logInProof_47 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ hMulEqLtOfLtOfLe.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have hSubMemPow : ε + existsLinearMapMkContinuous w D T / (K * ω.Λ) < 1 := by linarith
  have hD := ArtinLSeries.BoxTileEstimates.LeMinLeSqrtOfSqLeTheory.powLeMatrix_13 w hx hy hδ hS hS' hK ω hb hSubMemPow hε
  rw [zero_add, ArithmeticProofFramework.L2Filtration.matrixIdentity_33, hy0, mul_zero, add_zero] at hD
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hsq : radius ((D.saturatedFiltration.fiber ((s : ℚ), 1)).shift c) ^ 2 ≤ radius (D.saturatedFiltration.fiber ((s : ℚ), 1)) ^ 2 := by
    rw [← matrixEqPow, ← matrixEqPow, ArithmeticProofFramework.L2Filtration.matrixIdentity_33, hOnePoint_8.mean, mul_zero, add_zero,
      ArithmeticProofFramework.L2Filtration.matrixIdentity_26, BinaryForms.Data.sumIdentity_3 D hp0]
    nlinarith [sq_nonneg c]
  have hnx : radius ((D.saturatedFiltration.fiber ((s : ℚ), 1)).shift c) ≤ radius (D.saturatedFiltration.fiber ((s : ℚ), 1)) := by
    nlinarith [valueNonneg ((D.saturatedFiltration.fiber ((s : ℚ), 1)).shift c), valueNonneg (D.saturatedFiltration.fiber ((s : ℚ), 1))]
  have he0 : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
  have hE0 : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by have := Real.sqrt_nonneg (8 * S * K); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hnx hE0]

end ArtinLSeries.BoxTileEstimates.BotEqZeroGoodReductionTheory
