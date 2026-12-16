module

public import P.ResidueConePoints.ProjectiveLinePoints.OnePointInfty
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
public import P.EntropyEstimates.ShiftedEntropyInequality.PowLeMatrix
public import P.ResidueGeometry.SplittingSteps.FibClip

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.SubmoduleSystemSubCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.WiExistsFinSuccTheory

def existsLinearMapMkContinuous (w : ZeroFreeHalfPlane.PairMemDomUpperData) {m : ℕ} (D : BinaryForms.Data w.A.M m) (T : ℝ) : ℝ :=
  2 * D.sumR * (∑ v, w.d.D (D.z v) + 2000 * (D.sumR : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.sumR)))

def logInProof_47 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {m : ℕ} (D : BinaryForms.Data w.A.M m) (T : ℝ) : ℝ :=
  ∑ v, w.d.D (D.z v) + (D.sumR : ℝ) ^ 2 * T ^ 2 + 2000 * (D.sumR : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.sumR))

private theorem primeAlgebraMapNe_2 (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : AlgebraicClosureZMod P) ≠ (b : AlgebraicClosureZMod P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (AlgebraicClosureZMod P)).injective
  simpa [map_intCast] using hab

private theorem injectiveInProof_235 (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (onePoint_8 P cs) := by
  intro a b hab
  by_contra hNeInProof
  exact primeAlgebraMapNe_2 P (fun h => hNeInProof (hinj h)) (OnePoint.coe_injective hab)

private theorem logBound_348 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogLePow_23 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have realInProof_46 : (0 : ℝ) < H := by exact_mod_cast hH
  have hIdealEqPosOfNeZero : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul realInProof_46.ne' (by positivity)]
  linarith

private theorem logBound_295 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (hLogLePow_23 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (logBound_348 hH hLogLePow_23 hpos) (by positivity)

private theorem logIdentity_27 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {m : ℕ} (D : BinaryForms.Data w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = zMod_9 (cs v)) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ}
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A m, E.toData = D ∧ (∀ v, E.existsIsUnitFactorial v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let existsIsUnitFactorial : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let CoeffWeightedHomogeneousComponent : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.mk D existsIsUnitFactorial ?_ ?_ hfin CoeffWeightedHomogeneousComponent ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [existsIsUnitFactorial, zMod_9, intMatrixCast]
  · intro v
    simp [existsIsUnitFactorial, Matrix.det_fin_two]
  · intro v
    unfold maxEntryNatAbs
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have hvImpl : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [existsIsUnitFactorial] <;> omega
  · simp [CoeffWeightedHomogeneousComponent]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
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

private theorem dataCast {A : ArithmeticGaussianGeometry} {m : ℕ} (D : BinaryForms.Data A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = zMod_9 (cs v)) (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.subalgebraMvPolynomial ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
  intro h'
  apply h
  simp only [BinaryForms.Data.natDegreeNeEval, hg v, zMod_9] at h'
  simp at h'
  linear_combination h'

open Classical in
theorem resLeMul (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {m : ℕ} (D : BinaryForms.Data w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = zMod_9 (cs v)) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ}
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.EvalGtNcardCondition (existsLinearMapMkContinuous w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P cs v) = w.A.reduceFiltration P (D.z v)) →
        dist (w.A.reduceFiltration P (D.saturatedFiltration.fiber ((s : ℚ), 1)))
          (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P cs)) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ^ 2 ≤
            4 * D.sumR * K := by
  classical
  obtain ⟨E, hE, hgzImpl, expInProof_149, hLogLePow_23⟩ := logIdentity_27 w D cs hg hfin differentiableOnEqExp
  subst hE
  obtain ⟨evalInProof_2, hEvalGoodReduction, hsum, hred⟩ := w.bGt.goodReduction E
  have hbound : ∑ P ∈ ω.S, evalInProof_2 P * Real.log P ≤ existsLinearMapMkContinuous w E.toData T := by
    refine (hsum ω.S).trans ?_
    unfold existsLinearMapMkContinuous
    have h2 := logBound_295 (R := E.sumR) expInProof_149 hLogLePow_23
    have h3 : 0 ≤ 2 * (E.sumR : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := TotalDegreeRegularCondition.mulGt ω evalInProof_2 hEvalGoodReduction hK hbound
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := injectiveInProof_235 P hinj
  have mulLeAdd : ∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (onePoint_8 P cs v)) = 0 := by
    intro v
    simp [mvPolynomialInProof_32, hgzImpl v, BinaryForms.homogeneousCoords, onePoint_8]
  have hSMemQ : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  obtain ⟨E', hEImpl⟩ := E.existsResInt P (pairwiseGtMul E P (onePoint_8 P cs) hnd mulLeAdd)
  have h1 : frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P cs)) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      E'.saturatedFiltration.fiber (BinaryForms.homogeneousCoords ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) := by
    refine singleLeSumZeroLeEq (P : ℕ) (Finset.univ.image (onePoint_8 P cs)) z _ E' (onePoint_8 P cs) ?_ ?_ ?_
    · intro v; simp
    · intro v
      have := mulLeAdd v
      simp only [mvPolynomialInProof_32] at this
      simp only [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, intMatrixCast, Matrix.map_apply]
      exact this
    · intro v; rw [hEImpl.2.1 v, hz v]
  have hoff' : E'.subalgebraMvPolynomial (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    intro h'
    apply primeAlgebraMapNe_2 P (fun h => hsne v h.symm)
    simp only [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, intMatrixCast, Matrix.map_apply, hgzImpl v] at h'
    simp at h'
    linear_combination h'
  have hd := (hred P E' hEImpl).2 (s, 1) hoff'
  have hq : atTopElim (s, 1) = ((s : ℚ), 1) := by simp [atTopElim]
  rw [hq, ← BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData (dataCast E.toData cs hg s hSMemQ)] at hd
  have hptImpl : BinaryForms.homogeneousCoords ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = ((s : AlgebraicClosureZMod P), 1) := by simp [BinaryForms.homogeneousCoords]
  have hHoffIdentity : E'.subalgebraMvPolynomial ((s : AlgebraicClosureZMod P), 1) := by simpa using hoff'
  rw [h1, hptImpl, BinaryForms.Data.stepIdentityUnusedVariablesEq E' hHoffIdentity]
  have hd' : dist (w.A.reduceFiltration P (E.toData.saturatedFiltration.fiber ((s : ℚ), 1))) (E'.ringHomBound ((s : AlgebraicClosureZMod P), 1)) ^ 2 ≤
      4 * E.sumR * evalInProof_2 P := by simpa using hd
  refine hd'.trans ?_
  have := hEvalGoodReduction P
  have hCardLeR : (0 : ℝ) ≤ 4 * E.sumR := by positivity
  nlinarith [hPK.le]

theorem isRatLog (w : ZeroFreeHalfPlane.PairMemDomUpperData) {m : ℕ} (D : BinaryForms.Data w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = zMod_9 (cs v)) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ}
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (logInProof_155 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (spanUniv_33 : ∑ v, (D.z v).firstMoment = 0) :
    IsRat w.d (D.saturatedFiltration.fiber ((s : ℚ), 1)) D.sumR (logInProof_47 w D T) := by
  obtain ⟨E, hE, hgzImpl, expInProof_149, hLogLePow_23⟩ := logIdentity_27 w D cs hg hfin differentiableOnEqExp
  subst hE
  have hoff := dataCast E.toData cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨ArithmeticGaussianGeometry.massInProof E.toData E.fin hp0, ?_, ?_, ?_⟩
  · rw [BinaryForms.Data.sumIdentity_3 E.toData hp0]; exact spanUniv_33
  · exact ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.leBotIffLtCeil (BinaryForms.Data.onePointInfty E.toData hp0)
  · have hfh := w.bGt.clsInProof E (s, 1) isCoprime_one_right (by simpa [atTopElim] using hoff)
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
    have h2 := logBound_295 (R := E.sumR) expInProof_149 hLogLePow_23
    have h5 : (E.sumR : ℝ) ^ 2 * ht (s, 1) ≤ (E.sumR : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left hFinrankIdentity (by positivity)
    unfold logInProof_47
    nlinarith [h2, h5]

theorem matrixIdentity_308 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) (Y : (w.core P).W'.M.F) :
    conePairing (fibZMod (P : ℕ) C Z r) Y = conePairing (frobeniusLimit (P : ℕ) (C.map (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)))
      (fun t => (w.core P).evalEqZero_2 (Z (Function.invFun (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)) t)))
        (ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) r)) ((w.core P).evalEqZero_2 Y) := by
  rw [← ((w.core P).isometryDistEqEq_2 (fibZMod (P : ℕ) C Z r) Y).1]
  unfold fibZMod Core.evalEqZero_2
  rw [appRangeCondition]

open Classical in
theorem powLeMatrix_37 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {m : ℕ} (D : BinaryForms.Data w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = zMod_9 (cs v)) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T : ℝ}
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (logInProof_155 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (spanUniv_33 : ∑ v, (D.z v).firstMoment = 0)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.IsHomogeneousSubalgebraCondition y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.sumR : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.EvalGtNcardCondition ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_8 P cs v) = w.A.reduceFiltration P (D.z v)) →
        b ≤ conePairing (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P cs)) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) (w.A.reduceFiltration P y))
    (hε : ε + existsLinearMapMkContinuous w D T / (K * ω.Λ) + (logInProof_47 w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.sumR * K) * radius y - ((radius (D.saturatedFiltration.fiber ((s : ℚ), 1)) + radius y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) y := by
  classical
  have hOnePoint_8 := isRatLog w D cs hg hfin differentiableOnEqExp s hs logInProof_155 spanUniv_33
  have hx : w.IsHomogeneousSubalgebraCondition (D.saturatedFiltration.fiber ((s : ℚ), 1)) D.sumR (logInProof_47 w D T) 0 := ⟨_, hOnePoint_8, by simp⟩
  have valuationAlgebraMap_5 := resLeMul w ω D cs hg hfin differentiableOnEqExp s hK
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω h valuationAlgebraMap_5
  have hb : ω.EvalGtNcardCondition (ε + existsLinearMapMkContinuous w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.sumR * K) * radius y ≤ conePairing (w.A.reduceFiltration P (D.saturatedFiltration.fiber ((s : ℚ), 1))) (w.A.reduceFiltration P y) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hlowImpl⟩, hnr⟩
    have hnd := injectiveInProof_235 P hinj
    let z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F :=
      Function.extend (onePoint_8 P cs) (fun v => w.A.reduceFiltration P (D.z v)) 0
    have hz : ∀ v, z (onePoint_8 P cs v) = w.A.reduceFiltration P (D.z v) := fun v => hnd.extend_apply _ _ v
    have h1 := hlowImpl z hz
    have h2 := hnr hinj hsne z hz
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := matrixLeDist_2 (w.A.reduceFiltration P y) (w.A.reduceFiltration P (D.saturatedFiltration.fiber ((s : ℚ), 1)))
      (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_8 P cs)) z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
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
  rw [zero_add] at hD
  linarith [hD]

end ArtinLSeries.BoxTileEstimates.SubmoduleSystemSubCondition
