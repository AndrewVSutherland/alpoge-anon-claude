module

public import P.ResidueConePoints.ProjectiveLinePoints.OnePointInfty
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

def matrixInProof_555 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

def onePoint_23 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (AlgebraicClosureZMod P) :=
  fun v => ((c v : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))

theorem matrixEqZMod_4 (u : ℤ) : intMatrixCast ℚ (matrixInProof_555 u) = zMod_9 u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_555, zMod_9, intMatrixCast, Matrix.map_apply]

theorem matrixEqOne_83 (u : ℤ) : (matrixInProof_555 u).det = 1 := by
  simp [matrixInProof_555, Matrix.det_fin_two]

theorem mvPolynomialEqZero_46 (P : Nat.Primes) (u : ℤ) :
    mvPolynomialInProof_32 (matrixInProof_555 u) (BinaryForms.homogeneousCoords (((u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))) = 0 := by
  simp [mvPolynomialInProof_32, matrixInProof_555, BinaryForms.homogeneousCoords]

theorem univSupLeNatAbs (u : ℤ) : maxEntryNatAbs (matrixInProof_555 u) ≤ 1 + u.natAbs := by
  unfold maxEntryNatAbs
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_555]

theorem natAbsLeExp {u : ℤ} {T : ℝ} (h : Real.log (1 + |(u : ℝ)|) ≤ T ^ 2) :
    1 + u.natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
  apply Nat.le_floor
  have hpos : (0 : ℝ) < 1 + |(u : ℝ)| := by positivity
  have := (Real.log_le_iff_le_exp hpos).mp h
  push_cast
  rw [Nat.cast_natAbs]
  simpa using this

theorem logLePow_62 (T : ℝ) : Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ T ^ 2 := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
    have : 1 ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    exact_mod_cast this
  calc Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ Real.log (Real.exp (T ^ 2)) :=
        Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
    _ = T ^ 2 := Real.log_exp _

def matrixCast_15 {A : ArithmeticGaussianGeometry} {k : ℕ} (c : Fin k → ℤ) (D : BinaryForms.Data A.M k) (hg : ∀ v, D.g v = zMod_9 (c v))
    (hfin : ∀ v, A.IsFiniteStepGenerated (D.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H) : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k where
  toData := D
  existsIsUnitFactorial v := matrixInProof_555 (c v)
  cast v := by rw [hg v, matrixEqZMod_4]
  one v := matrixEqOne_83 _
  fin := hfin
  H := H
  bound v := (univSupLeNatAbs _).trans (hH v)

def snocMatrix_2 {A : ArithmeticGaussianGeometry} {k : ℕ} (c : Fin k → ℤ) (g' : Matrix (Fin 2) (Fin 2) ℤ) (D' : BinaryForms.Data A.M (k + 1))
    (hg : ∀ v : Fin k, D'.g v.castSucc = zMod_9 (c v)) (hgl : D'.g (Fin.last k) = intMatrixCast ℚ g')
    (hg' : g'.det = 1) (hfin : ∀ v, A.IsFiniteStepGenerated (D'.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H)
    (hHImpl : maxEntryNatAbs g' ≤ H) : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A (k + 1) where
  toData := D'
  existsIsUnitFactorial := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixInProof_555 (c v)) g'
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hgl]
    · simp [hg v, matrixEqZMod_4]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hg']
    · simp [matrixEqOne_83]
  fin := hfin
  H := H
  bound v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hHImpl
    · simpa using (univSupLeNatAbs _).trans (hH v)

theorem logLePow_61 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {Y : ℝ} (hY : 100 ≤ Y)
    (hCardLeR : (E.sumR : ℝ) ≤ Y) (hD0 : 0 ≤ ∑ v, d.D (E.z v)) (hD : ∑ v, d.D (E.z v) ≤ Y)
    (expInProof_149 : 1 ≤ E.H) (hH : Real.log E.H ≤ Y ^ 2) : 8 * logInProof_19 d E ≤ Y ^ 80 := by
  unfold logInProof_19
  have hY0Impl : 0 ≤ Y := by linarith
  have dirInProof_9 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hpowImpl : 96016 * Y ^ 5 ≤ Y ^ 80 := by
    have hLogIdentity_60 : (96016 : ℝ) ≤ Y ^ 75 := by
      have : (100 : ℝ) ^ 75 ≤ Y ^ 75 := pow_le_pow_left₀ (by norm_num) hY 75
      have h2 : (96016 : ℝ) ≤ 100 ^ 75 := by norm_num
      linarith
    have : Y ^ 80 = Y ^ 5 * Y ^ 75 := by ring
    rw [this]
    nlinarith [pow_nonneg hY0Impl 5]
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hpos
  · rw [h0]
    simp
    linarith [pow_nonneg hY0Impl 80]
  · have flipApply : (1 : ℝ) ≤ E.sumR := by exact_mod_cast hpos
    have hByIdentity_9 : (1 : ℝ) ≤ E.H := by exact_mod_cast expInProof_149
    have hL : Real.log (2 * E.H * E.sumR)  ≤ 3 * Y ^ 2 := by
      have e : (2 : ℝ) * E.H * E.sumR =    (2 * E.sumR) * E.H := by ring
      rw [e, Real.log_mul (by positivity)     (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos   (show (0 : ℝ) < 2 * E.sumR by positivity)
      nlinarith
    have hL0Impl : 0 ≤ Real.log (2 * E.H *    E.sumR) :=
      Real.log_nonneg (by nlinarith)
    have step : 2 * (E.sumR : ℝ) * (∑ v,   d.D (E.z v) + 2000 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)) ≤
        2 * Y * (Y + 2000 * Y ^ 2 * (3        * Y ^ 2)) := by
      have a1 : (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ Y ^ 2 * (3 * Y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ dirInProof_9  hCardLeR 2) hL hL0Impl (by positivity)
      have a2 : 0 ≤ ∑ v, d.D (E.z v) + 2000 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) := by positivity
      have a3 : ∑ v, d.D (E.z v) + 2000 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤
          Y + 2000 * Y ^ 2 * (3 * Y ^ 2) := by nlinarith
      have := mul_le_mul hCardLeR a3 a2 hY0Impl
      nlinarith
    have hHahnSeriesIdentity : Y ≤ Y ^ 4 := by
      have : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [pow_nonneg hY0Impl 4, pow_nonneg hY0Impl 5]

open Classical in
theorem maxDistinct (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T ε e₁ R B τ : ℝ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → ℤ) (i j : σ) {k : ℕ} (c : Fin k → ℤ)
    (D : BinaryForms.Data w.A.M k) (hT : 1 ≤ T) (hk : 1 ≤ k) (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (g' : Matrix (Fin 2) (Fin 2) ℤ) (hDetEqOne : g'.det = 1) (univSup_23 : (maxEntryNatAbs g' : ℝ) ≤ Real.exp (T ^ 2))
    (s' : ∀ P : Nat.Primes, OnePoint (AlgebraicClosureZMod P)) (hs' : ∀ P, mvPolynomialInProof_32 g' (BinaryForms.homogeneousCoords (s' P)) = 0)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective (Fin.snoc (α := fun _ => OnePoint (AlgebraicClosureZMod P)) (onePoint_23 P c) (s' P)))
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    (D' : BinaryForms.Data w.A.M (k + 1)) (hDiscrEqOne : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hzDImpl : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hRD : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    (hgl : D'.g (Fin.last k) = intMatrixCast ℚ g') (lastInProof_6 : (D'.R (Fin.last k) : ℝ) ≤ R)
    (hfl : w.A.IsFiniteStepGenerated (D'.z (Fin.last k))) (hDl : w.d.D (D'.z (Fin.last k)) ≤ B + R) :
    ∃ P ∈ ω.S, Function.Injective (Fin.snoc (α := fun _ => OnePoint (AlgebraicClosureZMod P)) (onePoint_23 P c) (s' P)) ∧
      (∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V) ∧
      (∀ v, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
        dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) ∧
      (∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F, (∀ v, z (onePoint_23 P c v) = w.A.reduceFiltration P (D.z v)) →
        ∀ s, radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ≤ radius (frobeniusLimit (P : ℕ) (Finset.univ.image (onePoint_23 P c)) z s) ^ 2) ∧
      (∀ z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F,
        (∀ v, z (Fin.snoc (α := fun _ => OnePoint (AlgebraicClosureZMod P)) (onePoint_23 P c) (s' P) v) = w.A.reduceFiltration P (D'.z v)) → ∀ s,
        radius (frobeniusLimit (P : ℕ) (Finset.univ.image (Fin.snoc (α := fun _ => OnePoint (AlgebraicClosureZMod P)) (onePoint_23 P c) (s' P))) z s) ^ 2
          ≤ radius (D'.saturatedFiltration.fiber (0, 1)) ^ 2 + 1) := by
  classical
  have hB : 0 ≤ B := (w.d.valueNonneg_4 (hfin ⟨0, hk⟩)).trans (hD ⟨0, hk⟩)
  have hR0Impl : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk⟩)
  have hε0 : 0 ≤ ε := by
    have h := hInjectiveGt
    unfold TotalDegreeRegularCondition.EvalGtNcardCondition at h
    exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
  have hH : ∀ v, 1 + (c v).natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := fun v => natAbsLeExp (differentiableOnEqExp v)
  have hHImpl : maxEntryNatAbs g' ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor univSup_23
  have hCastSuccEqZMod_3 : ∀ v : Fin k, D'.g v.castSucc = zMod_9 (c v) := fun v => (hDiscrEqOne v).trans (hg v)
  have hfin' : ∀ v, w.A.IsFiniteStepGenerated (D'.z v) := fun v => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · exact hfl
    · rw [hzDImpl v]; exact hfin v
  let E := matrixCast_15 c D hg hfin _ hH
  let E' := snocMatrix_2 c g' D' hCastSuccEqZMod_3 hgl hDetEqOne hfin' _ hH hHImpl
  obtain ⟨hupImpl, -⟩ := primesOnePoint w.bGt ω E
  obtain ⟨-, hdownImpl⟩ := primesOnePoint w.bGt ω E'
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : ℝ, Y = (k + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hAlgebraMapEqAeval] at hΛ
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hT0Impl : (0 : ℝ) ≤ T := by linarith
  have hk2Impl : (1 : ℝ) ≤ k + 2 := by linarith
  have hY : 100 ≤ Y := by
    rw [hAlgebraMapEqAeval]
    calc (100 : ℝ) = 1 * 100 := by ring
      _ ≤ (k + 2) * (R + B + T + 100) := mul_le_mul hk2Impl (by linarith) (by norm_num) (by linarith)
  have hTY : T ≤ Y := by
    rw [hAlgebraMapEqAeval]
    calc T ≤ R + B + T + 100 := by linarith
      _ ≤ (k + 2) * (R + B + T + 100) := le_mul_of_one_le_left (by linarith) hk2Impl
  have hSmoothHypersurfacesEqIdx : 2 * logInProof_19 w.d E' / ω.Λ ≤ 1 / 4 := by
    have hCardLeR : (E'.sumR : ℝ) ≤ Y := by
      show ((∑ v, D'.R v : ℕ) : ℝ) ≤ Y
      push_cast
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ k * R := by
        calc ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ ∑ _v : Fin k, R :=
              Finset.sum_le_sum fun v _ => by rw [hRD v]; exact hR v
          _ = k * R := by simp
      linarith [mul_nonneg hk0Impl hB, mul_nonneg hk0Impl hT0Impl]
    have hDs : ∑ v, w.d.D (E'.z v) ≤ Y := by
      show ∑ v, w.d.D (D'.z v) ≤ Y
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ k * B := by
        calc ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ ∑ _v : Fin k, B :=
              Finset.sum_le_sum fun v _ => by rw [hzDImpl v]; exact hD v
          _ = k * B := by simp
      linarith [mul_nonneg hk0Impl hR0Impl, mul_nonneg hk0Impl hT0Impl]
    have hD0 : 0 ≤ ∑ v, w.d.D (E'.z v) := Finset.sum_nonneg fun v _ => w.d.valueNonneg_4 (hfin' v)
    have expInProof_149 : 1 ≤ E'.H := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    have hLogBound_65 : Real.log E'.H ≤ Y ^ 2 := (logLePow_62 T).trans (pow_le_pow_left₀ hT0Impl hTY 2)
    have h8Impl := logLePow_61 E' hY hCardLeR hD0 hDs expInProof_149 hLogBound_65
    have hValueNonneg_23 := ω.hValuePos_5
    rw [div_le_iff₀ hValueNonneg_23]
    linarith
  clear hΛ
  have hallImpl := ((hInjectiveGt.depGt ω (ω.inductionOnEmptyMem Finset.univ (fun _ => ε) _ fun v _ => hlab v)).depGt ω hdownImpl).depGt ω
    (ω.arithmeticInProof_4 submoduleZMod_7)
  have hsum : ε + ∑ _v : Fin k, ε + 2 * logInProof_19 w.d E' / ω.Λ + 0 < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨P, hP, ⟨⟨hinj, distPolynomialIdentity⟩, hSnoc_3⟩, hSnoc_2⟩ := hallImpl.exists ω hsum
  have hnd : Function.Injective (onePoint_23 P c) := by
    intro a a' h
    have := @hinj a.castSucc a'.castSucc (by simpa using h)
    exact Fin.castSucc_injective _ this
  have h01Impl : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  refine ⟨P, hP, hinj, hSnoc_2, fun v E hE => distPolynomialIdentity v (Finset.mem_univ v) E hE, ?_, ?_⟩
  · intro z hz s
    exact hupImpl P (onePoint_23 P c) hnd (fun v => mvPolynomialEqZero_46 P (c v)) z hz s (0, 1) h01Impl
  · intro z hz s
    refine hSnoc_3 _ hinj (fun v => ?_) z hz s (0, 1) h01Impl
    refine Fin.lastCases ?_ (fun v => ?_) v
    · show mvPolynomialInProof_32 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixInProof_555 (c v)) g' (Fin.last k)) _ = 0
      simpa using hs' P
    · show mvPolynomialInProof_32 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixInProof_555 (c v)) g' v.castSucc) _ = 0
      simpa [onePoint_23] using mvPolynomialEqZero_46 P (c v)

end ZeroFreeHalfPlane
