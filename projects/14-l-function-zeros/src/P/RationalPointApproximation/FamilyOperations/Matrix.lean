module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.RationalPointApproximation.FamilyOperations.OneLeLog
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

def matrixInProof_354 (x : OnePoint ℤ) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![0, 1; -1, 0] zMod_9

private def cardEqAlgebraMap (s : ℤ) (x : OnePoint ℤ) : ℤ := x.elim 1 (fun c => c - s)

private def nodeInProof_8 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) : ℤ := ∏ v, cardEqAlgebraMap s (node v)

private def existsMatrixFull {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) : ℤ :=
  (node v).elim 0 (fun c => nodeInProof_8 node s / (c - s))

private def gam (s M : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![(s : ℚ), (M : ℚ); 1, 0]

private lemma matrixEqElim_6 (x : OnePoint ℤ) (s : ℤ) :
    (intMatrixCast ℚ (matrixInProof_354 x)) 0 0 * (s : ℚ) + (intMatrixCast ℚ (matrixInProof_354 x)) 0 1 * 1 = x.elim 1 (fun c => ((s - c : ℤ) : ℚ)) := by
  induction x using OnePoint.rec with
  | infty => simp [matrixInProof_354, intMatrixCast]
  | coe c => simp [matrixInProof_354, intMatrixCast, zMod_9]; ring

private lemma nodeNeZero_2 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : ArithmeticGaussianGeometry} (E : SupportMonomialDataMatrixDegData A k)
    (hgzImpl : ∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (node v)) (hoff : E.subalgebraMvPolynomial ((s : ℚ), 1)) (v : Fin k) : cardEqAlgebraMap s (node v) ≠ 0 := by
  have h := hoff.2 v
  rw [BinaryForms.Data.natDegreeNeEval, E.cast v, hgzImpl v] at h
  simp only at h
  rw [matrixEqElim_6] at h
  induction hx : node v using OnePoint.rec with
  | infty => simp [cardEqAlgebraMap]
  | coe c =>
    rw [hx] at h
    simp only [cardEqAlgebraMap, OnePoint.elim_some] at h ⊢
    intro h0
    apply h
    have : s - c = 0 := by omega
    simp [this]

private lemma nodeNeZero_5 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : ArithmeticGaussianGeometry} (E : SupportMonomialDataMatrixDegData A k)
    (hgzImpl : ∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (node v)) (hoff : E.subalgebraMvPolynomial ((s : ℚ), 1)) : nodeInProof_8 node s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => nodeNeZero_2 node s E hgzImpl hoff v

private lemma subDvdNode {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) (c : ℤ) (hc : node v = c) :
    c - s ∣ nodeInProof_8 node s := by
  have : cardEqAlgebraMap s (node v) = c - s := by rw [hc]; rfl
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)


private lemma injectiveNode_2 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : nodeInProof_8 node s ≠ 0)
    (hinj : Function.Injective node) : Function.Injective (existsMatrixFull node s) := by
  intro v w h
  apply hinj
  unfold existsMatrixFull at h
  induction hvImpl : node v using OnePoint.rec with
  | infty =>
    induction hw : node w using OnePoint.rec with
    | infty => rfl
    | coe c =>
      rw [hvImpl, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := subDvdNode node s w c hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [← h, mul_zero] at hq; exact absurd hq hM
  | coe c =>
    induction hw : node w using OnePoint.rec with
    | infty =>
      rw [hvImpl, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := subDvdNode node s v c hvImpl
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [h, mul_zero] at hq; exact absurd hq hM
    | coe c' =>
      rw [hvImpl, hw] at h
      simp only [OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := subDvdNode node s v c hvImpl
      obtain ⟨q', hq'⟩ := subDvdNode node s w c' hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hc' : c' - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq'; exact hM hq'
      have e1 : nodeInProof_8 node s / (c - s) = q := by rw [hq, Int.mul_ediv_cancel_left _ hc]
      have e2 : nodeInProof_8 node s / (c' - s) = q' := by rw [hq', Int.mul_ediv_cancel_left _ hc']
      rw [e1, e2] at h
      subst h
      have hq0Impl : q ≠ 0 := by rintro h0; rw [h0, mul_zero] at hq; exact hM hq
      have : (c - s) * q = (c' - s) * q := by rw [← hq, ← hq']
      have := mul_right_cancel₀ hq0Impl this
      have : c = c' := by omega
      rw [this]

private lemma nodeNatAbs {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : nodeInProof_8 node s ≠ 0) (v : Fin k) :
    |existsMatrixFull node s v| ≤ ((nodeInProof_8 node s).natAbs : ℤ) := by
  unfold existsMatrixFull
  induction hvImpl : node v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some]
    obtain ⟨q, hq⟩ := subDvdNode node s v c hvImpl
    have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
    rw [hq, Int.mul_ediv_cancel_left _ hc, Int.natCast_natAbs, abs_mul]
    have : 1 ≤ |c - s| := Int.one_le_abs hc
    nlinarith [abs_nonneg q]

private lemma nodeLePow_2 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) : (((nodeInProof_8 node s).natAbs : ℤ) : ℝ) ≤ ((H : ℝ) + |(s : ℝ)|) ^ k := by
  have hz : ((nodeInProof_8 node s).natAbs : ℤ) ≤ ((H : ℤ) + |s|) ^ k := by
    rw [Int.natCast_natAbs, nodeInProof_8, Finset.abs_prod]
    calc ∏ v, |cardEqAlgebraMap s (node v)| ≤ ∏ _v : Fin k, ((H : ℤ) + |s|) := by
          gcongr with v _
          induction hvImpl : node v using OnePoint.rec with
          | infty => simp [cardEqAlgebraMap]; have : (1 : ℤ) ≤ H := by exact_mod_cast hH
                     linarith [abs_nonneg s]
          | coe c =>
            simp only [cardEqAlgebraMap, OnePoint.elim_some]
            have := hn v c hvImpl
            calc |c - s| ≤ |c| + |s| := abs_sub _ _
              _ ≤ _ := by linarith
      _ = _ := by simp
  have := (Int.cast_le (R := ℝ)).mpr hz
  simpa using this

private def supportMonomialData_10 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (s M : ℤ) (hM : M ≠ 0) : BinaryForms.Data A.M k where
  g v := E.g v * gam s M
  det v := by
    rw [Matrix.det_mul]
    refine mul_ne_zero (E.det v) ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [gam, Matrix.det_fin_two_of] using hM'
  pairwise_point_ne := by
    intro v w hvw h
    apply E.pairwise_point_ne hvw
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, gam, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    apply mul_left_cancel₀ hM'
    linear_combination -h
  z := E.z
  R := E.R
  int := E.int

private def matrixZMod_38 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (n : Fin k → ℤ) (hn : Function.Injective n) :
    SupportMonomialDataMatrixDegData A k where
  g v := intMatrixCast ℚ (zMod_9 (n v))
  det v := by simp [intMatrixCast, zMod_9, Matrix.det_fin_two]
  pairwise_point_ne := by
    intro v w hvw h
    apply hn.ne hvw
    simp [intMatrixCast, zMod_9] at h
    exact_mod_cast h.symm
  z := E.z
  R := E.R
  int := E.int
  existsIsUnitFactorial v := zMod_9 (n v)
  cast _ := rfl
  one v := by simp [zMod_9, Matrix.det_fin_two]
  fin := E.fin
  H := ∑ v, maxEntryNatAbs (zMod_9 (n v))
  bound v := Finset.single_le_sum (f := fun v => maxEntryNatAbs (zMod_9 (n v))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

private lemma matrixZModIdentity_54 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → OnePoint ℤ) (s : ℤ)
    (hinj : Function.Injective node) (hgzImpl : ∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (node v)) (hoff : E.subalgebraMvPolynomial ((s : ℚ), 1)) :
    E.ringHomBound ((s : ℚ), 1) = (matrixZMod_38 E (existsMatrixFull node s)
      (injectiveNode_2 node s (nodeNeZero_5 node s E hgzImpl hoff) hinj)).ringHomBound (1, 0) := by
  have hM := nodeNeZero_5 node s E hgzImpl hoff
  set E2 := matrixZMod_38 E (existsMatrixFull node s) (injectiveNode_2 node s hM hinj) with hE2Impl
  have hSetoidEqBy : E2.subalgebraMvPolynomial ((1 : ℚ), 0) := ⟨by simp, fun v => by simp [BinaryForms.Data.natDegreeNeEval, E2, matrixZMod_38, intMatrixCast, zMod_9]⟩
  rw [← E.toData.stepIdentityUnusedVariablesEq hoff, ← E2.toData.stepIdentityUnusedVariablesEq hSetoidEqBy]
  have hdetImpl : (gam s (nodeInProof_8 node s)).det ≠ 0 := by
    have hM' : (nodeInProof_8 node s : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [gam, Matrix.det_fin_two_of] using hM'
  have h2 := BinaryForms.addIdentity_63 E.toData (supportMonomialData_10 E s (nodeInProof_8 node s) hM) (gam s (nodeInProof_8 node s)) hdetImpl
    (fun v => rfl) rfl ((1 : ℚ), 0)
  have hg : ∀ v, ∃ c : ℚ, E2.g ((Function.Embedding.refl (Fin k)) v) 0 =
      c • (supportMonomialData_10 E s (nodeInProof_8 node s) hM).g v 0 := by
    intro v
    simp only [Function.Embedding.refl_apply]
    induction hvImpl : node v using OnePoint.rec with
    | infty =>
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [E2, matrixZMod_38, supportMonomialData_10, E.cast v, hgzImpl v, hvImpl, matrixInProof_354, existsMatrixFull, gam, intMatrixCast, zMod_9,
        Matrix.mul_apply, Fin.sum_univ_two]
    | coe c =>
      obtain ⟨q, hq⟩ := subDvdNode node s v c hvImpl
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have algebraMapInProof_147 : existsMatrixFull node s v = q := by simp [existsMatrixFull, hvImpl, hq, Int.mul_ediv_cancel_left _ hc]
      have hscImpl : ((s : ℚ) - c) ≠ 0 := by
        intro h0; apply hc; have : (c : ℚ) - s = 0 := by linarith
        exact_mod_cast this
      refine ⟨1 / ((s : ℚ) - c), ?_⟩
      ext j
      fin_cases j
      · simp [E2, matrixZMod_38, supportMonomialData_10, E.cast v, hgzImpl v, hvImpl, matrixInProof_354, gam, intMatrixCast, zMod_9,
          Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        ring
      · simp [E2, matrixZMod_38, supportMonomialData_10, E.cast v, hgzImpl v, hvImpl, matrixInProof_354, gam, intMatrixCast, zMod_9,
          Matrix.mul_apply, Fin.sum_univ_two, algebraMapInProof_147, hq]
        field_simp
        ring
  have h3 := BinaryForms.natAbsIdentity_4 (supportMonomialData_10 E s (nodeInProof_8 node s) hM) E2.toData (Function.Embedding.refl _)
    (fun _ => 0) hg (fun v => by simp [E2, matrixZMod_38, supportMonomialData_10]) (fun w hw => absurd ⟨w, rfl⟩ hw)
    ((1 : ℚ), 0) 1 one_ne_zero
  simp only [one_smul, Finset.sum_const_zero, Int.cast_zero, L2Filtration.natAbsEqX] at h3
  rw [h3, h2]
  simp [gam]

private lemma logBound_520 {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) (hM : nodeInProof_8 node s ≠ 0) :
    Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) ≤ 2 * k * Real.log (2 * H + |(s : ℝ)|) := by
  have hb := nodeLePow_2 node s H hH hn
  push_cast at hb
  have hHImpl : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set X : ℝ := 2 * H + |(s : ℝ)| with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg (s : ℝ); linarith
  have hpos : (0 : ℝ) < 2 * ((nodeInProof_8 node s).natAbs : ℝ) := by
    have : (0 : ℝ) < ((nodeInProof_8 node s).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hM
    linarith
  have h1 : ((nodeInProof_8 node s).natAbs : ℝ) ≤ X ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show (H : ℝ) + |(s : ℝ)| ≤ X by linarith) k)
    simpa using hb
  have h2 : 2 * ((nodeInProof_8 node s).natAbs : ℝ) ≤ X ^ (2 * k) := by
    calc 2 * ((nodeInProof_8 node s).natAbs : ℝ) ≤ X * X ^ k := by nlinarith [pow_pos (by linarith : (0 : ℝ) < X) k]
      _ = X ^ (k + 1) := by ring
      _ ≤ X ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by  omega)
  calc Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) ≤ Real.log (X ^ (2 * k)) := Real.log_le_log hpos h2
    _ = 2 * k * Real.log X := by rw [Real.log_pow]; push_cast; ring

theorem logBound_301 : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → OnePoint ℤ)
    (H R : ℕ) (s : ℤ), 1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v (c : ℤ), node v = c → |c| ≤ H) →
    (∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (node v)) → (∀ v, E.R v = R) → 1 ≤ R → E.subalgebraMvPolynomial ((s : ℚ), 1) →
      d.D (E.ringHomBound ((s : ℚ), 1)) ≤ ∑ v, d.D (E.z v) +
        C * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, radius (E.z v) ^ 2 + C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C0, hC0Impl⟩ := oneLeLog_18
  refine ⟨2 * |C0|, ?_⟩
  intro A d k E node H R s hk hinj hH hn hgzImpl hR hR1 hoff
  have hM := nodeNeZero_5 node s E hgzImpl hoff
  have hinjImpl := injectiveNode_2 node s hM hinj
  have hM1 : 1 ≤ (nodeInProof_8 node s).natAbs := Int.natAbs_pos.mpr hM
  have hb := hC0Impl A d k (matrixZMod_38 E (existsMatrixFull node s) hinjImpl) (existsMatrixFull node s) (nodeInProof_8 node s).natAbs R hk hinjImpl hM1
    (fun v => nodeNatAbs node s hM v) (fun _ => rfl) hR hR1
  rw [matrixZModIdentity_54 E node s hinj hgzImpl hoff]
  have hL := logBound_520 node s H hk hH hn hM
  have hN : 0 ≤ ∑ v, radius (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hL0Impl : 0 ≤ Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((nodeInProof_8 node s).natAbs : ℝ) := by exact_mod_cast hM1
    linarith
  have hk0Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR0Impl : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hLr : 0 ≤ Real.log (2 * k * R) := by
    apply Real.log_nonneg
    nlinarith
  have t1 : C0 * k * Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) * ∑ v, radius (E.z v) ^ 2 ≤
      2 * |C0| * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, radius (E.z v) ^ 2 := by
    have a1 : C0 * k * Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) * ∑ v, radius (E.z v) ^ 2 ≤
        |C0| * (k * Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) * ∑ v, radius (E.z v) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) * ∑ v, radius (E.z v) ^ 2 := by
        positivity
      calc _ = C0 * ((k : ℝ) * Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) * ∑ v, radius (E.z v) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C0) hp
    have a2 : (k : ℝ) * Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) * ∑ v, radius (E.z v) ^ 2 ≤
        k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, radius (E.z v) ^ 2 := by gcongr
    calc _ ≤ |C0| * (k * Real.log (2 * ((nodeInProof_8 node s).natAbs : ℝ)) * ∑ v, radius (E.z v) ^ 2) := a1
      _ ≤ |C0| * (k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, radius (E.z v) ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : C0 * k * R * Real.log (2 * k * R) ≤ 2 * |C0| * k * R * Real.log (2 * k * R) := by
    have : C0 ≤ 2 * |C0| := by linarith [le_abs_self C0, abs_nonneg C0]
    have hp : 0 ≤ (k : ℝ) * R * Real.log (2 * k * R) := by positivity
    nlinarith
  have e1 : ∑ v, d.D ((matrixZMod_38 E (existsMatrixFull node s) hinjImpl).z v) = ∑ v, d.D (E.z v) := rfl
  have e2 : ∑ v, radius ((matrixZMod_38 E (existsMatrixFull node s) hinjImpl).z v) ^ 2 = ∑ v, radius (E.z v) ^ 2 := rfl
  rw [e1, e2] at hb
  linarith

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
