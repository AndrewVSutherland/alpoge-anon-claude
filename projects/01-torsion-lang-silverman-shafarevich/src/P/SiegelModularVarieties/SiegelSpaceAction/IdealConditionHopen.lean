import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

variable {g : ℕ}

private lemma submoduleIdentity_217 (i j : Fin g) : ∃ p : matrixInProof_34 g, ∀ y : submoduleInProof_9 g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def matrixInProof_867 (y : submoduleInProof_9 g) : Matrix (nonUnitalSubalgebra g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def matrixInProof_780 (y : submoduleInProof_9 g) : Matrix (nonUnitalSubalgebra g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma fderivIdentity_94 (p : matrixInProof_34 g) (v u : submoduleInProof_9 g) :
    fderiv ℝ (fun y : submoduleInProof_9 g => (y p).re) v u = (u p).re := by
  have h : (fun y : submoduleInProof_9 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma fderivIdentity_123 (p : matrixInProof_34 g) (v u : submoduleInProof_9 g) :
    fderiv ℝ (fun y : submoduleInProof_9 g => (y p).im) v u = (u p).im := by
  have h : (fun y : submoduleInProof_9 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma analyticOnNhdGt_11 (p : matrixInProof_34 g) (s : Set (submoduleInProof_9 g)) :
    AnalyticOnNhd ℝ (fun y : submoduleInProof_9 g => (y p).re) s := by
  have h : (fun y : submoduleInProof_9 g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analyticOnNhdGt_12 (p : matrixInProof_34 g) (s : Set (submoduleInProof_9 g)) :
    AnalyticOnNhd ℝ (fun y : submoduleInProof_9 g => (y p).im) s := by
  have h : (fun y : submoduleInProof_9 g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma matrixInProof_873 (s : Set (submoduleInProof_9 g)) : AnalyticOnNhdMatrixCondition ℝ (matrixInProof_867 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := submoduleIdentity_217 i j
    simpa [matrixInProof_867, hp] using analyticOnNhdGt_11 p s
  · simpa [matrixInProof_867] using analyticOnNhd_const

private lemma matrixInProof_877 (s : Set (submoduleInProof_9 g)) : AnalyticOnNhdMatrixCondition ℝ (matrixInProof_780 (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := submoduleIdentity_217 i j
    simpa [matrixInProof_780, hp] using analyticOnNhdGt_12 p s
  · simpa [matrixInProof_780] using analyticOnNhd_const

private lemma matrixEqFromRows_6 (v u : submoduleInProof_9 g) :
    matrixInProof_35 ℝ matrixInProof_867 v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := submoduleIdentity_217 i j
    simp [matrixInProof_35, matrixInProof_867, hp, fderivIdentity_94]
  · simp [matrixInProof_35, matrixInProof_867]

private lemma matrixEqFromRows_4 (v u : submoduleInProof_9 g) :
    matrixInProof_35 ℝ matrixInProof_780 v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := submoduleIdentity_217 i j
    simp [matrixInProof_35, matrixInProof_780, hp, fderivIdentity_123]
  · simp [matrixInProof_35, matrixInProof_780]

private lemma matrixIdentity_84 {m n : Type} {F G : submoduleInProof_9 g → Matrix m n ℝ} {v : submoduleInProof_9 g} (h : F =ᶠ[𝓝 v] G)
    (u : submoduleInProof_9 g) : matrixInProof_35 ℝ F v u = matrixInProof_35 ℝ G v u := by
  ext i j
  simp only [matrixInProof_35, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma matrixIdentity_895 {m n : Type} (F : submoduleInProof_9 g → Matrix m n ℝ) (v u : submoduleInProof_9 g) :
    matrixInProof_35 ℝ (fun y => -F y) v u = -matrixInProof_35 ℝ F v u := by
  ext i j
  simp only [matrixInProof_35, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma matrixEqZero_21 {m n : Type} (c : Matrix m n ℝ) (v u : submoduleInProof_9 g) :
    matrixInProof_35 ℝ (fun _ : submoduleInProof_9 g => c) v u = 0 := by
  ext i j
  simp [matrixInProof_35]

private lemma fromRowsEqMatrix (y : submoduleInProof_9 g) : (fromRows (sym y) (1 : Pt g)).map re = matrixInProof_867 y := by
  ext i j
  rcases i with i | i <;> simp [matrixInProof_867, one_apply, apply_ite]

private lemma fromRowsEqMatrix_2 (y : submoduleInProof_9 g) : (fromRows (sym y) (1 : Pt g)).map im = matrixInProof_780 y := by
  ext i j
  rcases i with i | i <;> simp [matrixInProof_780, one_apply, apply_ite]

private lemma ofRealEqMul_4 {m n : Type} [Fintype m] (J : Matrix (nonUnitalSubalgebra g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma ofRealEqMul {m n : Type} [Fintype m] (J : Matrix (nonUnitalSubalgebra g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma matrixIdentity_942 (y : submoduleInProof_9 g) (J : matrixSymplecticGroup g ℝ) (h : OfRealFromRowsCondition (sym y) J) :
    J * matrixInProof_867 y = -matrixInProof_780 y ∧ J * matrixInProof_780 y = matrixInProof_867 y := by
  have hreImpl := congrArg (fun M => M.map re) h
  have himImpl := congrArg (fun M => M.map im) h
  simp only [ofRealEqMul_4, ofRealEqMul, fromRowsEqMatrix, fromRowsEqMatrix_2] at hreImpl himImpl
  constructor
  · rw [hreImpl]; ext i j; simp [← fromRowsEqMatrix_2]
  · rw [himImpl]; ext i j; simp [← fromRowsEqMatrix]

private lemma fromRowsIdentity_10 (w : submoduleInProof_9 g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := submoduleIdentity_217 i j
    simp [hp]
  · simp

private lemma fromRowsIdentity_13 (w : submoduleInProof_9 g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := submoduleIdentity_217 i j
    simp [hp]
  · simp

theorem idealConditionHopen : IdealConditionMatrixCondition := by
  intro extInProof hJ1 idealCondition g v hvImpl w
  obtain ⟨hopen, hHopenIdealCondition, -⟩ := idealCondition g
  have hnhds : submoduleInProof_11 g ∈ 𝓝 v := hopen.mem_nhds hvImpl
  have hprodImpl := (extInProof ℝ (submoduleInProof_9 g) (submoduleInProof_11 g)).1
  have hMatrixIdentity_186 : ∀ u, matrixInProof_35 ℝ (fun y => castAddNatAdd y * matrixInProof_867 y) v u =
      matrixInProof_35 ℝ castAddNatAdd v u * matrixInProof_867 v + castAddNatAdd v * matrixInProof_35 ℝ matrixInProof_867 v u := fun u =>
    (hprodImpl (nonUnitalSubalgebra g) (nonUnitalSubalgebra g) (Fin g) castAddNatAdd matrixInProof_867 hHopenIdealCondition (matrixInProof_873 _)).2 v hvImpl u
  have hMatrixIdentity_157 : ∀ u, matrixInProof_35 ℝ (fun y => castAddNatAdd y * matrixInProof_780 y) v u =
      matrixInProof_35 ℝ castAddNatAdd v u * matrixInProof_780 v + castAddNatAdd v * matrixInProof_35 ℝ matrixInProof_780 v u := fun u =>
    (hprodImpl (nonUnitalSubalgebra g) (nonUnitalSubalgebra g) (Fin g) castAddNatAdd matrixInProof_780 hHopenIdealCondition (matrixInProof_877 _)).2 v hvImpl u
  have hprodJ : matrixInProof_35 ℝ (fun y => castAddNatAdd y * castAddNatAdd y) v w = matrixInProof_35 ℝ castAddNatAdd v w * castAddNatAdd v + castAddNatAdd v * matrixInProof_35 ℝ castAddNatAdd v w :=
    (hprodImpl (nonUnitalSubalgebra g) (nonUnitalSubalgebra g) (nonUnitalSubalgebra g) castAddNatAdd castAddNatAdd hHopenIdealCondition hHopenIdealCondition).2 v hvImpl w
  have hPowerSeriesIdentity_6 : (fun y => castAddNatAdd y * matrixInProof_867 y) =ᶠ[𝓝 v] fun y => -matrixInProof_780 y :=
    Filter.mem_of_superset hnhds fun y hy => (matrixIdentity_942 y (castAddNatAdd y) (hJ1 g (sym y) hy).1).1
  have hMatrixIdentity_110 : (fun y => castAddNatAdd y * matrixInProof_780 y) =ᶠ[𝓝 v] matrixInProof_867 :=
    Filter.mem_of_superset hnhds fun y hy => (matrixIdentity_942 y (castAddNatAdd y) (hJ1 g (sym y) hy).1).2
  have hMulIdentity_267 : (fun y => castAddNatAdd y * castAddNatAdd y) =ᶠ[𝓝 v] fun _ => (-1 : matrixSymplecticGroup g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have isPreconnectedConnectedComponentIn : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = matrixInProof_35 ℝ castAddNatAdd v u * matrixInProof_867 v +
      castAddNatAdd v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := hMatrixIdentity_186 u
    rw [matrixIdentity_84 hPowerSeriesIdentity_6, matrixIdentity_895, matrixEqFromRows_4, matrixEqFromRows_6] at h
    exact h
  have hFromRowsEqMatrix : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = matrixInProof_35 ℝ castAddNatAdd v u * matrixInProof_780 v +
      castAddNatAdd v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := hMatrixIdentity_157 u
    rw [matrixIdentity_84 hMatrixIdentity_110, matrixEqFromRows_4, matrixEqFromRows_6] at h
    exact h
  have hJJ : castAddNatAdd v * castAddNatAdd v = -1 := (hJ1 g (sym v) hvImpl).2.1.1
  have h1 := isPreconnectedConnectedComponentIn w
  have h2 := hFromRowsEqMatrix w
  have h3 := isPreconnectedConnectedComponentIn (I • w)
  have h4 := hFromRowsEqMatrix (I • w)
  rw [fromRowsIdentity_10, fromRowsIdentity_13] at h3 h4
  set J := castAddNatAdd v
  set D := matrixInProof_35 ℝ castAddNatAdd v w
  set E := matrixInProof_35 ℝ castAddNatAdd v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * matrixInProof_867 v = 0 := by
    calc (E + J * D) * matrixInProof_867 v = E * matrixInProof_867 v + J * (D * matrixInProof_867 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, hJJ]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * matrixInProof_780 v = 0 := by
    calc (E + J * D) * matrixInProof_780 v = E * matrixInProof_780 v + J * (D * matrixInProof_780 v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, hJJ]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : Pt g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (ofRealEqMul_4 (E + J * D) (fromRows (sym v) (1 : Pt g))) i) j
      rw [fromRowsEqMatrix, kX] at h
      simpa using h
    · have h := congrFun (congrFun (ofRealEqMul (E + J * D) (fromRows (sym v) (1 : Pt g))) i) j
      rw [fromRowsEqMatrix_2, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) hvImpl).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← hprodJ, matrixIdentity_84 hMulIdentity_267, matrixEqZero_21]
  simpa [pp, LinearMap.mem_ker] using hD

end SiegelModularVarieties.SequenceOfBlowupsCondition
