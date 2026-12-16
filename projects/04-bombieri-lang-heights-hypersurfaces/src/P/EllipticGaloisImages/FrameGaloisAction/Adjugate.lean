module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

private def ofFnProd_2 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : M :=
  (List.ofFn fun i : Fin n => f (n - 1 - i)).prod

private lemma oneIdentity_455 {M : Type*} [Monoid M] (f : ℕ → M) : ofFnProd_2 f 0 = 1 := by
  simp [ofFnProd_2]

private lemma addEqMul_55 {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    ofFnProd_2 f (n + 1) = f n * ofFnProd_2 f n := by
  unfold ofFnProd_2
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg _ (funext fun i => congrArg f ?_)))
  simp only [Fin.val_succ]
  omega

private lemma addIdentity_792 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) :
    ofFnProd_2 T (i + 1) = ofFnProd_2 (fun j => T (j + 1)) i * T 0 := by
  induction i with
  | zero => simp [addEqMul_55, oneIdentity_455]
  | succ i ih => rw [addEqMul_55, ih, addEqMul_55, Matrix.mul_assoc]

private lemma mulEqAdd_121 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i < m → ∃ K : ZMod p, K • (Y i * ofFnProd_2 T i) = ofFnProd_2 (fun j => T (j + 1)) i * Y 0 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [oneIdentity_455]⟩
  | succ i ih =>
    intro hi
    obtain ⟨K, hK⟩ := ih (by omega)
    refine ⟨K * k i, ?_⟩
    rw [addEqMul_55 (fun j => T (j + 1)), Matrix.mul_assoc, ← hK, Matrix.mul_smul,
      ← Matrix.mul_assoc, hrel i hi, addEqMul_55, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma adjugateIdentity_15 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i ≤ m → ∃ c : ZMod p, c • ofFnProd_2 Y i = ofFnProd_2 T i * ((T 0).adjugate * Y 0) ^ i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [oneIdentity_455]⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨K, hK⟩ := mulEqAdd_121 m T Y k hrel i (by omega)
    refine ⟨(T 0).det * K * c, ?_⟩
    have hT0Impl : T 0 * ((T 0).adjugate * Y 0) = (T 0).det • Y 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    calc ((T 0).det * K * c) • ofFnProd_2 Y (i + 1)
        = (T 0).det • (K • (Y i * ofFnProd_2 T i)) * ((T 0).adjugate * Y 0) ^ i := by
          rw [addEqMul_55, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc, Matrix.mul_smul,
            smul_smul, smul_smul]
      _ = ofFnProd_2 T (i + 1) * ((T 0).adjugate * Y 0) ^ (i + 1) := by
          rw [hK, addIdentity_792, pow_succ', Matrix.mul_assoc (ofFnProd_2 _ i) (T 0),
            ← Matrix.mul_assoc (T 0), hT0Impl]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma mulIdentity_1054 {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X * Z = s • 1) : Z * X = s • 1 := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hZImpl : Z = X⁻¹ * (s • 1) := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [hZImpl, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]

private lemma sNeZero_3 {X : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X = s • 1) : s ≠ 0 := by
  rintro rfl
  simp [h] at hX

private lemma matrixDetPow {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (N : ℕ)
    (hDerivativeIdentity_3 : X.det ≠ 0) (hXZ : X * Z = s • 1) (hc : Commute X Z) (hX : ZModCondition_3 (X ^ N)) :
    ZModCondition_3 (Z ^ N) := by
  obtain ⟨b, hb⟩ := hX
  have hb0Impl : b ≠ 0 := sNeZero_3 (by rw [Matrix.det_pow]; exact pow_ne_zero _ hDerivativeIdentity_3) hb
  have hprodImpl : b • Z ^ N = s ^ N • 1 :=
    calc b • Z ^ N = X ^ N * Z ^ N := by rw [hb, Matrix.smul_mul, Matrix.one_mul]
      _ = (X * Z) ^ N := (hc.mul_pow N).symm
      _ = s ^ N • 1 := by rw [hXZ, smul_pow, one_pow]
  exact ⟨b⁻¹ * s ^ N, by rw [← smul_smul, ← hprodImpl, smul_smul, inv_mul_cancel₀ hb0Impl, one_smul]⟩

private lemma detNeZero_53 (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (hT : ∀ i, (T i).det ≠ 0)
    (n : ℕ) : (ofFnProd_2 T n).det ≠ 0 := by
  induction n with
  | zero => simp [oneIdentity_455]
  | succ n ih => rw [addEqMul_55, Matrix.det_mul]; exact mul_ne_zero (hT n) ih

theorem adjugateInProof_3 (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hT : ∀ i, (T i).det ≠ 0) (hY : ∀ i, (Y i).det ≠ 0)
    (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i))
    (hprodImpl : ZModCondition_3 (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod)
    (hP : ZModCondition_3 ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6)) :
    ZModCondition_3 (((Y 0).adjugate * T 0) ^ (6 * m)) := by
  change ZModCondition_3 (ofFnProd_2 Y m) at hprodImpl
  change ZModCondition_3 (ofFnProd_2 T m ^ 6) at hP
  set B := (T 0).adjugate * Y 0 with hBdefImpl
  obtain ⟨a, ha⟩ := hprodImpl
  obtain ⟨c, hc⟩ := adjugateIdentity_15 m T Y k hrel m le_rfl
  have logHeightInProof_8 : ofFnProd_2 T m * B ^ m = (c * a) • 1 := by rw [← hc, ha, smul_smul]
  have hNatDegreeLeN := detNeZero_53 T hT m
  have hMatrixBound_2 : ZModCondition_3 ((B ^ m) ^ 6) :=
    matrixDetPow 6 hNatDegreeLeN logHeightInProof_8
      (logHeightInProof_8.trans (mulIdentity_1054 hNatDegreeLeN logHeightInProof_8).symm) hP
  have hBd : B.det ≠ 0 := by
    rw [hBdefImpl, Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ (hT 0)) (hY 0)
  have hBC : B * ((Y 0).adjugate * T 0) = ((Y 0).det * (T 0).det) • 1 := by
    rw [hBdefImpl, Matrix.mul_assoc, ← Matrix.mul_assoc (Y 0), Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
  exact matrixDetPow (6 * m) hBd hBC
    (hBC.trans (mulIdentity_1054 hBd hBC).symm) (by rw [pow_mul']; exact hMatrixBound_2)

end Corollaries.LargeModPImage
