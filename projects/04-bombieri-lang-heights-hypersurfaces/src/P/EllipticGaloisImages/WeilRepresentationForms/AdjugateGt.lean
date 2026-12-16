module
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma mulEqDet_12 (a b X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 (a * X * b) (a * Y * b) = a.det * b.det * zMod_12 X Y := by
  simp only [zMod_12, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma detIdentity_74 (a b X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (a * X * b).det = a.det * b.det * X.det := by
  rw [det_mul, det_mul]; ring

private lemma adjugateIdentity_25 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : zMod_12 X.adjugate Y.adjugate = zMod_12 X Y := by
  simp only [zMod_12, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma adjugateEqDet_5 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : X.adjugate.det = X.det := by
  rw [det_adjugate]; simp

omit [Fact p.Prime] in
private lemma involutiveGtAdjugate : Function.Involutive (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate) := by
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

private lemma bijectiveGtMatrix (a b : GL (Fin 2) (ZMod p)) :
    Function.Bijective (fun Y : Matrix (Fin 2) (Fin 2) (ZMod p) => (a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  refine ⟨fun Y Z h => ?_, fun Y => ⟨((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)), ?_⟩⟩
  · have := congrArg (fun W => ((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * W * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simpa [mul_assoc] using this
  · simp [mul_assoc]

theorem ZModDetCondition_2.matrixGt_30 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : ZModDetCondition_2 F A c) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    ZModDetCondition_2 (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) A (fun m X => c m ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [detIdentity_74, hab, one_mul]

private lemma matrixIdentity_1005 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zModStdAddChar_3 f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) = zModStdAddChar_3 (fun Y => f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) X := by
  unfold zModStdAddChar_3
  congr 1
  refine (Fintype.sum_bijective _ (bijectiveGtMatrix a b) _ _ fun Y => ?_).symm
  rw [mulEqDet_12, hab, one_mul]

private lemma adjugateIdentity_24 (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zModStdAddChar_3 f X.adjugate = zModStdAddChar_3 (fun Y => f Y.adjugate) X := by
  unfold zModStdAddChar_3
  congr 1
  refine (Fintype.sum_bijective _ involutiveGtAdjugate.bijective _ _ fun Y => ?_).symm
  rw [adjugateIdentity_25]

theorem MatrixZModCondition_2.matrixGt_30 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : MatrixZModCondition_2 F)
    (a b : GL (Fin 2) (ZMod p)) (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    MatrixZModCondition_2 (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.matrixGt_30 a b hab⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.matrixGt_30 a b hab,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrixIdentity_1005 (fun Y => F Y τ) a b hab X)

theorem ZModDetCondition_2.adjugateGt {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : ZModDetCondition_2 F A c) :
    ZModDetCondition_2 (fun X => F X.adjugate) A (fun m X => c m X.adjugate) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF X.adjugate
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [adjugateEqDet_5]

theorem MatrixZModCondition_2.adjugateGt {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : MatrixZModCondition_2 F) :
    MatrixZModCondition_2 (fun X => F X.adjugate) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.adjugateGt⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.adjugateGt,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (adjugateIdentity_24 (fun Y => F Y τ) X)

end Corollaries
