module
public import P.EllipticGaloisImages.WeilRepresentationForms.ModularGroupEqZMod2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma detIdentity_5 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2] at h
  simpa [RingHom.mapMatrix_apply] using h.symm

private lemma zModEqOne_28 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate = 1 := by
  rw [mul_adjugate, detIdentity_5, one_smul]

private lemma zModEqOne_29 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [adjugate_mul, detIdentity_5, one_smul]

private def zMod_246 (g : SL(2, ℤ)) : GL (Fin 2) (ZMod p) :=
  ⟨g.1.map ((↑) : ℤ → ZMod p), (g.1.map ((↑) : ℤ → ZMod p)).adjugate,
    zModEqOne_28 g, zModEqOne_29 g⟩

private lemma zModAdjugate_2 (hW : PrimeZModCondition_2) (i : Fin 3) (g : SL(2, ℤ)) (u : Fin 2 → ZMod p)
    (τ : ℍ) :
    periodPair_2 i p u (g • τ) =
      periodPair_2 i p ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ := by
  have h := hW i p g ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ
  rwa [mulVec_mulVec, zModEqOne_28, one_mulVec] at h

private lemma zMod_200 (hW : PrimeZModCondition_2)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (g : SL(2, ℤ)) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    zModMatrix_2 f Y₀ k Y (g • τ) = zModMatrix_2 f Y₀ k (Y * g.1.map ((↑) : ℤ → ZMod p)) τ := by
  unfold zModMatrix_2
  refine Fintype.sum_equiv (Equiv.mulRight (zMod_246 g)) _ _ fun h => ?_
  have hvalImpl : ((Equiv.mulRight (zMod_246 g) h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p) := rfl
  rw [hvalImpl]
  have hiff : Y * g.1.map ((↑) : ℤ → ZMod p) = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p)) ↔ Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mul_assoc]⟩
    calc Y = Y * g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate := by
          rw [Matrix.mul_assoc, zModEqOne_28, Matrix.mul_one]
      _ = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, zModEqOne_28, Matrix.mul_one]
  simp only [hiff, det_mul, detIdentity_5, mul_one]
  split_ifs
  · congr 1
    refine congrArg (fun φ => MvPolynomial.aeval φ f) (funext fun lieLeNorm => ?_)
    rw [zModAdjugate_2 hW, adjugate_mul_distrib, mulVec_mulVec]
  · rfl

theorem modularGroupIdentity_7 (hW : PrimeZModCondition_2)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    corollariesInProof_23 f Y₀ k X (ModularGroup.S • τ) =
      zModStdAddChar_3 (fun Y => corollariesInProof_23 f Y₀ k Y τ) X :=
  modularGroupIdentity_3 (fun Y τ => zModMatrix_2 f Y₀ k Y τ)
    (fun Y τ => zMod_200 hW f Y₀ k ModularGroup.S Y τ) X τ

theorem modularGroupEqZMod (hW : PrimeZModCondition_2)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    corollariesInProof_23 f Y₀ k X (ModularGroup.T • τ) =
      ZMod.stdAddChar (-X.det) * corollariesInProof_23 f Y₀ k X τ :=
  modularGroupEqZMod_2 (fun Y τ => zModMatrix_2 f Y₀ k Y τ)
    (fun Y τ => zMod_200 hW f Y₀ k ModularGroup.T Y τ) X τ

end Corollaries
