module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem TraceZModCondition.mulEqDet_2 (hJImpl : TraceZModCondition J) : J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hJImpl.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination J 0 0 * ht
  · linear_combination J 0 1 * ht
  · linear_combination J 1 0 * ht
  · linear_combination J 1 1 * ht

theorem TraceZModCondition.matrixNeZero_4 (hJImpl : TraceZModCondition J) : J.det ≠ 0 := by
  simpa using hJImpl.2 0

theorem TraceZModCondition.powNeDet (hJImpl : TraceZModCondition J) (a : ZMod p) : a ^ 2 ≠ -J.det := by
  intro h
  exact hJImpl.2 a (by rw [h]; ring)

theorem TraceZModCondition.mulNeZero_5 (hJImpl : TraceZModCondition J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hJImpl.1
  apply hJImpl.2 (J 0 0)
  rw [Matrix.det_fin_two]
  linear_combination J 0 0 * ht - h

theorem TraceZModCondition.notZModCondition (hJImpl : TraceZModCondition J) (hp : p ≠ 2) : ¬ ZModCondition_3 J := by
  rintro ⟨c, hc⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have hc0 : c = 0 := by
    have ht := hJImpl.1
    rw [hc] at ht
    have ht' : c = 0 ∨ (2 : ZMod p) = 0 := by simpa [Matrix.trace_fin_two] using ht
    exact ht'.resolve_right h2
  apply TraceZModCondition.matrixNeZero_4 hJImpl
  rw [hc, hc0]
  simp

end Corollaries.LargeModPImage
