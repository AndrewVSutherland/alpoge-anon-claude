module

public import P.EllipticGaloisImages.WithoutComplexMultiplication.TraceDistinct
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane

namespace NcardVolumeCondition

theorem traceBound_3 {p : ℕ} (hp : p.Prime) {l : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l)
    (hs : ∀ s : ℤ, A ≠ s • 1) {τ : ℍ} (hτ : NullCondition A τ τ)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : J.trace = 0) {c : ZMod p} (hc : c ≠ 1)
    (dependsOnInProof_17 : A.map ((↑) : ℤ → ZMod p) * J = c • (J * A.map ((↑) : ℤ → ZMod p))) (a : ZMod p) :
    NullCondition (2 • A - A.trace • 1) τ τ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) →
        ZModDetCondition (a • 1 + J) ((k : ℤ) • (2 • A - A.trace • 1)) := by
  have hpf : Fact p.Prime := ⟨hp⟩
  have hX : 2 • A - A.trace • 1 =
      !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, two_smul,
        Matrix.add_apply, Matrix.trace_fin_two] <;> simp <;> ring
  rw [hX]
  have hTrace_2 : (!![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0] :
      Matrix (Fin 2) (Fin 2) ℤ).det = 4 * A.det - A.trace ^ 2 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  have hD : 0 < 4 * A.det - A.trace ^ 2 :=
    sub_pos.mpr (traceDistinct hs hτ).2
  refine ⟨⟨hTrace_2 ▸ hD, ?_⟩, ?_⟩
  · simp
    linear_combination 2 * hτ.2
  intro k hk1Impl hk
  have hl : 0 < l := by
    have : (0 : ℤ) < l := by nlinarith [sq_nonneg A.trace]
    exact_mod_cast this
  have existsDenCast : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by positivity)).mp hk
  have hPowEqZeroLe : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hExpEqBy_4 : 81 * k ^ 4 * l ^ 4 ≤ p := by
    have h : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p :=
      calc ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) = ((k : ℝ) * (3 * l)) ^ 4 := by push_cast; ring
        _ ≤ ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) existsDenCast 4
        _ = p := hPowEqZeroLe
    exact_mod_cast h
  have hk0Impl : (0 : ℤ) < k := by exact_mod_cast hk1Impl
  have hdk : ((k : ℤ) • !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0] :
      Matrix (Fin 2) (Fin 2) ℤ).det = (k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2) := by
    rw [Matrix.det_smul, hTrace_2]
    simp
  have hDPos : 0 < (k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2) := mul_pos (pow_pos hk0Impl 2) hD
  have hsq : ((k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2)) ^ 2 ≤ p := by
    have hDle : 4 * A.det - A.trace ^ 2 ≤ 4 * l := by rw [hA]; nlinarith [sq_nonneg A.trace]
    have hD2Impl := pow_le_pow_left₀ hD.le hDle 2
    have hl1Impl : (1 : ℤ) ≤ l := by exact_mod_cast hl
    calc ((k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2)) ^ 2
        = (k : ℤ) ^ 4 * (4 * A.det - A.trace ^ 2) ^ 2 := by ring
      _ ≤ (k : ℤ) ^ 4 * (4 * l) ^ 2 := mul_le_mul_of_nonneg_left hD2Impl (by positivity)
      _ ≤ 81 * (k : ℤ) ^ 4 * l ^ 4 := by
        nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) ^ 4 * l ^ 2)
          (by nlinarith : (0 : ℤ) ≤ 81 * l ^ 2 - 16)]
      _ ≤ p := by exact_mod_cast hExpEqBy_4
  refine ⟨?_, hdk ▸ hDPos, Or.inl ⟨?_, hdk ▸ hsq⟩⟩
  · intro h0
    have h := RingHom.map_det (Int.castRingHom (ZMod p))
      ((k : ℤ) • !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0])
    have hm : (Int.castRingHom (ZMod p)).mapMatrix
        ((k : ℤ) • !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0]) = 0 := h0
    rw [hm, Matrix.det_zero, hdk] at h
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have hpleImpl := Int.le_of_dvd hDPos hdvd
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  · have h1 : (A.map ((↑) : ℤ → ZMod p) * J).trace = c * (A.map ((↑) : ℤ → ZMod p) * J).trace := by
      conv_lhs => rw [dependsOnInProof_17, Matrix.trace_smul, Matrix.trace_mul_comm J]
      rfl
    have hT : (A.map ((↑) : ℤ → ZMod p) * J).trace = 0 := by
      have : (1 - c) * (A.map ((↑) : ℤ → ZMod p) * J).trace = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc.symm)
    rw [Matrix.adjugate_fin_two]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hT hJImpl ⊢
    linear_combination (k : ZMod p) * ((A 0 0 : ZMod p) + A 1 1) * hJImpl - 2 * (k : ZMod p) * hT

end NcardVolumeCondition
