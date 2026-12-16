import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

namespace Corollaries.EllipticTranscendence

open Matrix
open scoped MatrixGroups Classical

namespace NumberFieldWeierstrassCurveCondition_75

variable {p : ℕ}

theorem mulEqDet_6 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hJImpl : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [Matrix.trace_fin_two] at hJImpl
  have hd : J 1 1 = -J 0 0 := by linear_combination hJImpl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

theorem matrixVecMulVecMulNe [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (x : ZMod p) : a ᵥ* J ≠ x • a := by
  intro h
  have h2 : a ᵥ* (J * J) = (x ^ 2) • a := by
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
  rw [mulEqDet_6 J hJImpl.1, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  have h3 : (x ^ 2 + J.det) • a = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  exact hJImpl.2 x ((smul_eq_zero.mp h3).resolve_right ha)

theorem valueEqZero_1340 {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    ext i
    simp
  rw [this, map_zero]

abbrev zMod_248 : Fin 2 → ZMod p := ![1, 0]

def zMod_57 : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem zModIdentity_361 :
    ((zMod_57 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ (zMod_248 : Fin 2 → ZMod p) = zMod_248 := by
  ext i
  fin_cases i <;> simp [zMod_57, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem valueEqZero_1205 [Fact p.Prime] (hp : 5 ≤ p) (w : Fin 2 → ZMod p) (s : ℤˣ)
    (h : ((zMod_57 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = (s : ℤ) • w) : w 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [zMod_57, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h0
  · have two : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    simp at h1
    have : (2 : ZMod p) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two

theorem wEqZMod [NeZero p] (w : Fin 2 → ZMod p) (h : w 1 = 0) : w = (w 0).val • zMod_248 := by
  ext i
  fin_cases i <;> simp [h]

end NumberFieldWeierstrassCurveCondition_75

open NumberFieldWeierstrassCurveCondition_75 in
theorem corollariesInProof_153 : Corollaries.EllipticTranscendence.NumberFieldWeierstrassCurveCondition_75 := by
  intro F _ _ W p hp hPBound hN hB
  have := Fact.mk hp
  obtain ⟨e, J, ⟨he, hEBound⟩, hJImpl, hcomm⟩ := hN
  obtain ⟨e', ⟨heImpl, hHe_7⟩, hbig⟩ := hB
  obtain ⟨σ, hσ⟩ := hbig zMod_57
  obtain ⟨s, hs⟩ := hcomm σ
  obtain ⟨a, ha⟩ := hEBound (e' zMod_248) (valueEqZero_1340 (M := Corollaries.AlgebraMapCarrier W) e' _)
  have hfix : Corollaries.pointsAlgebraicClosure W σ (e a) = e a := by
    rw [ha, hσ, zModIdentity_361]
  obtain ⟨w, hw⟩ := hHe_7 (e (a ᵥ* J)) (valueEqZero_1340 (M := Corollaries.AlgebraMapCarrier W) e _)
  have hQ := hs a a hfix
  rw [← hw, hσ, ← map_zsmul] at hQ
  have hw1 := valueEqZero_1205 hPBound w s (heImpl hQ)
  rw [wEqZMod w hw1, map_nsmul, ← ha, ← map_nsmul] at hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    have := heImpl (ha.symm.trans (map_zero e').symm)
    simpa using congrFun this 0
  apply matrixVecMulVecMulNe hJImpl ha0 (w 0)
  rw [← he hw, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end Corollaries.EllipticTranscendence
