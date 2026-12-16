import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.EquivOfCardEqBlockDiagonalNegTheory
open Matrix
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrixIdentity_545 {R : Type} [Ring R] (δ : ℕ) : adjoinEqA R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [adjoinEqA, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem equivEqZero (torsionPoints_4 : EvalDetLogCondition) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n subringZMod}
    (h : (δ : subringZMod) • A = (δ : subringZMod) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : subringZMod) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (torsionPoints_4.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem specIdentity_2 {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • adjoinEqA ℚ T') * adjoinEqA ℚ T = 1 := by
    rw [Matrix.smul_mul, ← mulIdentity_14, h, matrixIdentity_545, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← mulIdentity_14] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change adjoinEqA ℚ (T * T') = adjoinEqA ℚ (δ • 1)
  rw [matrixIdentity_545]
  calc adjoinEqA ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • adjoinEqA ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : adjoinEqA R T * B = A * adjoinEqA R T) :
    (δ : R) • (B * adjoinEqA R T') = (δ : R) • (adjoinEqA R T' * A) := by
  calc (δ : R) • (B * adjoinEqA R T') = adjoinEqA R (T' * T) * B * adjoinEqA R T' := by
        rw [h1, matrixIdentity_545]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = adjoinEqA R T' * A * adjoinEqA R (T * T') := by
        rw [mulIdentity_14, mulIdentity_14, Matrix.mul_assoc (adjoinEqA R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (adjoinEqA R T' * A) := by rw [h2, matrixIdentity_545, Matrix.mul_smul, Matrix.mul_one]

theorem hTSubgroup (torsionPoints_4 : EvalDetLogCondition) (k : snocLast) (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι) (L' : EvenAevalIdentityValuationData (subgroupRingAut k) κ) (hi : CardSubringZModCondition L' L) (hm : intermediateFieldMatrix k L) :
    intermediateFieldMatrix k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have hT2Impl : adjoinEqA ℝ T * L'.j = L.j * adjoinEqA ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (subgroupRingAut k)), adjoinEqA subringZMod T * L'.ρ s = L.ρ s * adjoinEqA subringZMod T := hT
  have hTT := specIdentity_2 hc hδ hT'
  have hj' : adjoinEqA ℝ T' * L.j = L'.j * adjoinEqA ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' hTT hT2Impl.1)).symm
  have hLamBound_4 : ∀ s, adjoinEqA subringZMod T' * L.ρ s = L'.ρ s * adjoinEqA subringZMod T' := fun s =>
    (equivEqZero torsionPoints_4 hδ (move hT' hTT (hT2Impl.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, hJImpl, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : adjoinEqA ℚ T * adjoinEqA ℚ T' = (δ : ℚ) • 1 := by rw [← mulIdentity_14, hTT, matrixIdentity_545]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((adjoinEqA ℚ T)ᵀ * E * adjoinEqA ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← hJImpl]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [mulIdentity_14, transpose_mul]
    calc (adjoinEqA ℚ (φ i))ᵀ * (adjoinEqA ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((adjoinEqA ℚ T)ᵀ * E * adjoinEqA ℚ T)) * (adjoinEqA ℚ T' * adjoinEqA ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((adjoinEqA ℚ (φ i))ᵀ * (adjoinEqA ℚ T * adjoinEqA ℚ T')ᵀ * E * (adjoinEqA ℚ T * adjoinEqA ℚ T') * adjoinEqA ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [mulIdentity_14, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [mulIdentity_14, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, hLamBound_4, Matrix.mul_assoc]⟩

end TorsionPoints.P.EquivOfCardEqBlockDiagonalNegTheory
