module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData

namespace SubmoduleMatrixFrameData

theorem valueEqZero_314 {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

theorem sumNeZero_16 {K L : Type} [Field K] [CharZero K] [Field L] (ι : K →+* L) (wronskian : CharZeroDerivationCondition_8)
    {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (hx : ArithmeticCondition_75 v x) (y : τ → L) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), ∑ b, y b * ι (matrixNeNatAbs (v ∘ a) (x b)) ≠ 0 := by
  obtain ⟨m, a, hdetImpl⟩ := wronskian K r τ v x hx
  set M : Matrix τ τ K := Matrix.of fun b l => matrixNeNatAbs (v ∘ a b) (x l) with hMdefImpl
  have hM : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero ι).mpr hdetImpl
  have hNeInProof : Matrix.mulVec (ι.mapMatrix M) y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hNeInProof
  refine ⟨m b, a b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hMdefImpl, Matrix.of_apply,
    Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end SubmoduleMatrixFrameData

theorem liftCondition_49 : LiftCondition_45 := by
  intro commuting span wronskian independent small order 𝒮 X Φ r v lam hlam hΦ hvImpl hEqInProof_42
  by_contra hno
  obtain ⟨v', transcendentalAlgebraMap_9, hspanImpl, hcomm⟩ := commuting 𝒮 X r v hvImpl
  have hLamIdentity_30 : ∀ Φ', X.CharZeroCondition_2 Φ' → Φ ⊆ Φ' → X.MatrixDetCondition_6 Φ' v' (-lam) :=
    fun Φ' h₁ h₂ => span 𝒮 X Φ' r v v' (-lam) hvImpl.1 hspanImpl (hEqInProof_42 Φ' h₁ h₂)
  have hValuationEqNotLt : ¬ X.AlgebraicIndependentCondition v' := by
    rintro ⟨b, t, hb, ht, hkill⟩
    refine hno ⟨b, t, hb, ht, fun a k => ?_⟩
    refine SubmoduleMatrixFrameData.valueEqZero_314 (s := Set.range v') ?_ ?_
    · rintro d ⟨c, rfl⟩
      exact hkill c k
    · rw [hspanImpl]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨t, ht0Impl, hind⟩ := independent 𝒮 X r v' transcendentalAlgebraMap_9 hValuationEqNotLt
  obtain ⟨H, hH⟩ := order 𝒮 X (r + 1) t ht0Impl
  obtain ⟨k, y, hy0, hSmallLam, hvan⟩ := small 𝒮 X r v' t (⌈H / lam⌉₊ + 1) transcendentalAlgebraMap_9 hcomm
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hy0 (funext fun b => (b 0).elim0))
  classical
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.ι (matrixNeNatAbs (v' ∘ a) (existsSubalgebraAlgebraicIndependent t b)) ≠ 0 :=
    SubmoduleMatrixFrameData.sumNeZero_16 X.ι wronskian v' (existsSubalgebraAlgebraicIndependent t) (hind k) y hy0
  have hm : (Nat.find hex : ℝ) * lam ≤ k * H := hH Φ r k (Nat.find hex) v' lam y hΦ transcendentalAlgebraMap_9 hLamIdentity_30 hSmallLam
    (fun j hj a => by
      by_contra h
      exact Nat.find_min hex hj ⟨a, h⟩)
    (Nat.find_spec hex)
  have hCoefEqSumNonneg : (⌈H / lam⌉₊ + 1) * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (hvan _ (not_le.mp h) a)
  have hAlgebraMapIdentity_118 : ((⌈H / lam⌉₊ : ℝ) + 1) * k ≤ Nat.find hex := by exact_mod_cast hCoefEqSumNonneg
  have hA : H < ((⌈H / lam⌉₊ : ℝ) + 1) * lam := by
    have h := Nat.le_ceil (H / lam)
    rw [div_le_iff₀ hlam] at h
    nlinarith
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hAlgebraMapIdentity_118 hlam.le, mul_lt_mul_of_pos_left hA hValueEqZero_15]

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
