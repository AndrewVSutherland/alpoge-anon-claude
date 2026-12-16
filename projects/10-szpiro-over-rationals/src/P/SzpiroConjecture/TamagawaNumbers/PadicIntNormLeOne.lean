module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma powDvdMul {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}
    (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma normLeOneInProof_37 {y : ℚ_[p]} {c r : ℤ_[p]}
    (h : y * (y + c) = r) : ‖y‖ ≤ 1 := by
  by_contra! hy
  have hc : ‖(c : ℚ_[p])‖ < ‖y‖ := c.2.trans_lt hy
  have hsum : ‖y + c‖ = ‖y‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hc.ne', max_eq_left hc.le]
  have hr := congrArg norm h
  rw [norm_mul, hsum] at hr
  nlinarith [r.2]

theorem padicIntNormLeOne : PrimeConditionCondition_24 := by
  intro primeCondition_24 p _ W x y hW hodd hxy
  obtain ⟨-, realInProof_35, hVAddEqB, -, hPowIdentity_15⟩ := hW
  obtain ⟨k, hk⟩ := hodd
  by_contra! hx
  have hx1 : ‖x‖ ≤ 1 := by
    by_contra! h
    nlinarith [PadicInt.norm_le_one W.b₈]
  obtain ⟨X, rfl⟩ : ∃ X : ℤ_[p], (X : ℚ_[p]) = x := ⟨⟨x, hx1⟩, rfl⟩
  rw [Affine.equation_iff] at hxy
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, PadicInt.algebraMap_apply] at hxy
  have hy1 : ‖y‖ ≤ 1 := normLeOneInProof_37 (c := W.a₁ * X + W.a₃)
    (r := X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) (by push_cast; linear_combination hxy)
  obtain ⟨Y, rfl⟩ : ∃ Y : ℤ_[p], (Y : ℚ_[p]) = y := ⟨⟨y, hy1⟩, rfl⟩
  have hXY : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ :=
    Subtype.coe_injective (by push_cast; exact hxy)
  have hPBound_5 : (p : ℤ_[p]) ^ (2 * k + 1) ∣ W.b₈ :=
    Ideal.mem_span_singleton.1 ((PadicInt.mem_span_pow_iff_le_valuation _ hPowIdentity_15 _).2 hk.ge)
  have hPowEqZeroLe := hPBound_5.trans realInProof_35
  have hMulDivisibility := hPBound_5.trans hVAddEqB
  have hX2 : (p : ℤ_[p]) ^ (2 * k + 1) ∣ X ^ 2 := by
    have hn : ‖W.b₈‖ = (p : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) := by
      rw [PadicInt.norm_eq_zpow_neg_valuation hPowIdentity_15, hk]
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, norm_pow,
      PadicInt.norm_def, ← hn]
    exact hx
  have hX : (p : ℤ_[p]) ^ (k + 1) ∣ X := primeCondition_24 p X 0 k (dvd_zero _) (by simpa [sq] using hX2)
  set A := 2 * Y + W.a₁ * X + W.a₃ with hAEqAdd
  set B := 3 * X ^ 2 + 2 * W.a₂ * X + W.a₄ - W.a₁ * Y with hBdefImpl
  have hA2 : A ^ 2 = 4 * X ^ 3 + W.b₂ * X ^ 2 + 2 * W.b₄ * X + W.b₆ := by
    simp only [hAEqAdd, b₂, b₄, b₆]
    linear_combination 4 * hXY
  have hA : (p : ℤ_[p]) ^ (k + 1) ∣ A := by
    refine primeCondition_24 p A 0 k (dvd_zero _) ?_
    rw [add_zero, ← sq, hA2]
    refine dvd_add (dvd_add (dvd_add ((hX2.trans (pow_dvd_pow X (by norm_num))).mul_left 4)
      (hX2.mul_left _)) ((hPowEqZeroLe.mul_left 2).mul_right X)) hMulDivisibility
  have hBA : B * (B + W.a₁ * A) = (W.a₂ + 3 * X) * A ^ 2 - W.b₈ -
      (3 * (X * W.b₆) + 3 * (X ^ 2 * W.b₄) + X * X ^ 2 * W.b₂ + 3 * (X ^ 2 * X ^ 2)) := by
    simp only [hAEqAdd, hBdefImpl, b₂, b₄, b₆, b₈]
    linear_combination (-12 * X - W.a₁ ^ 2 - 4 * W.a₂) * hXY
  have hA2Impl : (p : ℤ_[p]) ^ (2 * k + 2) ∣ (W.a₂ + 3 * X) * A ^ 2 :=
    (powDvdMul (by omega) hA hA).mul_left _ |>.trans (by rw [sq])
  have hR : (p : ℤ_[p]) ^ (2 * k + 2) ∣
      3 * (X * W.b₆) + 3 * (X ^ 2 * W.b₄) + X * X ^ 2 * W.b₂ + 3 * (X ^ 2 * X ^ 2) :=
    dvd_add (dvd_add (dvd_add ((powDvdMul (by omega) hX hMulDivisibility).mul_left 3)
      ((powDvdMul (by omega) hX2 hPowEqZeroLe).mul_left 3))
      ((powDvdMul (by omega) hX hX2).mul_right _))
      ((powDvdMul (by omega) hX2 hX2).mul_left 3)
  have hlowImpl : ∀ {z : ℤ_[p]}, (p : ℤ_[p]) ^ (2 * k + 2) ∣ z → (p : ℤ_[p]) ^ (2 * k + 1) ∣ z :=
    fun h ↦ (pow_dvd_pow _ (by omega)).trans h
  have hB : (p : ℤ_[p]) ^ (k + 1) ∣ B :=
    primeCondition_24 p B (W.a₁ * A) k (hA.mul_left _) (hBA ▸ dvd_sub (dvd_sub (hlowImpl hA2Impl) hPBound_5) (hlowImpl hR))
  have htargetInProof : (p : ℤ_[p]) ^ (2 * k + 2) ∣ B * (B + W.a₁ * A) :=
    powDvdMul (by omega) hB (dvd_add hB (hA.mul_left _))
  have h8Impl : (p : ℤ_[p]) ^ (2 * k + 2) ∣ W.b₈ := by
    convert dvd_sub (dvd_sub hA2Impl hR) htargetInProof using 1
    rw [hBA]
    ring
  have := (PadicInt.mem_span_pow_iff_le_valuation _ hPowIdentity_15 _).1 (Ideal.mem_span_singleton.2 h8Impl)
  omega

end Corollaries
