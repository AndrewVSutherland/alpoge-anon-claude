module
public import P.LogMeasureWeights.ConePointAverages.AddOneNeZeroHj

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.Order
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem filterInProof_7 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨measurableGt hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [mulIdentity_65, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (leRflZeroMulLe f μ).trans (hB μ)

theorem measurableConditionGt {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) : MeasurableCondition n (coneInProof_2 n (a 0)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact ha.1 0
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact hB 0 μ
    · exact zero_le
  · unfold coneInProof_2; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · unfold coneInProof_2; simp [show ¬ m < n by omega]

theorem isUnitZMod_6 {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · set x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n)) with hx
    have himgImpl : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x = w - v := by
      rw [hx, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hvalImpl : ((x.val : ℕ) : ZMod p) = w - v := by
      rw [← himgImpl, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hnd : ¬ p ∣ x.val := fun hd =>
      (sub_ne_zero.2 h.symm) (by rw [← hvalImpl]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm

theorem addIdentity_134 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      onePointZMod E₁ E₂ w = fun ω => β * onePointZMod_2 E₁ E₂ v ω + χ * onePointZMod E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [onePointZMod, onePointZMod_2]⟩
  · exact ⟨1, 0, by funext ω; simp [onePointZMod, onePointZMod_2]⟩
  · have hNeInProof : v ≠ w := fun h => hvw (h ▸ rfl)
    refine ⟨(isUnitZMod_6 (n := n) hNeInProof).unit, 1, ?_⟩
    funext ω
    simp only [onePointZMod, onePointZMod_2, IsUnit.unit_spec]
    ring

end ZeroFreeHalfPlane.Cone.Order
