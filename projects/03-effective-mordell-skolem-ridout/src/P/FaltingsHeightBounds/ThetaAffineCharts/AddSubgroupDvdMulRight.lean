module

public import P.FaltingsHeightBounds.ThetaAffineCharts.AddSubgroupCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module Height ThetaEmbeddingBounds

theorem addSubgroupDvdMulRight : AddSubgroupCondition_10 := by
  intro M₁ C₁ D addSubgroupInProof_2 hT hA hB g n
  obtain ⟨hM₁, hExpIdentity_3⟩ := hT (8 * g) n
  refine ⟨by positivity, dvd_mul_right 8 _, fun M hM hdvd d => ?_⟩
  have h8Impl : 8 ∣ M := (dvd_mul_right 8 _).trans hdvd
  have h1 : M₁ (8 * g) n ∣ M := (dvd_mul_left _ 8).trans hdvd
  intro K _ X S σ U t u hK hX hgood hexpImpl
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, hderivLift, hfac, hinImpl⟩ :=
    hA g M hM h8Impl d K X S σ U t u hK hX hgood hexpImpl
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, hderivLift, hfac, ?_⟩
  have hθ := hExpIdentity_3 M hM h1 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hB (D g M d) d K L hKL hK hderivLift S hinImpl
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have honeImpl : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set TorsionValuationSubringCondition : ℕ → ℝ := fun k => (C₁ (8 * g) n M k : ℝ) with evalEvalInProof_14
  have hFinrankEqBy_2 : TorsionValuationSubringCondition (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D g M d + 1), TorsionValuationSubringCondition k := by
    have b : TorsionValuationSubringCondition (finrank ℚ L) / finrank ℚ L ≤ TorsionValuationSubringCondition (finrank ℚ L) :=
      div_le_self (Nat.cast_nonneg _) honeImpl
    have c : TorsionValuationSubringCondition (finrank ℚ L) ≤ ∑ k ∈ Finset.range (D g M d + 1), TorsionValuationSubringCondition k :=
      Finset.single_le_sum (f := TorsionValuationSubringCondition) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hderivLift))
    linarith
  have hgeImpl : (0 : ℝ) ≤ 8 * g + 1 / (n + 1 : ℝ) := by positivity
  have hIcoMembership : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + 1 / (n + 1 : ℝ)) * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
        TorsionValuationSubringCondition (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    simpa [evalEvalInProof_14] using hθ
  have hmul := mul_le_mul_of_nonneg_left hdisc hgeImpl
  unfold addSubgroupRange
  simp only [evalEvalInProof_14] at hFinrankEqBy_2 hIcoMembership
  nlinarith

end Arithmetic.AbelianHeights
