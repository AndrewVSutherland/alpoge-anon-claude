import P.MumfordTateHeights.ThetaValueBounds.UnivEraseDivNat

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ModNatDivNatTheory
open Matrix OptimalSubvarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.MulDenEqNumDenPosTheory SiegelModularVarieties

theorem finBasisUniv (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (hA : OptimalSubvarieties.ThetaValueBounds.SubringPrimeCondition) : OptimalSubvarieties.ThetaValueBounds.MvPolynomialAlgebraicNumbers := by
  intro g r m
  obtain ⟨c, hc⟩ := hA (idealMvPowerSeries_2 g) (Fin r)
  refine ⟨(m * r + 3 + 2 + m) * c, fun τ hτ v ψ D X hvImpl hψ hE hR => ?_⟩
  have hreImpl := fun b => divNatIdentity ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (derivationInProof (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR hreImpl
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : idealMvPowerSeries_2 g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, q1Impl, z1Impl, U1Impl, U2Impl, submonoidInProof_8, NumberFieldWeierstrassCurveCondition_18⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = matrixInProof_476 ψ D b i} (matrixInProof_12 v) (fun i j => (hvImpl i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨b1Impl, e, a, e0, e1, e2⟩ := hb
      have e3Impl : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (matrixMatrix_10 ψ D b i (fun p => by exact_mod_cast b1Impl p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((matrixInProof_476 ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [matrixIdentity_490, hreImpl, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [matrixInProof_12, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (isIntegralEqAdd _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, univEraseDivNat ψ D b w i = 0 := fun w => (U2Impl w).trans
    ⟨fun h b hb i => (matrixIdentity_490 ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (matrixIdentity_490 ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, q1Impl.trans hb, fun i j => (z1Impl i j).trans (by exact_mod_cast hb), wordInProof U1Impl hb, fun a ha w hw => ?_,
    (NumberFieldWeierstrassCurveCondition_18 ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (logLeMul g).2.2.2.1 (Set.range fun l => derivationInProof (ψ l))
    have h3 := (h1 a).1 (((logLeMul g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -ofRealIdentity τ * toR (derivationInProof (ψ l)) = toR (derivationInProof (ψ l)) * -ofRealIdentity τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [mulEqSum_4 ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := submonoidInProof_8 a ha
    have h2 : ∀ i j, (v + matrixInProof_4 (algebraMapIdentity_5 q z)) i j = v i j + z i j / q := fun i j => by
      simp [matrixInProof_4, algebraMapIdentity_5, div_eq_inv_mul]
    simp only [matrixInProof_12, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, inlInr_2, n, hn⟩ := mulIdentity_314 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := mulIdentity_314 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (hreImpl n i).symm.trans (sumIdentity_212 ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, univEraseDivNat ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [univEraseDivNat]
      | add _ _ _ _ p p' => rw [addIdentity_313, p, p', add_zero]
      | smul _ _ _ p => rw [mulIdentity_454, p, mul_zero]
    have h3 := h2 _ hs
    rw [mulIdentity_454, sumIdentity_212 ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 inlInr_2.ne') (Nat.cast_ne_zero.2 P0))

end OptimalSubvarieties.ModNatDivNatTheory
