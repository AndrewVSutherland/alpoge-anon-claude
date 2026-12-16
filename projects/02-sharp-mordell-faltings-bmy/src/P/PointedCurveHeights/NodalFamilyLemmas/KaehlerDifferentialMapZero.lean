import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace kaehlerDifferentialMapZero

theorem smoothCurveIdentity {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : power F m (a • ω) = a ^ m • power F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, power] using h

theorem valueEqZero_275 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    power F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

end kaehlerDifferentialMapZero

theorem kaehlerDifferentialMapZero : ArithmeticSmoothCurveCondition_36 := by
  intro _ F K _ _ _ _ _ v m M N τ s H _ hW W hvImpl
  obtain ⟨⟨u, d, g⟩, hc, hf⟩ := hW W hvImpl
  obtain ⟨hD, hd, -, -, -⟩ := hc
  simp only at hD hd hf
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.2.1, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, kaehlerDifferentialMapZero.valueEqZero_275]
  · rw [hD, smul_smul, kaehlerDifferentialMapZero.smoothCurveIdentity, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

end Arithmetic.SmoothCurve.NodalFamilyLemmas
