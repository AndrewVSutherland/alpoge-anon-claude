import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MinpolyIsIntegral
set_option autoImplicit false

theorem SmoothHypersurfaces.smoothHypersurfaces_43 : SmoothHypersurfaces.CharZeroFiniteDimensionalCondition_7 := by
  intro K₀ K _ _ _ _ _ h Ω _ _ _ T r submoduleInProof_51
  let : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  have : IsScalarTower K₀ K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure K₀ Ω := .ofAlgebraic K₀ K Ω
  have : Algebra.IsAlgebraic K₀ Ω := IsAlgClosure.isAlgebraic
  obtain ⟨W, fWImpl, hW⟩ := SmoothHypersurfaces.MatrixMvPolynomialCondition_3.aevalEqU K₀ K (Ω := Ω)
  obtain ⟨T₀, f₀, h₀⟩ := SmoothHypersurfaces.MatrixMvPolynomialCondition_3.aevalEqZero_4 K₀ (fWImpl.union (submoduleInProof_51.image (algebraMap K Ω)))
  obtain ⟨M₀, _, m⟩ := h Ω T₀ (Module.finrank K₀ K * r) f₀
  obtain ⟨M, fd, l⟩ := SmoothHypersurfaces.MatrixMvPolynomialCondition_3.up K₀ K M₀
  refine ⟨M, fd, fun y d u => l y (m y ((SmoothHypersurfaces.MatrixMvPolynomialCondition_3.asIdealEqP K₀ K y).trans (Nat.mul_le_mul_left _ d)) fun O o σ i => ?_)⟩
  obtain ⟨τ, e⟩ := hW O (fun x a => h₀ O o x (.inl a)) σ i
  rw [← e] at i ⊢
  exact u O (fun t a => h₀ O o _ (.inr ⟨t, a, rfl⟩)) τ i
