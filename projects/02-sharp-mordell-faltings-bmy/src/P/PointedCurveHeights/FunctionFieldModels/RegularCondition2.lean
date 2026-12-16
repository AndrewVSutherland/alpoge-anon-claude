import P.PointedCurveHeights.FunctionFieldModels.RegularConstants

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field

theorem regularCondition_2 : RegularCondition_2 := by
  intro hC hR hD F K _ _ _ _ g D y
  refine ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => e ▸ D.isIntegralAdjoin_15 f hf⟩
  obtain ⟨_, -, -, hI⟩ := hR F K g D
  obtain ⟨t, n⟩ := D.transcendentalFiniteDimensional_2
  obtain ⟨t', n'⟩ := D.transcendentalFiniteDimensional
  obtain ⟨-, -, -, hP, -⟩ := hC F K _ t n
  obtain ⟨-, -, -, hP', hE⟩ := hC D.κ D.L _ t' n'
  obtain ⟨m, ⟨⟨hm, e'⟩, e⟩, hg⟩ := ((((hE y hy).and (D.genusImpl.2.2 _ D.regular.1).2.2).and
    (D.genusImpl.1.2 _ fun h => D.regular.1 (D.algebraMapMembership_10 _ h)).2.2).and (eventually_gt_atTop g)).exists
  have hpos : 0 < finrank F (submoduleInProof_58 F D.φ.1 m) := by
    have := finrank_pos (R := F⟮D.φ.1⟯) (M := K)
    nlinarith
  obtain ⟨W, hW, hd⟩ := hD F K g D _ (Module.finite_of_finrank_pos hpos)
  rw [D.regular.2] at e'
  have := Module.finite_of_finrank_pos (R := D.κ) (M := submoduleInProof_58 D.κ (D.ρ D.φ) m) (by omega)
  have key : W = submoduleInProof_58 D.κ (D.ρ D.φ) m := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h1, h2⟩ := (hP m f).1 hf
    refine (hP' m _).2 ⟨D.isIntegralAdjoin_15 f (((hI _ (.inl rfl)).2 _).2 ⟨f.2, h1⟩), ?_⟩
    have h : IsIntegral (Algebra.adjoin D.κ {D.ρ D.fderivIdentity}) (D.ρ (f * D.fderivIdentity ^ m)) :=
      D.swap.isIntegralAdjoin_15 (f * D.fderivIdentity ^ m) (((hI _ (.inr rfl)).2 _).2
        ⟨(f * D.fderivIdentity ^ m).2, by simpa [NumberFieldFinrankCondition.fderivIdentity, div_eq_mul_inv] using h2⟩)
    rwa [map_mul, map_pow, D.matrixZModMembership, inv_pow, ← div_eq_mul_inv] at h
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hm)
  exact ⟨f, ((hI _ (.inl rfl)).2 _).2 ⟨f.2, ((hP m f).1 hf).1⟩, rfl⟩

end Arithmetic.MilnorWood.Field
