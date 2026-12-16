import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.IsMonHomAdditive
set_option autoImplicit false

open CanonicalHeights.P.NegNsmulMonoidHomTheory in
theorem CanonicalHeights.P.canonicalHeights_32 : CanonicalHeights.GroundAbelianVarietyCondition_3 := by
  rintro K A S S' N n0 h ⟨n, n1, d⟩
  refine ⟨N * n, mul_ne_zero n0 n1, fun O o => (d O o).imp fun Q q => ⟨?_, q.2⟩⟩
  rw [mul_nsmul']
  refine mul ?_ q.1
  rintro _ ⟨P, m, f, hf, rfl⟩
  obtain ⟨φ, e⟩ : ∃ φ : CanonicalHeights.RationalPointInProof A →+ CanonicalHeights.RationalPointInProof A, ∀ P, φ P = Additive.ofMul (CategoryTheory.CategoryStruct.comp (Additive.toMul P) f) := hom f hf
  have k : ∀ P' ∈ S', φ P' ∈ CanonicalHeights.module S' := fun P' m' => AddSubgroup.subset_closure ⟨P', m', f, hf, e P'⟩
  exact (congrArg (N • · ∈ CanonicalHeights.module S') (e P)).mp (evalDistinct φ k (h P m))
