import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry NodalFamilyLemmas NodalFamily IntermediateField

theorem subsingletonElimInProof_5 : ArithmeticSmoothCurveCondition_51 := by
  intro b Φ P K L _ _ _ t q e m
  have m' : comapAlgebraMap t ∈ P.V := by
    have h : comapAlgebraMap (q ≫ Φ.π) ∈ P.V := P.le m
    rw [e] at h
    exact (congrArg t (Subsingleton.elim (α := PrimeSpectrum K) _ _)).subst h
  obtain ⟨⟨t', ht⟩, k⟩ := ((b.restrictInProof_3 Φ.T P.V K).1 t).imp (· m') (·.1 L (algebraMap K L))
  obtain ⟨⟨ρ, hρ⟩, k'⟩ := ((b.restrictInProof_3 Φ.X P.U L).1 q).imp (· m) (·.2 _ Φ.π P.V P.le)
  obtain ⟨⟨φ, h1, h2⟩, v, -⟩ := b.restrictInProof Φ.X L q
  have V : ∀ a, Value q (P.ι a) (ρ a) := fun a => (v P.U P.mem a _ m).2 (((hρ a).1 _).2 rfl)
  refine ⟨t', ρ, fun g => ((ht g).1 _).2 rfl, V, RingHom.ext fun g => ((hρ _).1 _).1 ((k' g _ m).2 ?_),
    le_antisymm (adjoin.mono _ _ _ ?_) (adjoin_le_iff.2 ?_)⟩
  · rw [e]
    exact k g _ (((ht g).1 _).2 rfl)
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, V a⟩
  · rintro w ⟨f, hf⟩
    obtain ⟨r, rfl⟩ := (h1 _ _).1 hf
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, a, e'⟩ := ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) P.U P.mem).2.2 P.affine).1 _ m f r
    obtain ⟨submoduleInProof_2, mvPolynomialSubring⟩ := (h1 _ _).1 (V s)
    obtain ⟨aevalMemSubmodule, singleIdentity⟩ := (h1 _ _).1 (V a)
    have n : ρ s ≠ 0 := mvPolynomialSubring ▸ (h2 _).2 ⟨s0, submoduleInProof_2, s1⟩
    have : ρ a = ρ s * φ ⟨f, r⟩ := by
      rw [← mvPolynomialSubring, ← singleIdentity, ← map_mul]
      exact congrArg φ (Subtype.ext e')
    rw [← mul_div_cancel_left₀ (φ ⟨f, r⟩) n, ← this]
    exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨s, rfl⟩)

end Arithmetic.SmoothCurve.FamilyHeightBounds
