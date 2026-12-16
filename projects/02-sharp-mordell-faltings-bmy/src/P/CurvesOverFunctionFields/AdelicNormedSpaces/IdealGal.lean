import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.NormalLogNeZeroOfPosOfNeOneTheory

open Module IntermediateField
open scoped NNReal

variable {K Ω V V' : Type} [Field K] [Field Ω] [Algebra K Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] (σ : Ω ≃ₐ[K] Ω) (j : V ≃+ V') {r : ℕ}

theorem sumIdentity_197 (hj : ∀ (c : Ω) v, j (c • v) = σ c • j v) (a : Fin r → Ω) (f : Fin r → V) :
    j (∑ i, σ.symm (a i) • f i) = ∑ i, a i • j (f i) := by
  rw [map_sum]
  simp [hj]

theorem submoduleIff_68 (hj : ∀ (c : Ω) v, j (c • v) = σ c • j v) (f : Fin r → V) (w : V') :
    w ∈ Submodule.span Ω (Set.range (j ∘ f)) ↔ ∃ v ∈ Submodule.span Ω (Set.range f), j v = w := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨∑ i, σ.symm (a i) • f i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    exact sumIdentity_197 σ j hj a f
  · rintro ⟨v, hvImpl, rfl⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hvImpl
    refine ⟨fun i => σ (a i), ?_⟩
    have h := sumIdentity_197 σ j hj (fun i => σ (a i)) f
    simp only [AlgEquiv.symm_apply_apply] at h
    exact h.symm

theorem submoduleIdentity_135 (hj : ∀ (c : Ω) v, j (c • v) = σ c • j v) {s : ℕ} {f : Fin s → V} {e : Fin r → V}
    (h : Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e)) :
    Submodule.span Ω (Set.range (j ∘ f)) = Submodule.span Ω (Set.range (j ∘ e)) := by
  ext w
  rw [submoduleIff_68 σ j hj, submoduleIff_68 σ j hj, h]

theorem submoduleIff_16 (hj : ∀ (c : Ω) v, j (c • v) = σ c • j v) (e : Fin r → V) (v : V) :
    v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  rw [submoduleIff_68 σ j hj]
  constructor
  · exact fun h => ⟨v, h, rfl⟩
  · rintro ⟨w, hw, hwv⟩
    rwa [j.injective hwv] at hw

theorem linearIndependentInProof_6 (hj : ∀ (c : Ω) v, j (c • v) = σ c • j v) {e : Fin r → V}
    (he : LinearIndependent Ω e) : LinearIndependent Ω (j ∘ e) := by
  rw [Fintype.linearIndependent_iff] at he ⊢
  intro g hg i
  have h0 : ∑ k, σ.symm (g k) • e k = 0 := by
    apply j.injective
    rw [sumIdentity_197 σ j hj, map_zero]
    exact hg
  simpa using he (fun k => σ.symm (g k)) h0 i

theorem compApplySumIdentity (hj : ∀ (c : Ω) v, j (c • v) = σ c • j v) {b b' : Valuation Ω ℝ≥0}
    (hb : ∀ x, b' x = b (σ x)) {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} (hν : ∀ v, ν' (j v) = ν v)
    {f : Fin r → V} (h : UnivSupCondition b' ν f) : UnivSupCondition b ν' (j ∘ f) := by
  intro a
  simp only [Function.comp_apply]
  rw [← sumIdentity_197 σ j hj, hν, h]
  simp [hb]

theorem integralIdentityIdentity_33 (hj : ∀ (c : Ω) v, j (c • v) = σ c • j v) {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    (hν : ∀ v, ν' (j v) = ν v) (f : Fin r → V) : integralIdentity Ω ν' (j ∘ f) = integralIdentity Ω ν f := by
  have hsurj : Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin r) (σ : Ω →+* Ω)) := by
    intro g
    refine ⟨Matrix.SpecialLinearGroup.map (σ.symm : Ω →+* Ω) g, ?_⟩
    ext i k
    simp [Matrix.SpecialLinearGroup.map_apply_coe]
  unfold integralIdentity
  rw [← hsurj.iInf_comp]
  refine iInf_congr fun g => Finset.prod_congr rfl fun i _ => ?_
  have h := sumIdentity_197 σ j hj (fun k => σ ((g : Matrix (Fin r) (Fin r) Ω) i k)) f
  simp only [AlgEquiv.symm_apply_apply] at h
  rw [← hν]
  simp only [Function.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, RingHom.coe_coe]
  rw [← h]

theorem bMembership_8 (B : IntermediateField K Ω) [Normal K B] {x : Ω} (hx : x ∈ B) : σ x ∈ B := by
  have h := AlgEquiv.restrictNormal_commutes σ B ⟨x, hx⟩
  have hx' : algebraMap B Ω ⟨x, hx⟩ = x := rfl
  rw [hx'] at h
  rw [← h]
  exact (σ.restrictNormal B ⟨x, hx⟩).2

def idealGal_2 (A B : IntermediateField K Ω) (γ : Ω ≃ₐ[B] Ω) (h : ∀ x ∈ A, σ x ∈ B) : Ω ≃ₐ[A] Ω :=
  AlgEquiv.ofRingEquiv (f := (σ.toRingEquiv.trans γ.toRingEquiv).trans σ.symm.toRingEquiv) fun x => by
    have hc := γ.commutes ⟨σ x, h x x.2⟩
    change σ.symm (γ (σ x)) = x
    change γ (σ x) = σ x at hc
    rw [hc, AlgEquiv.symm_apply_apply]

theorem idealGalIdentity (A B : IntermediateField K Ω) (γ : Ω ≃ₐ[B] Ω) (h : ∀ x ∈ A, σ x ∈ B) (x : Ω) :
    idealGal_2 σ A B γ h x = σ.symm (γ (σ x)) := rfl

end Arithmetic.FunctionFieldCurves.Pair.NormalLogNeZeroOfPosOfNeOneTheory
