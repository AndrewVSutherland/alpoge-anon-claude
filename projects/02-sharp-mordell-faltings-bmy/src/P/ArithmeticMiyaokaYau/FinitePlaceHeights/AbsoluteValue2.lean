import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open NumberField IsDedekindDomain DynamicalSetting

namespace ArithmeticCondition_88

def absoluteValueInProof_8 (σ : AlgebraicClosureCarrier →+* ℂ) : AbsoluteValue AlgebraicClosureCarrier ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

lemma embeddingIdentity_6 {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (w : InfinitePlace E) :
    ∃ σ : AlgebraicClosureCarrier →+* ℂ, ∀ a : E, σ (up a) = w.embedding a := by
  let _ : Algebra E ℂ := w.embedding.toAlgebra
  have : Algebra.IsAlgebraic E AlgebraicClosureCarrier := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := AlgebraicClosureCarrier)
  refine ⟨(IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[E] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[E] ℂ).commutes a

lemma isNonarchimedeanIdentity_7 {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (w : FinitePlace E) :
    ∃ f : AbsoluteValue AlgebraicClosureCarrier ℝ, (∀ a : E, f (up a) = w a) ∧ IsNonarchimedean f := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  let _ : NontriviallyNormedField (w.maximalIdeal.adicCompletion E) :=
    NontriviallyNormedField.ofNormNeOne ⟨FinitePlace.embedding w.maximalIdeal (algebraMap _ E x), by
      simpa using hx0, ((FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) x).2 hx).ne⟩
  let L := AlgebraicClosure (w.maximalIdeal.adicCompletion E)
  let _ : Algebra E L := ((algebraMap (w.maximalIdeal.adicCompletion E) L).comp
    (FinitePlace.embedding w.maximalIdeal)).toAlgebra
  have : Algebra.IsAlgebraic E AlgebraicClosureCarrier := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := AlgebraicClosureCarrier)
  let ψ : AlgebraicClosureCarrier →ₐ[E] L := IsAlgClosed.lift
  let N := spectralMulAlgNorm (w.maximalIdeal.adicCompletion E) L
  let f : AbsoluteValue AlgebraicClosureCarrier ℝ :=
    { toFun := fun y => N (ψ y)
      map_mul' := fun y z => by simp [map_mul]
      nonneg' := fun y => apply_nonneg N _
      eq_zero' := fun y => by simp
      add_le' := fun y z => by simpa [map_add] using map_add_le_add N (ψ y) (ψ z) }
  refine ⟨f, fun a => ?_, fun y z => ?_⟩
  · change N (ψ (algebraMap E AlgebraicClosureCarrier a)) = w a
    rw [ψ.commutes a, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, spectralMulAlgNorm_def,
      spectralNorm_extends, FinitePlace.norm_embedding_eq]
  · change N (ψ (y + z)) ≤ max (N (ψ y)) (N (ψ z))
    rw [map_add]
    exact isNonarchimedean_spectralNorm (ψ y) (ψ z)

end ArithmeticCondition_88

open ArithmeticCondition_88 in
theorem infinitePlaceEmbeddingIdentity : ArithmeticCondition_88 := by
  intro E _ _ _
  choose σ hσ using fun w : InfinitePlace E => embeddingIdentity_6 w
  choose f hf hn using fun w : FinitePlace E => isNonarchimedeanIdentity_7 w
  refine ⟨⟨fun w => absoluteValueInProof_8 (σ w), f, fun w a => ?_, hf⟩, ⟨fun w => ⟨σ w, fun a => rfl⟩, hn⟩⟩
  change ‖σ w (up a)‖ = w a
  rw [hσ, InfinitePlace.norm_embedding_eq]

end Arithmetic.Parshin.PluricanonicalDegree
