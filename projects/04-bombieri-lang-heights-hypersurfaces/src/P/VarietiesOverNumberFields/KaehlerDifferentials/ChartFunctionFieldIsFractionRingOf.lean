module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField SchemeToBaseSpecToBaseData

variable {k : Type} [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)

private theorem algebraMapIdentity_158 (θ : 𝓞 k) :
    V.isHomogeneousEqEval_2 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [isHomogeneousEqEval_2, isLtAlgebraMap, div_self (V.coordNeZero 0)]

private theorem isLtCoord (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.isHomogeneousEqEval_2 θ ⟨2 * i.val, by have := i.isLt; omega⟩ = V.coord i / V.coord 0 := by
  have h₁ : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = i :=
    Fin.ext (by simp)
  have h₂ : 2 * i.val % 2 = 0 := by omega
  simp only [isHomogeneousEqEval_2, isLtAlgebraMap, h₁, h₂, pow_zero, mul_one]

private theorem algebraMapMemIntermediateField_3 (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (c : k) :
    algebraMap k V.K c ∈ IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) := by
  let f : k →ₐ[ℚ] V.K := (algebraMap k V.K).toRatAlgHom
  have hθ : f (θ : k) ∈ IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) := by
    have : f (θ : k) = V.isHomogeneousEqEval_2 θ ⟨1, by omega⟩ := (algebraMapIdentity_158 V θ).symm
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hc : f c ∈ (IntermediateField.adjoin ℚ {(θ : k)}).map f := by
    refine ⟨c, ?_, rfl⟩
    rw [hgen]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
  exact IntermediateField.adjoin_simple_le_iff.mpr hθ hc

private theorem zMemIntermediateField_2 (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (b : Fin (V.M + 1)) {z : V.K}
    (hz : z ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) :
    z ∈ IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) := by
  set L := IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ))
  have hmem : ∀ i : Fin (V.M + 1), V.coord i / V.coord 0 ∈ L := fun i => by
    rw [← isLtCoord V θ i]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    beta_reduce
    have h : V.coord i / V.coord b = (V.coord i / V.coord 0) / (V.coord b / V.coord 0) := by
      rw [div_div_div_cancel_right₀ (V.coordNeZero 0)]
    rw [h]
    exact L.div_mem (hmem i) (hmem b)
  | algebraMap c => exact algebraMapMemIntermediateField_3 V θ hgen c
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

omit [NumberField k] in
private theorem germToFunctionFieldMemAdjoin (b : Fin (V.M + 1))
    [Nonempty (V.chartImpl b).1] (s : Γ(V.X, (V.chartImpl b).1)) :
    V.X.germToFunctionField (V.chartImpl b).1 s ∈
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b) := by
  rw [← V.hChartIff b]
  intro x hx
  exact ⟨V.X.presheaf.germ (V.chartImpl b).1 x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField V.X hx s⟩

theorem chartFunctionFieldIsFractionRingOf : NumberFieldIntermediateField_21 := by
  intro k _ _ V θ _ hgen
  obtain ⟨b, hb⟩ := V.hChartMembership (Nonempty.some inferInstance)
  have : Nonempty (V.chartImpl b).1 := ⟨⟨_, hb⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X (V.chartImpl b).1 (V.chartImpl b).2
  have hsecImpl : ∀ s : Γ(V.X, (V.chartImpl b).1),
      algebraMap Γ(V.X, (V.chartImpl b).1) V.K s ∈
        IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) := fun s =>
    zMemIntermediateField_2 V θ hgen b (germToFunctionFieldMemAdjoin V b s)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V.X, (V.chartImpl b).1)) y
  show IsLocalization.mk' V.K a s ∈ _
  rw [IsFractionRing.mk'_eq_div]
  exact IntermediateField.div_mem _ (hsecImpl a) (hsecImpl s)

end Arithmetic.V.SchemeSetting
