module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

namespace Arithmetic.AbelianHeights.RelativeForm
open _root_.Arithmetic.AbelianHeights.Neron _root_.Arithmetic.AbelianHeights.Dual _root_.Arithmetic.AbelianHeights.SmoothPlaces NumberField Module

namespace MapLinearDependentSpanRangeTheory

theorem finrankEqG_2 {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (hB : CharZeroMatrixCondition) {T : Fin g → F} (hT : BijectiveOfRealCondition L T) : finrank F Ω[F⁄L] = g := by
  obtain ⟨-, hind, hbas⟩ := hB L F g T
  obtain ⟨-, -, D, hD⟩ := hbas hT
  have hli : LinearIndependent F fun j => KaehlerDifferential.D L F (T j) := by
    by_contra h
    apply hind.1 hT.1
    rw [natDegreeIdentity, (exteriorPower.ιMulti F g).map_linearDependent _ h, smul_zero]
  have hspImpl : ⊤ ≤ Submodule.span F (Set.range fun j => KaehlerDifferential.D L F (T j)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [hD f]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli hspImpl), Fintype.card_fin]

end MapLinearDependentSpanRangeTheory

public theorem hformFunctionFieldMap :
    DualDualConditionExpansionData → AddSubmonoidEuclideanSpaceCondition → PrimeCharPCondition → DimFunctionFieldCondition → TopFormModelCoeffCondition_4 → SubmonoidConditionCondition_4 := by
  intro k hI hD hZImpl hL c hc K _ A S hS m hm H hH
  have hform : m.algebraMapCoeff K A.functionField =
      natDegreeIdentity K (m.coeff : A.functionField) fun j => (m.coord j : _) := rfl
  have hx := ((k.dualInProof_8 K A.functionField A.dim).1 m).1
  have hrank : finrank A.functionField Ω[A.functionField⁄K] = A.dim :=
    MapLinearDependentSpanRangeTheory.finrankEqG_2 k.dualInProof_6 hx
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  suffices h : DegreeBelowInProof m (smoothMultipliers K (𝓞 K) (m.algebraMapCoeff K A.functionField)) (H +
      ((A.dim * ((c A.dim (finrank ℚ K) + 7) * c A.dim (finrank ℚ K)) : ℕ) : ℝ) *
        (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)) by
    refine ⟨h, fun 𝒩 hN => ?_⟩
    rwa [k.ackGt K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim hrank]
  by_cases h0 : A.dim = 0
  · obtain ⟨ψ, hclImpl, hcov, hB⟩ := hZImpl K A m hm h0
    refine hL K A.functionField AlgebraicClosureCarrier (algebraMap K AlgebraicClosureCarrier) ψ hclImpl A.dim m 1 H _ one_ne_zero hcov
      (fun c hc s => by simpa using hB c hc s) hH (by simp [h0])
  obtain ⟨_, L, _, W, ι, _, _, G, δ, n, ⟨𝒞⟩, hcard, differentiableOnEqExp⟩ := hc K A S hS h0
  obtain ⟨F, _, _, ψ, hclImpl, hcov, htrImpl⟩ := hI K A m hm h0
  have hdesc := fun s =>
    hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.functionField) _ F ψ s hclImpl hx htrImpl
  have algebraMapInProof_150 : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine hL K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hclImpl A.dim m
    (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _
    (pow_ne_zero _ (mul_ne_zero algebraMapInProof_150 (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by simpa [hform, Function.comp_def] using hdesc s c (hform ▸ hc)) hH ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 𝒞.ne
  have hd : ((discr L).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 algebraMapInProof_150
  have ha := (le_max_left _ _).trans differentiableOnEqExp
  have hb := (le_max_right _ _).trans differentiableOnEqExp
  have hk : ((Fintype.card ι * δ + 6 : ℕ) : ℝ) ≤ c A.dim (finrank ℚ K) + 6 := by
    exact_mod_cast Nat.add_le_add_right hcard 6
  have h1 := mul_le_mul hk ha (Real.log_natCast_nonneg n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul hd (pow_ne_zero _ hn),
    Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  have key := mul_le_mul_of_nonneg_left (add_le_add hb h1) (Nat.cast_nonneg (α := ℝ) A.dim)
  push_cast at key ⊢
  linear_combination key

end Arithmetic.AbelianHeights.RelativeForm
