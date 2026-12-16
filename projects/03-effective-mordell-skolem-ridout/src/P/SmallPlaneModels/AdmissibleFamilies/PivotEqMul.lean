module
public import P.SmallPlaneModels.AdmissibleFamilies.MulIdentity

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type} {V : LamLogCardBoundAdmissibleData hT s d Ω} {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (InfiniteGoodLinesPivotData s)}

private theorem oneBound_164 {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {q : ℕ}
    (hq : 0 < q) : v ((q : F)⁻¹) ≤ 1 := by
  have hvImpl : v (q : F) = q := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [map_inv₀, hvImpl]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)

theorem PivotHeightOneSpectrumInfiniteData.DenMinpolyCondition.pivotIdentity {o : Ω} {h : PivotHeightOneSpectrumInfiniteData V pivot A c δ o} {D : BaseClassesClassesData s Λ (V.X o).F}
    (hD : h.DenMinpolyCondition D) {l : HeightOneSpectrum (𝓞 (V.X o).F)} (hl : h.heightOneSpectrum_8 l ∈ Λ) :
    (∀ z ∈ D.cardLeN (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) ⟨_, hl⟩, FinitePlace.mk l z ≤ 1) ∧
      D.finInf (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) ⟨_, hl⟩ = (h.U : (V.X o).F)⁻¹ := by
  have hfin := h.pivotInProof_2 l
  have he : (h.heightOneSpectrum_8 l).kindInProof = 0 := by simp [InfiniteGoodLinesPivotData.kindInProof, hfin.finite]
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show FinitePlace.mk l (D.base.computableGt_4 ^ (h.heightOneSpectrum_8 l).kindInProof) ≤ 1
        rw [he, pow_zero, map_one]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hD.table _ η).finitePlaceLeOne (fun c => hfin.mem η hη c) z hz
    · rw [hD.θ]
      show FinitePlace.mk l (if (h.heightOneSpectrum_8 l).infinite then _ else 1) ≤ 1
      rw [hfin.finite]
      exact (map_one _).le
    · obtain ⟨N, hN, algebraicNumbersInr⟩ := hfin.inverse
      rw [hD.M ⟨_, hl⟩ N hN j, finitePlaceIffValuation]
      show l.valuation _ (h.U * (h.q : (V.X o).F) ^ (8 * (h.heightOneSpectrum_8 l).kindInProof) * _ * N pivot j) ≤ 1
      rw [he, mul_zero, pow_zero, mul_one]
      exact algebraicNumbersInr j
  · show D.base.hSizeLeN * D.base.computableGt_4 ^ (h.heightOneSpectrum_8 l).kindInProof = _
    rw [he, pow_zero, mul_one, hD.hSizeLeN]

theorem PivotHeightOneSpectrumInfiniteData.pivotEqMul (s : BasisBranchData) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ {hT : LogConditionLeafData} {d : ℕ} {Ω : Type} {V : LamLogCardBoundAdmissibleData hT s d Ω} {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ}
      {δ : ℝ} {Λ : Set (InfiniteGoodLinesPivotData s)} {o : Ω} {h : PivotHeightOneSpectrumInfiniteData V pivot A c δ o} {D : BaseClassesClassesData s Λ (V.X o).F},
      h.DenMinpolyCondition D → ∀ {v : InfinitePlace (V.X o).F} (hvImpl : h.infinitePlaceInProof_4 v ∈ Λ),
        (∀ z ∈ D.cardLeN (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) ⟨_, hvImpl⟩, v z ≤ Real.exp (c' * (V.X o).size)) ∧
          D.finInf (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) ⟨_, hvImpl⟩ = ((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : (V.X o).F) := by
  obtain ⟨K, hK, hRangeLagrangeLog⟩ : ∃ K : ℝ, 2 ≤ K ∧ rangeLagrange s.logInProof_14 * 2 ^ (s.σ.irredInProof * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.irredInProof * s.β.d + Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  refine ⟨max c 0 + K + 2, by linarith [le_max_right c 0], ?_⟩
  intro hT d Ω V pivot A δ Λ o h D hD v hvImpl
  have hinf := h.infinitePlaceInProof_5 v
  have he : (h.infinitePlaceInProof_4 v).kindInProof = 1 := by simp [InfiniteGoodLinesPivotData.kindInProof, hinf.infinite]
  have heightLeFinrank := (V.X o).oneLeMax
  have hExpEqBy_8 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) heightLeFinrank
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have hExpEqBy_63 : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).bijectiveKer i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.computableGt_4 ^ (h.infinitePlaceInProof_4 v).kindInProof) ≤ _
        rw [he, pow_one, hD.computableGt_4]
        linarith [oneBound_164 v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, hvImpl⟩ η).rangeLagrangeBound (B := s.logInProof_14)
          (D := (8 * s.σ.irredInProof + 2) * s.irredInProof_3)
          (fun c => ((V.C o).fieldIdentity_4 hf η c).smul _) ((V.C o).fieldIdentityLeMul η)
          s.mulLeLog_3.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.infinitePlaceInProof_4 v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.powBoundInProof_114 v a]
    · obtain ⟨N, hN, algebraicNumbersInr⟩ := hinf.inverse
      rw [hD.M ⟨_, hvImpl⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.infinitePlaceInProof_4 v).kindInProof) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (algebraicNumbersInr j).trans hExpEqBy_63
  · show D.base.hSizeLeN * D.base.computableGt_4 ^ (h.infinitePlaceInProof_4 v).kindInProof = _
    rw [he, pow_one, hD.hSizeLeN, hD.computableGt_4]
    push_cast
    rw [mul_inv]

end Arithmetic.CurveReduction
