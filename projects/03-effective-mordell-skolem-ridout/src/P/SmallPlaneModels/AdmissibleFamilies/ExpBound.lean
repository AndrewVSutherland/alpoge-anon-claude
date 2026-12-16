module
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.PivotEqMul
public import P.SmallPlaneModels.AdmissibleFamilies.OriginValueCondition
public import P.SmallPlaneModels.AdmissibleFamilies.AdjointNormLeExp
import all P.SmallPlaneModels.AdmissibleFamilies.PivotEqMul

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type} {V : LamLogCardBoundAdmissibleData hT s d Ω}
  {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (InfiniteGoodLinesPivotData s)} {o : Ω}
  {h : PivotHeightOneSpectrumInfiniteData V pivot A c δ o} {D : BaseClassesClassesData s Λ (V.X o).F}

theorem PivotHeightOneSpectrumInfiniteData.DenMinpolyCondition.expBound_156 (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hc : c ≤ b) (hD : h.DenMinpolyCondition D)
    {v : InfinitePlace (V.X o).F} (hvImpl : h.infinitePlaceInProof_4 v ∈ Λ) :
    ∀ z ∈ D.cardLeN (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) ⟨_, hvImpl⟩, v z ≤ Real.exp ((jump^[5] G b : ℕ) * (V.X o).size) := by
  set K := max s.rangeLagrangeLog 2
  have hK : 2 ≤ K := le_max_right _ _
  have hRangeLagrangeLog : rangeLagrange s.logInProof_14 * 2 ^ (s.σ.irredInProof * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.irredInProof * s.β.d + Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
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
  have key : ∀ z ∈ D.cardLeN (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) ⟨_, hvImpl⟩, v z ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    intro z hz
    rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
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
  have hb : (max c 0 + K + 2 : ℝ) ≤ (G^[42] b : ℕ) := by
    have h0 : max c 0 ≤ (G^[40] b : ℕ) := hG.rLePow (i := 0) (max_le hc (Nat.cast_nonneg _)) (by omega)
    have h1 : K ≤ (G^[40] b : ℕ) := max_le (hs.powBoundInProof_474 (i := 0) hG) (hG.powBoundInProof_249 (hG.subalgebraBound (i := 38) (by norm_num)))
    have h2 : (2 : ℝ) ≤ (G^[41] b : ℕ) := hG.powBoundInProof_249 (hG.subalgebraBound (i := 39) (by norm_num))
    exact hG.addLePow_32 (hG.addLePow_32 h0 h1) h2
  have hj : (G^[42] b : ℝ) ≤ (jump^[5] G b : ℕ) :=
    Nat.cast_le.2 (hG.xLeEffectiveForm_2 (k := 1) (hG.xLeEffectiveForm (n := 42) (by norm_num) le_rfl) (by norm_num))
  exact fun z hz => (key z hz).trans (Real.exp_le_exp.2 (by nlinarith))

end Arithmetic.CurveReduction
