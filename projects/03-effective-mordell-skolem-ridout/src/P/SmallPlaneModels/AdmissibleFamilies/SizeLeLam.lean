module
public import P.SmallPlaneModels.BranchClasses.LogDiscrLeSubring
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsOfFiniteMvPolynomial
public import P.SmallPlaneModels.AdmissibleFamilies.PivotNonneg
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsValuePivot
public import P.SmallPlaneModels.AdmissibleFamilies.PivotEqMul

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

theorem PivotHeightOneSpectrumInfiniteData.sizeLeMul (overInProof_24 : IdealMvPolynomialCondition_17) (hs : s.LinearIndependentCondition) {V : LamLogCardBoundAdmissibleData hT s d Ω}
    {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ} {c δ : ℝ} (hδ : 0 < δ) {Λ : Set (InfiniteGoodLinesPivotData s)}
    (h : ∀ o, PivotHeightOneSpectrumInfiniteData V pivot A c δ o) (hΛ : ∀ o, (h o).onePointInfinite = Λ) :
    ∃ ρ > (0 : ℝ), ∀ o, ¬(V.X o).size ≤ ρ * V.J o := by
  obtain ⟨D, hD⟩ := PivotHeightOneSpectrumInfiniteData.existsValuePivot hs h hΛ
  obtain ⟨c', hValueNonneg_36, hc'⟩ := PivotHeightOneSpectrumInfiniteData.pivotEqMul s c
  obtain ⟨ρ₀, hOneBound_25, hρ⟩ := BaseClassesClassesData.logDiscrLeSubring overInProof_24 (fun o => (V.X o).finrank_eq) V.logBound_2
    (InfiniteGoodLinesPivotData.cNePolynomial Λ A pivot) D (fun o => (hD o).1) (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  refine ⟨min ρ₀ (ρ₀ / c'), lt_min hOneBound_25 (div_pos hOneBound_25 hValueNonneg_36), fun o hsize => ?_⟩
  have hJImpl := V.logBound_2 o
  have hQuotIdentity : ∀ l, (h o).heightOneSpectrum_8 l ∈ Λ := fun l => hΛ o ▸ Or.inl ⟨l, rfl⟩
  have hmemI : ∀ v, (h o).infinitePlaceInProof_4 v ∈ Λ := fun v => hΛ o ▸ Or.inr ⟨v, rfl⟩
  have hSizeIdentity_18 : (V.X o).size ≤ ρ₀ * V.J o :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hSizeEqBy : c' * (V.X o).size ≤ ρ₀ * V.J o := by
    have := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg_36] at this
    linarith
  have hlt := hρ o (fun v => ⟨_, hmemI v⟩) (fun w => ⟨_, hQuotIdentity w.maximalIdeal⟩)
    ((BaseRedAlgebraMapOnFunData.arithmeticLeSize _).trans hSizeIdentity_18)
    (fun w z hz => by
      have := ((hD o).2.pivotIdentity (hQuotIdentity w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => ((hc' (hD o).2 (hmemI v)).1 z hz).trans (Real.exp_le_exp.2 hSizeEqBy))
  have hU := (h o).hUPos
  have hq := (h o).q_pos
  rw [finrankIdentity_18 hU (r := (((h o).U * (h o).q : ℕ) : ℚ)⁻¹) (by positivity)
    (fun w => ((hD o).2.pivotIdentity (hQuotIdentity w.maximalIdeal)).2)
    (fun v => (hc' (hD o).2 (hmemI v)).2)] at hlt
  have differentiableOnEqExp : Real.log (((((h o).U * (h o).q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) + Real.log (h o).U = -Real.log (h o).q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [differentiableOnEqExp] at hlt
  have hd : (1 : ℝ) ≤ finrank ℚ (V.X o).F := by exact_mod_cast Module.finrank_pos
  have hq' := (h o).hMulLeLog_2
  have hlq : 0 ≤ Real.log (h o).q := le_trans (by positivity) hq'
  nlinarith [mul_le_mul_of_nonneg_right hd hlq]

private def PivotHeightOneSpectrumInfiniteData.restrictImpl {V : LamLogCardBoundAdmissibleData hT s d Ω} {pivot : Fin (branchInProof s.σ.g 4)} {A : ℕ}
    {c δ : ℝ} {p : Ω → Prop} {o : Subtype p} (h : PivotHeightOneSpectrumInfiniteData V pivot A c δ o.1) :
    PivotHeightOneSpectrumInfiniteData (V.comapSubmodule Subtype.val) pivot A c δ o where
  q := h.q
  U := h.U
  t := h.t
  heightOneSpectrum_8 := h.heightOneSpectrum_8
  infinitePlaceInProof_4 := h.infinitePlaceInProof_4
  q_pos := h.q_pos
  hUPos := h.hUPos
  singleNeZero := h.singleNeZero
  logBound_14 := h.logBound_14
  logLeB := h.logLeB
  hMulBound_12 := h.hMulBound_12
  hMulLeLog_2 := h.hMulLeLog_2
  powBoundInProof_114 := h.powBoundInProof_114
  pivotInProof_2 := h.pivotInProof_2
  infinitePlaceInProof_5 := h.infinitePlaceInProof_5

theorem LamLogCardBoundAdmissibleData.sizeLeLam (overInProof_24 : IdealMvPolynomialCondition_17) (hs : s.LinearIndependentCondition) (V : LamLogCardBoundAdmissibleData hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (δ * V.J o) := by
  classical
  obtain ⟨A, c, -, hch⟩ := V.pivotNonneg hδ
  obtain ⟨ρ, hρ, hP⟩ := existsOfFiniteMvPolynomial (S := Fin (branchInProof s.σ.g 4) × Set (InfiniteGoodLinesPivotData s)) id
    (P := fun ρ pl => ∀ o : {o : Ω // ∃ h : PivotHeightOneSpectrumInfiniteData V pl.1 A c δ o, h.onePointInfinite = pl.2},
      ¬(V.X o.1).size ≤ ρ * V.J o.1)
    (fun ρ ρ' pl _ hLe_82 hP o hle => hP o
      (hle.trans (mul_le_mul_of_nonneg_right hLe_82 (by linarith [V.logBound_2 o.1]))))
    (fun pl => by
      obtain ⟨ρ, hρ, hP⟩ := PivotHeightOneSpectrumInfiniteData.sizeLeMul overInProof_24 hs (V := V.comapSubmodule Subtype.val) hδ
        (Λ := pl.2)
        (fun (o : {o : Ω // ∃ h : PivotHeightOneSpectrumInfiniteData V pl.1 A c δ o, h.onePointInfinite = pl.2}) =>
          PivotHeightOneSpectrumInfiniteData.restrictImpl (Classical.choose o.2))
        (fun o => Classical.choose_spec o.2)
      exact ⟨ρ, hρ, fun inrAevalIff hplImpl => by obtain rfl : inrAevalIff = pl := hplImpl; exact hP⟩)
  refine ⟨ρ, hρ, fun o hsize a => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ := Finite.exists_max fun b => V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, b⟩
  obtain ⟨hc⟩ := hch o pivot hmax (hlt.le.trans (hmax a))
  exact hP (pivot, hc.onePointInfinite) ⟨o, hc, rfl⟩ hsize

end Arithmetic.CurveReduction
