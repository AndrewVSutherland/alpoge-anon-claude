module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.RationalPointApproximation.FamilyOperations.DDist
public import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

private theorem yIdentity_65 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

private theorem famSmul_5 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e : ℝ}
    (h : FamilyOperations.CondSuccCondition y y' e) (c : ℝ≥0) : FamilyOperations.CondSuccCondition (FamImpl.smul c y) (FamImpl.smul c y') (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

private theorem distDistBound_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {y y' : FamImpl w Γ} {e : ℝ}
    (h : FamilyOperations.CondSuccCondition y y' e) (c : ℝ≥0) (φ : Γ → Θ) : FamilyOperations.CondSuccCondition (FamilyOperations.distDistBound c φ y) (FamilyOperations.distDistBound c φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ c • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o))
    (y'.Y X ⊞₂ c • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ≤ e
  refine (RadialMetricAction.distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

private theorem famIdentity_26 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {ρ : ℝ≥0} (hρ : ρ ≠ 0)
    (y : Fin k → FamImpl w Γ) :
    FamilyOperations.aevalEqAlgebraMap hν pt t R (fun v => FamImpl.smul ρ (y v)) = FamImpl.smul ρ (FamilyOperations.aevalEqAlgebraMap hν pt (t * ρ) R y) := by
  apply yIdentity_65
  funext X
  have hd : FamilyOperations.supportMonomialData_2 hν t R (fun v => FamImpl.smul ρ (y v)) X = FamilyOperations.supportMonomialData_2 hν (t * ρ) R y X := by
    simp only [FamilyOperations.supportMonomialData_2, FamImpl.smul, smul_smul]
  show ((k : ℝ≥0) * t)⁻¹ • ((FamilyOperations.supportMonomialData_2 hν t R (fun v => FamImpl.smul ρ (y v)) X).saturatedFiltration.fiber
      ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment
    = ρ • (((k : ℝ≥0) * (t * ρ))⁻¹ • ((FamilyOperations.supportMonomialData_2 hν (t * ρ) R y X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment)
  rw [hd, smul_smul]
  congr 1
  rw [show (k : ℝ≥0) * (t * ρ) = ρ * ((k : ℝ≥0) * t) by ring, mul_inv ρ, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

theorem mulLeCoeffCondition : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (R : ℕ), 1 ≤ ϖ → (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (z : SpecAlgebraicClosureCarrier → FamImpl w Γ) (ρ : ℝ≥0) (δ : ℝ),
      (∀ v, Le act (z v) (FamImpl.filterLocal ρ) δ) → 0 ≤ δ → sc.T ≤ ϖ →
      ∀ o : ℝ, 0 ≤ o → o * sc.T ≤ 1 →
      (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (z v)) (R / ϖ) o) →
      (∃ R₀ : ℕ, ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (FamImpl.filterLocal (w := w) (Γ := Δ) ρ)) (R₀ / ϖ) o) →
      Le act (FamilyOperations.univCard (5 * ρ) (famInProof_3 ϖ R z)) (FamImpl.filterLocal (5 * ρ)) (C * δ + ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨12, 1, ?_⟩
  intro w sc g hMaxEqBy_2 Θ hΘ hPowBound_3 ϖ R hOneStrictBound_5 realInProof_107 realInProof_110 Γ Δ _ _ act z ρ δ hz hδ hLe_57 o ho hOLePow hLogLeR_2 hSubMemIdeal
  obtain ⟨R₀, hF⟩ := hSubMemIdeal
  have hValueNeZero_16 : (0 : ℝ≥0) < ϖ := lt_of_lt_of_le one_pos hOneStrictBound_5
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  have h1 : ∀ i : Fin 3, Le act (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i)))
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (FamImpl.filterLocal (w := w) (Γ := Δ) ρ)) (4 * δ) := by
    intro i
    refine FamilyOperations.actInProof (FamilyOperations.actSmul (hz (artinLSeriesFilter_2 i)) (padicIntDistinct (artinLSeriesFilter_2 i))) ?_
    have : (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) ≤ 4 := by
      cases h : artinLSeriesFilter_2 i <;> simp [padicIntDistinct]
      norm_num
    nlinarith
  have h2 := FamilyOperations.actInProof_7 injectiveInProof_2 (pt := (1, 0)) ⟨by decide, fun v => by simp⟩ (by norm_num) hValueNeZero_16 (R := R) (R' := R₀) h1
    (fun i => hLogLeR_2 (artinLSeriesFilter_2 i)) (fun i => hF (artinLSeriesFilter_2 i))
  have h3 : Le act (famInProof_3 ϖ R z) (FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R₀
      fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (FamImpl.filterLocal (w := w) (Γ := Δ) ρ)))
      (3 * (4 * δ + 20 * o + 100 / ϖ)) := by
    rw [famInProof_3]
    convert FamilyOperations.actSmul h2 3 using 1
    push_cast
    ring
  have h4 : FamilyOperations.CondSuccCondition (FamImpl.smul 3 (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R₀
      fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (FamImpl.filterLocal (w := w) (Γ := Δ) ρ)))
      (FamImpl.filterLocal (w := w) (Γ := Δ) (10 * ρ)) (400 * o + 4000 / ϖ) := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have ez : (fun i : Fin 3 => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (FamImpl.filterLocal (w := w) (Γ := Δ) 0))
          = fun _ => (FamilyOperations.aevalIff : FamImpl w Δ) := by
        funext i
        apply yIdentity_65
        funext X
        show padicIntDistinct (artinLSeriesFilter_2 i) • (0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X = (0 : w.A.M.F)
        rw [RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_10]
      have epImpl : FamImpl.filterLocal (w := w) (Γ := Δ) (10 * 0) = FamImpl.smul 3 (FamilyOperations.aevalIff : FamImpl w Δ) := by
        apply yIdentity_65
        funext X
        show (10 * 0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X = (3 : ℝ≥0) • (0 : w.A.M.F)
        rw [mul_zero, RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_10]
      rw [ez, epImpl]
      have hz0Impl : FamilyOperations.CoeffCondition_3 (FamilyOperations.aevalIff : FamImpl w Δ) (R₀ / ϖ) o := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (artinLSeriesFilter_2 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o
        rw [RadialMetricAction.valueEqZero_3, dist_self]
        exact ho
      have hc := FamilyOperations.addGt_10 injectiveInProof_2 hptImpl (by norm_num) hValueNeZero_16 (R := R₀) (FamilyOperations.aevalIff : FamImpl w Δ) hz0Impl
      refine ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.existsEqAddOfLeIterateAddApplySubset (famSmul_5 hc 3) ?_
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e1 : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      rw [e1, e2]
      push_cast
      nlinarith
    · have kInProof : ρ ≠ 0 := hρ.ne'
      have hρr : (0 : ℝ) < ρ := hρ
      set n : Fin 3 → ℕ := ![4, 3, 3] with hn
      have el : (fun i : Fin 3 => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (FamImpl.filterLocal (w := w) (Γ := Δ) ρ))
          = fun i => FamImpl.smul ρ (FamilyOperations.distDistBound (n i : ℝ≥0) id (FamilyOperations.aevalIff : FamImpl w Δ)) := by
        funext i
        apply yIdentity_65
        funext X
        show padicIntDistinct (artinLSeriesFilter_2 i) • ρ • entropyFiltration w.A.toGaussianGeometry X
          = ρ • ((0 : w.A.M.F) ⊞₂ (n i : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => id (X o))
        rw [RadialMetricAction.xIdentity, smul_smul, smul_smul]
        congr 1
        fin_cases i <;> simp [n, padicIntDistinct, artinLSeriesFilter_2, mul_comm]
      rw [el, famIdentity_26 injectiveInProof_2 (1, 0) ϖ R₀ kInProof]
      have ht : (0 : ℝ≥0) < ϖ * ρ := mul_pos hValueNeZero_16 hρ
      have hToNNRealEqCoeToNNReal_9 : (0 : ℝ) < ϖ := hValueNeZero_16
      have hz : FamilyOperations.CoeffCondition_3 (FamilyOperations.aevalIff : FamImpl w Δ) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (artinLSeriesFilter_2 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o / ρ
        rw [RadialMetricAction.valueEqZero_3, dist_self]
        positivity
      have iooCarrier_4 : ∀ v, FamilyOperations.CoeffCondition_3 (FamilyOperations.distDistBound (n v : ℝ≥0) id (FamilyOperations.aevalIff : FamImpl w Δ))
          (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro v X hX
        obtain ⟨u, hu, hd⟩ := hF (artinLSeriesFilter_2 v) X hX
        have eyImpl : (FamilyOperations.distDistBound (n v : ℝ≥0) id (FamilyOperations.aevalIff : FamImpl w Δ)).Y X
            = ρ⁻¹ • (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 v)) (FamImpl.filterLocal (w := w) (Γ := Δ) ρ)).Y X := by
          have := congrArg (fun y : FamImpl w Δ => y.Y X) (congrFun el v)
          rw [this]
          show _ = ρ⁻¹ • ρ • _
          rw [smul_smul, inv_mul_cancel₀ kInProof, one_smul]
        refine ⟨ρ⁻¹ • u, ?_, ?_⟩
        · have := hu.smul ρ⁻¹
          convert this using 1
          push_cast
          field_simp
        · rw [eyImpl, RadialMetricAction.distIdentity]
          push_cast
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      have hF1Impl : FamilyOperations.CoeffCondition_3 (FamImpl.filterLocal (w := w) (Γ := Δ) 1) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, hd⟩ := hF (artinLSeriesFilter_2 0) X hX
        have eyImpl : (FamImpl.filterLocal (w := w) (Γ := Δ) 1).Y X
            = (4 * ρ)⁻¹ • (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 0)) (FamImpl.filterLocal (w := w) (Γ := Δ) ρ)).Y X := by
          show (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X = (4 * ρ)⁻¹ • padicIntDistinct (artinLSeriesFilter_2 0) • ρ • entropyFiltration w.A.toGaussianGeometry X
          rw [smul_smul, smul_smul]
          congr 1
          simp only [artinLSeriesFilter_2, padicIntDistinct, Matrix.cons_val_zero]
          field_simp
        refine ⟨(4 * ρ)⁻¹ • u, ?_, ?_⟩
        · refine (hu.smul (4 * ρ)⁻¹).mono ?_
          have h1 : (0 : ℝ) ≤ R₀ / ϖ := by positivity
          rw [show (R₀ : ℝ) / ((ϖ * ρ : ℝ≥0) : ℝ) = (ρ : ℝ)⁻¹ * (R₀ / ϖ) by push_cast; field_simp]
          refine mul_le_mul_of_nonneg_right ?_ h1
          push_cast
          rw [inv_le_inv₀ (by positivity) hρr]
          linarith
        · rw [eyImpl, RadialMetricAction.distIdentity]
          push_cast
          have : ((4 : ℝ) * ρ)⁻¹ * dist u _ ≤ ((4 : ℝ) * ρ)⁻¹ * o :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          refine this.trans ?_
          rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ ho
          rw [inv_le_inv₀ (by positivity) hρr]; linarith
      have hB := ShiftedCoefficientFamilies.subInProof_123 injectiveInProof_2 hptImpl (by norm_num) ht n (fun _ => (FamilyOperations.aevalIff : FamImpl w Δ))
        (fun _ => hz) iooCarrier_4 hF1Impl
      have hC := FamilyOperations.addGt_10 injectiveInProof_2 hptImpl (by norm_num) ht (R := R₀) (FamilyOperations.aevalIff : FamImpl w Δ) hz
      have hD := distDistBound_2 hC (((∑ v, n v : ℕ) : ℝ≥0) / 3) id
      have hE := ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.valuationStrictBound_3 hB hD
      have hG := famSmul_5 (famSmul_5 hE ρ) 3
      have etaleLam : FamImpl.smul 3 (FamImpl.smul ρ (FamilyOperations.distDistBound (((∑ v, n v : ℕ) : ℝ≥0) / 3) id (FamilyOperations.aevalIff : FamImpl w Δ)))
          = FamImpl.filterLocal (w := w) (Γ := Δ) (10 * ρ) := by
        apply yIdentity_65
        funext X
        show (3 : ℝ≥0) • ρ • ((0 : w.A.M.F) ⊞₂ (((∑ v, n v : ℕ) : ℝ≥0) / 3) • entropyFiltration w.A.toGaussianGeometry fun o => id (X o))
          = (10 * ρ) • entropyFiltration w.A.toGaussianGeometry X
        rw [RadialMetricAction.xIdentity, smul_smul, smul_smul]
        congr 1
        simp [n, Fin.sum_univ_three]
        ring
      rw [etaleLam] at hG
      refine ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.existsEqAddOfLeIterateAddApplySubset hG ?_
      have hs : (∑ v, (n v : ℝ)) = 10 := by
        simp [n, Fin.sum_univ_three]; norm_num
      rw [hs]
      have eeImpl : (ρ : ℝ) * (10 * (1 + 10) * (o / ρ) + 100 * (1 + 10) / ((ϖ : ℝ) * ρ)
          + (2 * (o / ρ) + 22 / ((ϖ : ℝ) * ρ))) = 112 * o + 1122 * (1 / ϖ) := by
        field_simp
        ring
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      push_cast
      rw [eeImpl, e2]
      nlinarith
  have h5 := FamilyOperations.actInProof_2 h3 h4
  have h6Impl := FamilyOperations.actUnivCard h5 (5 * ρ)
  have h7 : FamilyOperations.CondSuccCondition (FamilyOperations.univCard (5 * ρ) (FamImpl.filterLocal (w := w) (Γ := Δ) (10 * ρ)))
      (FamImpl.filterLocal (w := w) (Γ := Δ) (5 * ρ)) 0 := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have key := ArtinLSeries.Filter.FixBoxTheory.univCardSmul (FamImpl.filterLocal (w := w) (Γ := Δ) 0) 0
      have singleIdentity : FamImpl.filterLocal (w := w) (Γ := Δ) (10 * 0) =
          FamilyOperations.add (FamImpl.smul 0 (FamImpl.filterLocal (w := w) (Γ := Δ) 0)) (FamImpl.filterLocal 0) := by
        apply yIdentity_65
        funext X
        show (10 * 0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X = (0 : ℝ≥0) • (0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X ⊞₂ (0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X
        simp
      have evalIdentity : FamImpl.filterLocal (w := w) (Γ := Δ) (5 * 0) = FamImpl.smul 0 (FamImpl.filterLocal (w := w) (Γ := Δ) 0) := by
        apply yIdentity_65
        funext X
        show (5 * 0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X = (0 : ℝ≥0) • (0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X
        simp
      rw [singleIdentity, evalIdentity, mul_zero]
      exact key
    · have key := ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory.univCard_2 (w := w) (5 * ρ) (10 * ρ) (by positivity)
        (by rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact le_add_of_nonneg_left (by positivity))
        (FamilyOperations.aevalIff : FamImpl w Δ)
      have singleIdentity : FamImpl.filterLocal (w := w) (Γ := Δ) (10 * ρ) = FamilyOperations.distDistBound (10 * ρ) id (FamilyOperations.aevalIff : FamImpl w Δ) := by
        apply yIdentity_65
        funext X
        show (10 * ρ) • entropyFiltration w.A.toGaussianGeometry X = (0 : w.A.M.F) ⊞₂ (10 * ρ) • entropyFiltration w.A.toGaussianGeometry (fun o => id (X o))
        simp
      have evalIdentity : FamImpl.filterLocal (w := w) (Γ := Δ) (5 * ρ) = FamilyOperations.distDistBound (10 * ρ - 5 * ρ) id (FamilyOperations.aevalIff : FamImpl w Δ) := by
        apply yIdentity_65
        funext X
        show (5 * ρ) • entropyFiltration w.A.toGaussianGeometry X = (0 : w.A.M.F) ⊞₂ (10 * ρ - 5 * ρ) • entropyFiltration w.A.toGaussianGeometry (fun o => id (X o))
        rw [show (10 : ℝ≥0) * ρ - 5 * ρ = 5 * ρ by
          rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact add_tsub_cancel_right _ _]
        simp
      rw [singleIdentity, evalIdentity]
      exact key
  have h8Impl := FamilyOperations.actInProof_2 h6Impl h7
  refine FamilyOperations.actInProof h8Impl ?_
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hMaxEqBy_2.subfieldIdentity_2.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hsq : (9160 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have h8Impl : (9160 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
    have h9Impl : (10 : ℝ) ^ 8 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hT0Impl.le]
    exact h8Impl.trans (h9Impl.trans hT)
  have hpowImpl : sc.T ^ ((1 : ℝ) / 2) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5) + 1) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have key : 9160 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [div_le_iff₀ hT0Impl, ← Real.rpow_add_one hT0Impl.ne']
    linarith
  have hLeDivIffIdentity : o ≤ 1 / sc.T := by rw [le_div_iff₀ hT0Impl]; linarith
  have valuationAlgebraMap_7 : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le hT0Impl hLe_57
  have e1 : (9160 : ℝ) / sc.T = 9160 * (1 / sc.T) := by ring
  have e2 : (100 : ℝ) / ϖ = 100 * (1 / ϖ) := by ring
  have e3Impl : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
  rw [e2, e3Impl]
  rw [e1] at key
  push_cast
  linarith

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actFam_2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : FamImpl w Γ}
    {ρ ρ' : ℝ≥0} {δ : ℝ} (h : Le act ξ (FamImpl.filterLocal (Γ := Δ) ρ) δ) (hρ : ρ ≤ ρ') :
    Le act ξ (FamImpl.filterLocal (Γ := Δ) ρ') δ := by
  have h2 := FamilyOperations.actInProof_6 h (FamImpl.filterLocal (w := w) (Γ := Δ) (ρ' - ρ))
  have he : FamilyOperations.add (FamImpl.filterLocal (w := w) (Γ := Δ) ρ) (FamImpl.filterLocal (ρ' - ρ)) = FamImpl.filterLocal ρ' := by
    apply yIdentity_65
    funext X
    show ρ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ (ρ' - ρ) • entropyFiltration w.A.toGaussianGeometry X = ρ' • entropyFiltration w.A.toGaussianGeometry X
    rw [RadialMetricAction.addIdentity_5, add_tsub_cancel_of_le hρ]
  rwa [he] at h2

end ArtinLSeries.Filter
