module
public import P.SmallPlaneModels.AdmissibleFamilies.LaHc
public import P.SmallPlaneModels.SectionLatticeNorms.SumIffSubmodule
public import P.SmallPlaneModels.ChartEquations.MemBijectiveKerBoundedLaData

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

private theorem mulLePow_118 {G : ℕ → ℕ} (hG : ValuationCondition G) {g k i b : ℕ} (hgb : g ≤ G^[i] b) (hk : k ≤ G^[i] b) :
    8 * g - 8 ≤ G^[i + 5] b ∧ k * (8 * g - 8) ≤ G^[i + 5] b ∧ k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b ∧
      (k * (8 * g - 8) ^ 2 + 1) * (8 * g - 8) ≤ G^[i + 7] b := by
  have h8Impl : 8 * g ≤ G^[i + 3] b := hG.mulLeMax (hG.subalgebraBound (by norm_num)) (hG.up hgb (by omega))
  have hPowEqOnePow : 8 * g - 8 ≤ G^[i + 3] b := hG.coordLeWithZero h8Impl
  have hkkImpl : k * (8 * g - 8) ≤ G^[i + 4] b := hG.mulLeMax (hG.up hk (by omega)) hPowEqOnePow
  have hsq : (8 * g - 8) ^ 2 ≤ G^[i + 4] b := hG.derivIdealSheafIterate_pow_le hPowEqOnePow (hG.subalgebraBound (i := i + 1) (by norm_num))
  have hknImpl : k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b := hG.mulLeMax (hG.up hk (by omega)) hsq
  have h1 : k * (8 * g - 8) ^ 2 + 1 ≤ G^[i + 6] b := hG.succLeCastSucc hknImpl
  exact ⟨hG.up hPowEqOnePow (by omega), hG.up hkkImpl (by omega), hknImpl, hG.mulLeMax h1 (hG.up hPowEqOnePow (by omega))⟩

private theorem unfoldLtSuccIff {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {J : ℝ} {x y u v : K} {G : ℕ → ℕ} (hG : ValuationCondition G) {m b D n : ℕ}
    (hu : SizeMaxSizeCondition F J x y (G^[m] b) u) (hvImpl : SizeMaxSizeCondition F J x y (G^[m] b) v)
    (hD : D ≤ G^[m] b) (hn : n ≤ G^[m] b) (t : Fin (D + 1) × Fin n) :
    SizeMaxSizeCondition F J x y (G^[m + 2] b) (subringInProof_172 D n u v t) := by
  unfold subringInProof_172
  split_ifs
  · exact SizeMaxSizeCondition.mul hG (SizeMaxSizeCondition.pow hG hu ((Nat.lt_succ_iff.1 t.1.isLt).trans hD))
      (SizeMaxSizeCondition.pow hG hvImpl (t.2.isLt.le.trans hn))
  · exact SizeMaxSizeCondition.aevalIff

namespace BaseRedAlgebraMapOnFunData

variable {g d c : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K}
  {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

theorem MemBijectiveKerSmallAevalAevalData.cardIdentity_34 (hG : ValuationCondition G) {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → X.F} {f : ι → X.K}
    (hι : Nat.card ι ≤ G^[i] b) (ht : ∀ a, (sizeMax X.F J).size (t a) ≤ G^[i] b)
    (hf : ∀ a, X.MemBijectiveKerSmallAevalAevalData J e la k (G^[i] b) (f a)) :
    X.MemBijectiveKerSmallAevalAevalData J e la k (G^[i + 2] b) (∑ a, t a • f a) := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a).mem, ?_⟩
  rw [Finset.sum_div]
  simp only [smul_div_assoc]
  exact SizeMaxSizeCondition.cardIdentity_34 hG hι ht fun a => (hf a).small

variable (hG : ValuationCondition G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.SpanEqSubmoduleSpanReductionData J e)
  (hE : X.AlgebraMapMapRingHomCondition e la E)
include hG hg hgb hd hc he hE

theorem AlgebraMapMapRingHomCondition.laInProof_5 {la' : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (hEImpl : X.AlgebraMapMapRingHomCondition e la' E') {k : ℕ} (hk : k ≤ G^[i] b) (t : SubringCarrier_2 g k) :
    SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 106] b)
      (elimAevalAeval e la la' E E' k t) := by
  obtain ⟨h8Impl, hkkImpl, hknImpl, -⟩ := mulLePow_118 hG hgb hk
  rcases t with t | t
  · have hx : SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 5] b)
        (arithmeticInProof_6 (arithmeticInProof_11 e la)) := SizeMaxSizeCondition.left hG (i := i + 4)
    have hy : SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 5] b)
        (arithmeticInProof_10 (arithmeticInProof_11 e la)) := SizeMaxSizeCondition.right hG (i := i + 4)
    have hm := unfoldLtSuccIff hG hx hy hknImpl h8Impl t
    have hP : (sizeMax X.F J).finsuppEqAdd.size (derivative E) ≤ G^[i + 34] b :=
      (sizeMax X.F J).starRingEndEqPadicAlgCl.sizeLePow_3 hG (AlgebraMapMapRingHomCondition.boxGt hG hg hgb hd hc he hE)
    have hq : SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 34] b)
        (aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (derivative E)) := SizeMaxSizeCondition.eval hP
    have hq' := SizeMaxSizeCondition.pow hG hq (hG.up hkkImpl (by omega))
    have hm' : SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 34 + 1] b)
        (subringInProof_172 _ _ (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) t) :=
      hm.mono (hG.powLeSize (by omega) le_rfl)
    have hdivImpl := SizeMaxSizeCondition.evalLePow hG hm' hq'
    simp only [elimAevalAeval, Sum.elim_inl]
    exact hdivImpl.mono (hG.powLeSize (by omega) le_rfl)
  · have hx := AlgebraMapMapRingHomCondition.laInProof_2 hG hg hgb hd hc he hE hc la'
    have hy := AlgebraMapMapRingHomCondition.laInProof_3 hG hg hgb hd hc he hE hc la'
    have hm := unfoldLtSuccIff hG hx hy (hG.up hknImpl (by omega)) (hG.up h8Impl (by omega)) t
    have hr := AlgebraMapMapRingHomCondition.laInProof_4 hG hg hgb hd hc he hE hc la'
    have hr' := SizeMaxSizeCondition.pow hG hr (hG.up hk (by omega))
    have hP : (sizeMax X.F J).finsuppEqAdd.size (derivative E') ≤ G^[i + 74] b :=
      hG.up ((sizeMax X.F J).starRingEndEqPadicAlgCl.sizeLePow_3 hG (AlgebraMapMapRingHomCondition.boxGt hG hg hgb hd hc he hEImpl)) (by omega)
    have hq := SizeMaxSizeCondition.polynomialAevalAeval hG hx hy hP
    have hq' := SizeMaxSizeCondition.pow hG hq (hG.up hkkImpl (by omega))
    have hm' : SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 100 + 1] b)
        (subringInProof_172 _ _ (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) t) :=
      hm.mono (hG.powLeSize (by omega) le_rfl)
    have hMLeR_2 := SizeMaxSizeCondition.mul hG hm' hr'
    have hq'' : SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 101 + 1] b)
        ((Polynomial.aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) (derivative E')) ^
          (k * (8 * g - 8))) := hq'.mono (hG.powLeSize (by omega) le_rfl)
    have hdivImpl := SizeMaxSizeCondition.evalLePow hG hMLeR_2 hq''
    simp only [elimAevalAeval, Sum.elim_inr]
    exact (SizeMaxSizeCondition.existsCharZeroIsAlgClosed hdivImpl).mono (hG.powLeSize (by omega) le_rfl)

theorem AlgebraMapMapRingHomCondition.linearIndependentEqBijectiveKer {la' : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (hEImpl : X.AlgebraMapMapRingHomCondition e la' E') (hcov : X.ElimCondition_2 e la la' E E') {k : ℕ} (hk₂ : 2 ≤ k) (hk : k ≤ G^[i] b) :
    ∃ f : Fin ((2 * k - 1) * (g - 1)) → X.K, (∀ a, X.MemBijectiveKerSmallAevalAevalData J e la k (G^[i + 140] b) (f a)) ∧
      LinearIndependent X.F f ∧ Submodule.span X.F (Set.range f) = X.bijectiveKer k := by
  obtain ⟨-, -, -, hcard⟩ := mulLePow_118 hG hgb hk
  have hf := fun t => AlgebraMapMapRingHomCondition.laInProof_5 hG hg hgb hd hc he hE hEImpl hk t
  have submoduleSpanInProof_53 : (sizeMax X.F J).finsuppEqAdd.size E ≤ G^[i + 106] b :=
    hG.up (AlgebraMapMapRingHomCondition.boxGt hG hg hgb hd hc he hE) (by omega)
  have hcardImpl : Nat.card (SubringCarrier_2 g k) ≤ G^[i + 106] b := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.add_memInProof hcard hcard) (by omega)
  obtain ⟨z, hz, hrel⟩ := TranscendentalTranscendentalMonic.sumIffSubmodule_2 hG hE.fieldIdentity_2 submoduleSpanInProof_53
    (u := elimAevalAeval e la la' E E' k) hcardImpl hf
  have hα : Nat.card (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ≤ G^[i + 106 + 22] b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.up hcard (by omega)
  have hw : ∀ a, SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 106 + 22 + 2] b)
      (∑ t, z a (Sum.inl t) • elimAevalAeval e la la' E E' k (Sum.inl t)) := fun a =>
    SizeMaxSizeCondition.cardIdentity_34 hG hα (fun t => hz a (Sum.inl t))
      fun t => (hf (Sum.inl t)).mono (hG.powLeSize (by omega) le_rfl)
  set u : SubringCarrier_2 g k → X.K := fun a => (∑ t, z a (Sum.inl t) • elimAevalAeval e la la' E E' k (Sum.inl t)) *
    derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ^ k with hu
  have polynomialPadicAlgCl_2 : Submodule.span X.F (Set.range u) = X.bijectiveKer k := submoduleEqBijectiveKer hg hE hEImpl hcov (by omega) z hrel
  obtain ⟨matrixMorGt, hli, hspImpl⟩ := linearIndependentEqSubmodule_3 u (r := (2 * k - 1) * (g - 1)) (by
    rw [polynomialPadicAlgCl_2, finrankEqGenus_2 (hx := X.transcendental) (hn := hk₂) (hg := by rw [X.genusIdentity]; exact hg),
      X.genusIdentity])
  have hD : derivationRatFunc X.F X.x (arithmeticInProof_6 (arithmeticInProof_11 e la)) ^ k ≠ 0 := pow_ne_zero _ hE.lamNeZero.2.2
  refine ⟨u ∘ matrixMorGt, fun a => ⟨?_, ?_⟩, hli, hspImpl.trans polynomialPadicAlgCl_2⟩
  · rw [← polynomialPadicAlgCl_2, ← hspImpl]
    exact Submodule.subset_span ⟨a, rfl⟩
  · simp only [Function.comp_apply, hu, mul_div_cancel_right₀ _ hD]
    exact (hw (matrixMorGt a)).mono (hG.powLeSize (by omega) le_rfl)

end BaseRedAlgebraMapOnFunData

end Arithmetic.CurveReduction
