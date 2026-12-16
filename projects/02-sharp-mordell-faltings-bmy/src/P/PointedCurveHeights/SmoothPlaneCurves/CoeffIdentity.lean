import P.PointedCurveHeights.SmoothPlaneCurves.LaurentSeriesIdentity2
import P.PointedCurveHeights.SmoothPlaneCurves.AlgebraMapIdentity

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.PlaneCurves.CrossApplyChooseOneRightTheory_2
open GenusImpl

variable {R : Type} [CommRing R]

private lemma laurentSeriesEqCoeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma coeffEqZero_83 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : ∀ m < 0, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ijImpl.1 < 0
  · rw [hx _ h, zero_mul]
  · rw [hy ijImpl.2 (by omega), mul_zero]

private lemma coeffIdentity_46 {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro ijImpl hij hNeInProof
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : ijImpl.1 < 0
    · rw [hx _ h, zero_mul]
    · by_cases h' : ijImpl.2 < 0
      · rw [hy _ h', mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) hNeInProof
  · intro h
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y.coeff 0 = 0
    · rw [hy0, mul_zero]
    exact absurd (Finset.mem_antidiagonal.mpr (by simp [hx0, hy0])) h

private def tagInProof {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⸨X⸩, z.map φ = z.map (φ : R →ₙ+* R') := fun z => by ext; rfl
    rw [e (x * y), e x, e y]
    exact HahnSeries.map_mul _
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma tagEqCoeff_2 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (tagInProof φ y).coeff n = φ (y.coeff n) := rfl

private lemma tagIdentity_12 {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    y.map φ = tagInProof φ y := rfl

private lemma laurentSeriesEqTag {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    LaurentSeries.derivative R' (tagInProof φ y) = tagInProof φ (LaurentSeries.derivative R y) := by
  ext n
  rw [laurentSeriesEqCoeff, tagEqCoeff_2, tagEqCoeff_2, laurentSeriesEqCoeff, map_mul, map_intCast]

private lemma aevalEqTag {R' : Type} [CommRing R'] (φ : R →+* R') {σ : Type}
    (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aeval (fun i => tagInProof φ (v i)) (map φ P) = tagInProof φ (aeval v P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, tagEqCoeff_2, GenusImpl.algebraMapEqHahnSeries,
    GenusImpl.algebraMapEqHahnSeries, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem tagTagIdentityGt {G : SubfieldWittVectorCondition R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : AevalCoeffCondition G x X ρ)
    (R' : Type) [CommRing R'] (φ : R →+* R') :
    AevalCoeffCondition (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ) := by
  obtain ⟨h0, hc, hρ, hu, hPowIdentity_9⟩ := h
  have e : ∀ y : R⸨X⸩, y.map φ = tagInProof φ y := tagIdentity_12 φ
  refine ⟨?_, fun i => ⟨by simp [(hc i).1], fun n hn => by simp [(hc i).2 n hn]⟩,
    fun n hn => by simp [hρ n hn], by simpa using hu.map φ, ?_⟩
  · simp only [e]
    rw [aevalEqTag, h0, map_zero]
  · have hg : ∀ j, evalLeUniv (map φ G) (fun i => tagInProof φ (X i)) j = tagInProof φ (evalLeUniv G X j) := by
      intro j
      simp only [evalLeUniv, pderiv_map]
      exact aevalEqTag φ X _
    have hd : ∀ i, LaurentSeries.derivative R' (tagInProof φ (X i)) =
        tagInProof φ (LaurentSeries.derivative R (X i)) := fun i => laurentSeriesEqTag φ (X i)
    simp only [e]
    funext j
    have hj := congrArg (tagInProof φ) (congrFun hPowIdentity_9 j)
    fin_cases j <;> simpa [cross_apply, hg, hd, map_sub, map_mul] using hj

private lemma mvPolynomialIdentity_78 {σ : Type} (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    Φ (aeval v P) = aeval (fun i => Φ (v i)) P := by
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, eval₂_comp_left]
  congr 1
  ext r
  simp

theorem coeffIdentity_190 {G : SubfieldWittVectorCondition R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : AevalCoeffCondition G x X ρ) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) :
    (funcGtCardIdentity X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = funcGtCardIdentity (Φ ∘ X) ∧
      ∃ ρ', AevalCoeffCondition G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0 := by
  obtain ⟨h0, hc, hρ, hu, hPowIdentity_9⟩ := h
  have mvPowerSeriesConstantCoeff_4 : ∀ y : R⸨X⸩, (∀ m < 0, y.coeff m = 0) →
      (∀ m < 0, (Φ y).coeff m = 0) ∧ (Φ y).coeff 0 = y.coeff 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hΦ 0 y hy
    exact ⟨h1, by rw [h2]; simp⟩
  refine ⟨SingleZeroMulEqSmulAdjoinEqTheory.subalgebraMemMapEq X Φ fun i => (mvPowerSeriesConstantCoeff_4 _ (hc i).2).2, ?_⟩
  set t := Φ (single 1 1) with ht
  have ht1Impl := hΦ 1 (single 1 1) (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
  have hdt : ∀ m < 0, (LaurentSeries.derivative R t).coeff m = 0 := fun m hm => by
    rw [laurentSeriesEqCoeff, ht1Impl.1 (m + 1) (by omega), mul_zero]
  have hLaurentSeriesIdentity : (LaurentSeries.derivative R t).coeff 0 = μ := by
    rw [laurentSeriesEqCoeff, zero_add, ht1Impl.2]
    simp
  obtain ⟨algebraMapInProof_148, algebraMapInProof_151⟩ := mvPowerSeriesConstantCoeff_4 ρ hρ
  have hvalImpl : (Φ ρ * LaurentSeries.derivative R t).coeff 0 = μ * ρ.coeff 0 := by
    rw [coeffIdentity_46 algebraMapInProof_148 hdt, algebraMapInProof_151, hLaurentSeriesIdentity, mul_comm]
  have hg : ∀ j, evalLeUniv G (Φ ∘ X) j = Φ (evalLeUniv G X j) := fun j => by
    simp only [evalLeUniv]
    exact (mvPolynomialIdentity_78 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X _).symm
  have hd : ∀ i, LaurentSeries.derivative R (Φ (X i)) =
      Φ (LaurentSeries.derivative R (X i)) * LaurentSeries.derivative R t := fun i =>
    Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousEvalCondition_3.CoeffSingleMulChooseOneRightTheory.laurentSeriesIdentity_3 hΦ (X i)
  refine ⟨Φ ρ * LaurentSeries.derivative R t, ⟨?_, fun i => ⟨?_, ?_⟩,
    coeffEqZero_83 algebraMapInProof_148 hdt, ?_, ?_⟩, hvalImpl⟩
  · have := mvPolynomialIdentity_78 (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X G
    rw [h0, map_zero] at this
    exact this.symm
  · exact (mvPowerSeriesConstantCoeff_4 _ (hc i).2).2.trans (hc i).1
  · exact (mvPowerSeriesConstantCoeff_4 _ (hc i).2).1
  · rw [hvalImpl]
    exact μ.isUnit.mul hu
  · funext j
    have hj := congrArg Φ (congrFun hPowIdentity_9 j)
    fin_cases j <;>
    · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, hg, hd, Function.comp_apply] at hj ⊢
      simp only [map_sub, map_mul, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hj ⊢
      linear_combination LaurentSeries.derivative R t * hj

end Arithmetic.MilnorWood.PlaneCurves.CrossApplyChooseOneRightTheory_2
