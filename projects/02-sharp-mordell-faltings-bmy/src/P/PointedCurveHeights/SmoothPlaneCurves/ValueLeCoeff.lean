import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.DerivativeIterateCoeffCrossProductTheory
open GenusImpl

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private def tagInProof (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (f := (φ : R →ₙ+* S))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private lemma tagEqCoeff (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) : (tagInProof φ f).coeff n = φ (f.coeff n) := rfl

private lemma tagEqHahnSeries (φ : R →+* S) (r : R) : tagInProof φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r φ

private lemma laurentSeriesEqCoeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one] at this
  rw [this]
  simp

private lemma algebraMapEqHahnSeries_2 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma tagEqLaurentSeries (φ : R →+* S) (f : R⸨X⸩) :
    tagInProof φ (LaurentSeries.derivative R f) = LaurentSeries.derivative S (tagInProof φ f) := by
  ext n
  simp only [tagEqCoeff, laurentSeriesEqCoeff, map_zsmul]

private lemma tagEqAeval {σ : Type} (φ : R →+* S) (Y : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    tagInProof φ (aeval Y P) = aeval (fun i => tagInProof φ (Y i)) (map φ P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r : 1
  simp only [RingHom.comp_apply, algebraMapEqHahnSeries_2, tagEqHahnSeries]

private lemma injectiveTag_2 {K L : Type} [Field K] [Field L] (φ : K →+* L) : Function.Injective (tagInProof φ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (fun g : L⸨X⸩ => g.coeff n) hf
  simpa [tagEqCoeff] using this

private lemma crossProductIdentity {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u w : Fin 3 → A) :
    crossProduct (fun i => f (u i)) (fun i => f (w i)) = fun i => f (crossProduct u w i) := by
  ext i; fin_cases i <;> simp [cross_apply]

end Map

theorem valueLeCoeff {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsHomogeneousSupportCondition δ Δ)
    (gb : MvPolynomialIsHomogeneousCondition_25) (inf : IsHomogeneousIsSmoothFormCondition) {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (G : SubfieldWittVectorCondition E) (hG : G.IsHomogeneous δ) (hs : IsSmoothFormImpl G) (a : E) (ha0 : a ≠ 0)
    (ha : ∀ m, v (a * G.coeff m) ≤ 1) (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (n : ℕ) (H H' : SubfieldWittVectorCondition E) (hb : AevalCoeffCondition G x X' ρ') (hy1 : CoeffCondition_2 (2 * genusImpl δ) y)
    (hz1Impl : CoeffCondition_2 (2 * genusImpl δ + 1) z) (hy : LowStepFtopData {t | v t ≤ 1} y) (hz : LowStepFtopData {t | v t ≤ 1} z)
    (hc : c ≠ 0) (hcXImpl : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hH : H.IsHomogeneous n)
    (hHImpl : H'.IsHomogeneous n) (hNeInProof : aeval X' H' ≠ 0) (heq : y * aeval X' H' = z * aeval X' H) :
    v (valueImpl Δ (C a * G)) ≤ 2 ^ (3 * δ) ^ 5 ∧
      ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * v (valueImpl Δ (C a * G)) ≤
        (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 := by
  set φ : E →+* ℂ := v.embedding
  have hvImpl : ∀ t, v t = ‖φ t‖ := fun t => (InfinitePlace.norm_embedding_eq v t).symm
  set Φ := tagInProof φ with hΦ
  have hHahnSeriesIdentity_7 : ∀ r, Φ (HahnSeries.C r) = HahnSeries.C (φ r) := tagEqHahnSeries φ
  have hCoeffIdentity_81 : ∀ (f : E⸨X⸩) k, (Φ f).coeff k = φ (f.coeff k) := tagEqCoeff φ
  have hAlgebraMapIdentity_23 : ∀ (Y : Fin 3 → E⸨X⸩) (P : SubfieldWittVectorCondition E), Φ (aeval Y P) = aeval (fun i => Φ (Y i)) (map φ P) :=
    tagEqAeval φ
  have hNatDegreeLeG : ∀ f, Φ (LaurentSeries.derivative E f) = LaurentSeries.derivative ℂ (Φ f) := tagEqLaurentSeries φ
  have hAevalEqChart : Function.Injective Φ := injectiveTag_2 φ
  set Gc : SubfieldWittVectorCondition ℂ := map φ (C a * G)
  have hCoeffMemSubring : Gc.IsHomogeneous δ := by
    exact (hG.C_mul a).map φ
  have hcoefImpl : ∀ m, ‖Gc.coeff m‖ ≤ 1 := by
    intro m
    simp only [Gc, coeff_map, coeff_C_mul]
    rw [← hvImpl]; exact ha m
  have hvalImpl : valueImpl Δ Gc = φ (valueImpl Δ (C a * G)) := by
    unfold valueImpl
    simp only [Gc, coeff_map]
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have hToSubmoduleEqAdd : v (valueImpl Δ (C a * G)) = ‖valueImpl Δ Gc‖ := by rw [hvalImpl, hvImpl]
  refine ⟨?_, ?_⟩
  · rw [hToSubmoduleEqAdd]; exact (gb δ Δ hδ hΔ Gc 0 hCoeffMemSubring hcoefImpl).1
  have hφa : φ a ≠ 0 := (map_ne_zero φ).2 ha0
  have hscImpl : IsSmoothFormImpl Gc := by
    intro L _ ρ w h0 hpd
    have hTsupportEqBallSubsetBall : (ρ.comp φ) a ≠ 0 := by simpa using (map_ne_zero ρ).2 hφa
    apply hs L (ρ.comp φ) w
    · simp only [Gc, eval₂_map, eval₂_mul, eval₂_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left hTsupportEqBallSubsetBall
    · intro i
      have := hpd i
      simp only [Gc, pderiv_map, pderiv_C_mul, eval₂_map, eval₂_mul, eval₂_C] at this
      exact (mul_eq_zero.mp this).resolve_left hTsupportEqBallSubsetBall
  set hContinuousEqBy_2 : Fin 3 → ℂ⸨X⸩ := fun i => Φ (X' i) with hXc
  set realInProof_96 : ℂ⸨X⸩ := HahnSeries.C (φ a)⁻¹ * Φ ρ' with continuousInProof_99
  have evalPderiv_4 : ∀ i, evalLeUniv Gc hContinuousEqBy_2 i = HahnSeries.C (φ a) * Φ (evalLeUniv G X' i) := by
    intro i
    have : evalLeUniv Gc hContinuousEqBy_2 i = Φ (aeval X' (pderiv i (C a * G))) := by
      simp only [evalLeUniv, Gc, pderiv_map, hContinuousEqBy_2]; rw [hAlgebraMapIdentity_23]
    rw [this, pderiv_C_mul]
    simp only [map_mul, aeval_C, algebraMapEqHahnSeries_2, hHahnSeriesIdentity_7]
    rfl
  have hbc : AevalCoeffCondition Gc (φ ∘ x) hContinuousEqBy_2 realInProof_96 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Gc, hContinuousEqBy_2]
      rw [← hAlgebraMapIdentity_23, map_mul, aeval_C, h1, mul_zero, map_zero]
    · intro i
      refine ⟨?_, fun n hn => ?_⟩
      · simp [hContinuousEqBy_2, hCoeffIdentity_81, (h2 i).1]
      · simp [hContinuousEqBy_2, hCoeffIdentity_81, (h2 i).2 n hn]
    · intro n hn
      simp [realInProof_96, HahnSeries.C_mul_eq_smul, hCoeffIdentity_81, h3 n hn]
    · simp only [realInProof_96, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hφa) ((map_ne_zero φ).2 h4.ne_zero))
    · have hd : (fun i => LaurentSeries.derivative ℂ (hContinuousEqBy_2 i)) =
          fun i => Φ (LaurentSeries.derivative E (X' i)) := by
        funext i; simp only [hContinuousEqBy_2]; rw [hNatDegreeLeG]
      rw [hd, hXc, crossProductIdentity]
      funext i
      have := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, evalPderiv_4, map_mul]
      have hC : HahnSeries.C (φ a)⁻¹ * HahnSeries.C (φ a) = (1 : ℂ⸨X⸩) := by
        rw [← map_mul, inv_mul_cancel₀ hφa, map_one]
      linear_combination (-(Φ ρ' * Φ (evalLeUniv G X' i))) * hC
  have hxc : (φ ∘ x) ≠ 0 := by
    intro h; apply hx; funext i
    have := congrFun h i
    simpa using this
  have hyc : CoeffCondition_2 (2 * genusImpl δ) (Φ y) :=
    ⟨by rw [hCoeffIdentity_81, hy1.1, map_one], fun n hn => by rw [hCoeffIdentity_81, hy1.2 n hn, map_zero]⟩
  have hzcImpl : CoeffCondition_2 (2 * genusImpl δ + 1) (Φ z) :=
    ⟨by rw [hCoeffIdentity_81, hz1Impl.1, map_one], fun n hn => by rw [hCoeffIdentity_81, hz1Impl.2 n hn, map_zero]⟩
  have hyWImpl : LowStepFtopData {w : ℂ | ‖w‖ ≤ 1} (Φ y) := fun k => by
    show ‖(Φ y).coeff k‖ ≤ 1
    rw [hCoeffIdentity_81, ← hvImpl]; exact hy k
  have hzWImpl : LowStepFtopData {w : ℂ | ‖w‖ ≤ 1} (Φ z) := fun k => by
    show ‖(Φ z).coeff k‖ ≤ 1
    rw [hCoeffIdentity_81, ← hvImpl]; exact hz k
  have hcc : Φ c ≠ 0 := fun h => hc (hAevalEqChart (by rw [h, map_zero]))
  have hadj : ∀ f ∈ Algebra.adjoin E ({y, z} : Set E⸨X⸩),
      Φ f ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap e =>
      rw [algebraMapEqHahnSeries_2, tagEqHahnSeries, ← algebraMapEqHahnSeries_2]
      exact Subalgebra.algebraMap_mem _ _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  have hcX' : ∀ j, Φ c * hContinuousEqBy_2 j ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := fun j => by
    simp only [hContinuousEqBy_2]; rw [← map_mul]; exact hadj _ (hcXImpl j)
  have hAevalDistinct_28 : aeval hContinuousEqBy_2 (map φ H') ≠ 0 := by
    simp only [hContinuousEqBy_2]; rw [← hAlgebraMapIdentity_23]
    intro h; exact hNeInProof (hAevalEqChart (by rw [h, map_zero]))
  have hAevalIdentity_110 : Φ y * aeval hContinuousEqBy_2 (map φ H') = Φ z * aeval hContinuousEqBy_2 (map φ H) := by
    simp only [hContinuousEqBy_2]; rw [← hAlgebraMapIdentity_23, ← hAlgebraMapIdentity_23, ← map_mul, ← map_mul, heq]
  have hHcomm : (0 : ℝ) < 2 ^ (3 * δ) ^ 7 := by positivity
  set m := Real.sqrt (‖valueImpl Δ Gc‖ / 2 ^ (3 * δ) ^ 7)
  have hm : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w Gc = 0 → m ≤ ‖evalLeUniv Gc w‖ := by
    intro w hw h0
    have := (gb δ Δ hδ hΔ Gc w hCoeffMemSubring hcoefImpl).2 hw h0
    calc m ≤ Real.sqrt (‖evalLeUniv Gc w‖ ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ hHcomm).2 (by rw [mul_comm]; exact this))
      _ = ‖evalLeUniv Gc w‖ := Real.sqrt_sq (norm_nonneg _)
  have key := inf δ (2 * genusImpl δ) n Gc (map φ H) (map φ H') (φ ∘ x) hContinuousEqBy_2 realInProof_96 (Φ c) (Φ y) (Φ z) m hδ hCoeffMemSubring hscImpl hxc
    hbc hyc hzcImpl hyWImpl hzWImpl hcc hcX' (hH.map φ) (hHImpl.map φ) hAevalDistinct_28 hAevalIdentity_110 hm
  have hS : 0 ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i => by rw [hvImpl]; exact norm_nonneg _
  have hnx : ‖φ ∘ x‖ = ⨆ i, v (x i) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
      rw [Function.comp_apply, ← hvImpl]
      exact le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i
    · refine ciSup_le fun i => ?_
      rw [hvImpl]; exact norm_le_pi_norm (φ ∘ x) i
  have kInProof : ‖realInProof_96.coeff 0‖ = v (ρ'.coeff 0) / v a := by
    simp only [realInProof_96, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, hCoeffIdentity_81, norm_mul,
      norm_inv, hvImpl]
    ring
  rw [hnx, kInProof] at key
  rw [hToSubmoduleEqAdd]
  have hA : 0 ≤ (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a := by
    have h1 : 0 ≤ v (ρ'.coeff 0) := by rw [hvImpl]; exact norm_nonneg _
    have h2 : 0 ≤ v a := by rw [hvImpl]; exact norm_nonneg _
    exact div_nonneg (mul_nonneg (pow_nonneg hS _) h1) h2
  have hkeyImpl : (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a * m ≤ 10 ^ 4 * δ := by
    rw [mul_div_assoc]; exact key
  have hsq := pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) hkeyImpl 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) hHcomm.le)] at hsq
  calc ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * ‖valueImpl Δ Gc‖
      = ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * (‖valueImpl Δ Gc‖ / (2 : ℝ) ^ (3 * δ) ^ 7) *
          (2 : ℝ) ^ (3 * δ) ^ 7 := by field_simp
    _ ≤ ((10 : ℝ) ^ 4 * δ) ^ 2 * (2 : ℝ) ^ (3 * δ) ^ 7 := by gcongr

end Arithmetic.MilnorWood.PlaneCurves.DerivativeIterateCoeffCrossProductTheory
