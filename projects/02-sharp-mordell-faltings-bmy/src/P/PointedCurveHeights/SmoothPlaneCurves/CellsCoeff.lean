import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomialIff2
import P.PointedCurveHeights.SmoothPlaneCurves.MulMemAdjoin
import P.PointedCurveHeights.SmoothPlaneCurves.IsIntegrallyClosedAdjoin

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves
open MatrixLinearIndependentCondition LiftAlgHomMkApplyLinearCombinationTheory SmoothEtaleChart



private theorem aevalEqMvPolynomial_2 {L : Type} [Field L] {δ : ℕ} {G : MvPolynomial (Fin 3) L} (hG : G.IsHomogeneous δ)
    (hsmImpl : IsSmoothFormImpl G) (k : Fin 3) (x : Fin 3 → L) (hk : x k = 1) (hx : eval x G = 0) :
    ∃ j ≠ k, eval x (pderiv j G) ≠ 0 := by
  by_contra hNeInProof
  push Not at hNeInProof
  have h := congrArg (eval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hx, smul_zero] at h
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [hNeInProof j hj, mul_zero]) (by simp), hk, one_mul] at h
  have h0 := hsmImpl L (RingHom.id L) x hx fun i => by
    by_cases hi : i = k
    · subst hi; exact h
    · exact hNeInProof i hi
  have := congrFun h0 k
  simp [hk] at this

private theorem xMemO_2 {L K : Type} [Field L] [Field K] [Algebra L K] (R : Subalgebra L K)
    [IsIntegrallyClosed R] {x : K} (a b : R) (hx : x = a / b) (hint : IsIntegral R x) : x ∈ R := by
  have hinj : Function.Injective (Algebra.ofId R K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hφ : ∀ r : R, φ (algebraMap R (FractionRing R) r) = r := fun r => by simp [φ]
  have hy : φ (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) = x := by
    rw [map_div₀, hφ, hφ, hx]
  rw [← hy] at hint
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).1 inferInstance
    ((isIntegral_algHom_iff φ φ.toRingHom.injective).1 hint)
  rw [← hy, ← hr, hφ]; exact r.2

private theorem isIntegrallyClosedInProof_15 {L K : Type} [Field L] [Field K] [Algebra L K] (A R₁ R₂ : Subalgebra L K)
    (h₁ : A ≤ R₁) (h₂ : A ≤ R₂) (h : R₁ ⊓ R₂ ≤ A) [IsIntegrallyClosed R₁] [IsIntegrallyClosed R₂] :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId A K) := Subtype.val_injective
  set φ := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = r := fun r => by simp [φ]
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hValueEqZero_18 : ((b : A) : K) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hx' : φ x = (a : K) / ((b : A) : K) := by
    rw [eq_div_iff hValueEqZero_18]
    have := congrArg φ hab
    rwa [map_mul, hφ, hφ] at this
  have hint : IsIntegral A (φ x) := (isIntegral_algHom_iff φ φ.toRingHom.injective).2 hx
  have hmem : ∀ (R : Subalgebra L K) [IsIntegrallyClosed R], A ≤ R → φ x ∈ R := fun R _ hR => by
    let : Algebra A R := (Subalgebra.inclusion hR).toAlgebra
    have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact xMemO_2 R (Subalgebra.inclusion hR a) (Subalgebra.inclusion hR b) hx' hint.tower_top
  have hA : φ x ∈ A := h ⟨hmem R₁ h₁, hmem R₂ h₂⟩
  refine ⟨⟨φ x, hA⟩, φ.toRingHom.injective ?_⟩
  change φ _ = φ x
  rw [hφ]

private theorem linearIndependentToModule {R : Type} [Field R] (N : ℕ) (f : ℕ → R⸨X⸩)
    (hf : ∀ j, GenusImpl.CoeffCondition_2 (N + j) (f j)) :
    @LinearIndependent ℕ R R⸨X⸩ f _ _ Algebra.toModule := by
  classical
  let : Module R R⸨X⸩ := Algebra.toModule
  have key : ∀ (r : R) (y : R⸨X⸩) (n : ℤ), (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := fun r y n => by
    have hC : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hNeInProof
  set t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i, by simp [t, hi, hNeInProof]⟩
  have hm : t.max' ht ∈ t := t.max'_mem ht
  simp only [Algebra.smul_def] at hg
  have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-((N + t.max' ht : ℕ) : ℤ))) hg
  simp only [HahnSeries.coeff_sum, key, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single (t.max' ht), (hf _).1, mul_one] at hc
  · exact (Finset.mem_filter.1 hm).2 hc
  · intro j hj hjm
    by_cases hgjImpl : g j = 0
    · simp [hgjImpl]
    · have hjtImpl : j ∈ t := Finset.mem_filter.2 ⟨hj, hgjImpl⟩
      have hlt : j < t.max' ht := lt_of_le_of_ne (t.le_max' j hjtImpl) hjm
      rw [(hf j).2 _ (by push_cast; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.1 hm).1 h


theorem cellsCoeff : PlaneModelCondition_2 := by
  intro cells fromBlocksIdentity cellsInProof_33 pm δ L _ G X hpos
  obtain ⟨hG, hsmImpl, hmonImpl, hClosedBallMembership, hX1, ρ, hbrImpl⟩ := id hpos
  have hmem : ∀ y, y ∈ funcGtCardIdentity X ↔ RelIndexCondition X y := ((fromBlocksIdentity δ L G hG).2 _ X ρ hbrImpl).1
  have hc : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → L) i := fun i => (hbrImpl.2.1 i).1
  have hreg : ∀ y, y ∈ funcGtCardIdentity X ↔
      (∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := fun y => by
    rw [hmem, mvPolynomialIff_6 X y (by simpa using hc 0) (by simpa using hc 1) (by simpa using hc 2)]
  have hMaxInProof : X 0 ≠ 0 := by
    rw [hClosedBallMembership]; exact HahnSeries.single_ne_zero one_ne_zero
  have hψ : ∀ k, X k ≠ 0 → aeval (fun i => X i * (X k)⁻¹) G = 0 := fun k hk => by
    have := aevalEqAlgebraMap_2 hG (X k)⁻¹ X
    simp only [mul_comm _ (X k)⁻¹] at this ⊢
    rw [this, hbrImpl.1, mul_zero]
  have hnorm : ∀ k, X k ≠ 0 → IsAlgClosed L →
      IsIntegrallyClosed (Algebra.adjoin L (Set.range fun i => X i * (X k)⁻¹)) := fun k hk _ =>
    isIntegrallyClosedAdjoin _ k G (mul_inv_cancel₀ hk) (hψ k hk)
      (aevalEqMvPolynomial_2 hG hsmImpl k)
  have htrivImpl : ∀ y, X 2 = 0 →
      ∃ (n : ℕ) (H : MvPolynomial (Fin 3) L), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H :=
    fun y h => ⟨1, 0, isHomogeneous_zero _ _ _, by simp [h]⟩
  by_cases h2 : X 2 = 0
  · have heq : funcGtCardIdentity X = Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := by
      ext y; rw [hreg, adjoinIffMvPolynomial_2 X 0 hMaxInProof]; exact ⟨fun h => h.1, fun h => ⟨h, htrivImpl y h2⟩⟩
    refine ⟨fun hL => heq ▸ hnorm 0 hMaxInProof hL, (X 0)⁻¹, inv_ne_zero hMaxInProof, fun i => ?_⟩
    rw [heq, adjoinIffMvPolynomial_2 X 0 hMaxInProof]
    exact ⟨1, MvPolynomial.X i, isHomogeneous_X _ _, by field_simp [hMaxInProof]; simp⟩
  · have hle₁ : funcGtCardIdentity X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [adjoinIffMvPolynomial_2 X 0 hMaxInProof]; exact hy.1
    have hle₂ : funcGtCardIdentity X ≤ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) := fun y hy => by
      rw [hreg] at hy; rw [adjoinIffMvPolynomial_2 X 2 h2]; exact hy.2
    have hinf : ∀ y, y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 0)⁻¹) →
        y ∈ Algebra.adjoin L (Set.range fun i => X i * (X 2)⁻¹) → y ∈ funcGtCardIdentity X := fun y h₁ h₂ => by
      rw [adjoinIffMvPolynomial_2 X 0 hMaxInProof] at h₁; rw [adjoinIffMvPolynomial_2 X 2 h2] at h₂; exact (hreg y).2 ⟨h₁, h₂⟩
    refine ⟨fun hL => ?_, ?_⟩
    · have := hnorm 0 hMaxInProof hL
      have := hnorm 2 h2 hL
      exact isIntegrallyClosedInProof_15 _ _ _ hle₁ hle₂ fun y hy => hinf y hy.1 hy.2
    · obtain ⟨D, hD, hMaxInProof_11⟩ := pm δ L G X hpos
      have hUnitsIdentity_4 : (fun i => (X i).map (RingHom.id L)) = X := by
        funext i; ext n; simp [HahnSeries.map_coeff]
      have hRingHomIdentity_21 : D.map (RingHom.id L) = D := by
        cases D; simp only [GenusImpl.MvPolynomialPolynomialConstBallData.map, GenusImpl.MvPolynomialPolynomialConstBallData.mk.injEq, true_and]; funext j; ext n; simp [HahnSeries.map_coeff]
      have hring : D.ring = funcGtCardIdentity X := by
        have := hMaxInProof_11 L (RingHom.id L); rwa [hRingHomIdentity_21, hUnitsIdentity_4] at this
      have hmonic := (cells.rootIff.genusInProof L (genusImpl δ) D hD).2.1
      have hfam : ∀ j, D.f (2 * genusImpl δ + j) ∈ funcGtCardIdentity X := fun j => by
        rw [← hring]; exact Algebra.subset_adjoin ⟨_, rfl⟩
      obtain ⟨c, hc0, hcXImpl⟩ := mulMemAdjoin_4 δ G X hG hmonImpl hbrImpl.1 hMaxInProof (by rw [hX1]) h2
        (fun j => D.f (2 * genusImpl δ + j))
        (linearIndependentToModule (2 * genusImpl δ) _ fun j => hmonic _ (Nat.le_add_right _ _))
        (fun j => hle₁ (hfam j)) (fun j => hle₂ (hfam j))
      exact ⟨c, hc0, fun i => hinf _ (hcXImpl i).1 (hcXImpl i).2⟩


end Arithmetic.MilnorWood.PlaneCurves
