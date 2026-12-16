module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.RegAt

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

private theorem polynomialIdentity_10 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (pointSubmodule : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval (fun l => w (pointSubmodule l)) p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [mvPowerSeries_47]
  exact (MvPolynomial.comp_aeval_apply (fun l => w (pointSubmodule l))
    (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) p).symm

theorem algebraMapIdentity_145 {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (pointSubmodule : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hOIdentity_2 : Z.o = o)
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) (ν : Fin Z.n ≃ T)
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.natDegreeIdentity ω a (Z.D s)) = algebraMap _ _ (mvPowerSeries_9 ω o w pointSubmodule a (ν s)) := by
  subst hOIdentity_2
  simp only [IsAlgClosedCharZeroCondition_2.natDegreeIdentity, mvPowerSeries_9, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [polynomialIdentity_10 Z T w pointSubmodule e mvPowerSeries_47, hmaxIdx s _ _ (mvPowerSeries_47 l)]

theorem algebraMapIdentity_133 {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (pointSubmodule : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hOIdentity_2 : Z.o = o)
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) (V : Derivation ℚ Z.K Z.K)
    (cVImpl : T → MvPowerSeries T F)
    (hV : ∀ (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V y) = algebraMap _ _ (∑ t, cVImpl t * MvPowerSeries.pderiv t Y)) (a : Fin ω.g) :
    e (Z.natDegreeIdentity ω a V) = algebraMap _ _ (∑ t, cVImpl t * mvPowerSeries_9 ω o w pointSubmodule a t) := by
  subst hOIdentity_2
  simp only [IsAlgClosedCharZeroCondition_2.natDegreeIdentity, mvPowerSeries_9, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [polynomialIdentity_10 Z T w pointSubmodule e mvPowerSeries_47, hV _ _ (mvPowerSeries_47 l)]
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem algebraMapIdentity_124 {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (pointSubmodule : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hOIdentity_2 : Z.o = o)
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) (ν : Fin Z.n ≃ T)
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I : Fin Z.n → Fin ω.g) :
    e (Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I) = algebraMap _ _ (mvPowerSeries_12 ω o w pointSubmodule ν I) := by
  simp only [IsAlgClosedCharZeroCondition_2.adjugateEqPerm, mvPowerSeries_12, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [algebraMapIdentity_145 ω o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 ν hmaxIdx]

theorem matrixIdentityEqAlgebraMap {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (pointSubmodule : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (hOIdentity_2 : Z.o = o)
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) (ν : Fin Z.n ≃ T)
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (I₀ I : Fin Z.n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (mvPowerSeries_12 ω o w pointSubmodule ν I₀) ≠ 0) :
    e (Z.matrixIdentity_3 ω I₀ I) = algebraMap _ _ (mvPowerSeries_14 ω o w pointSubmodule ν I₀ I) := by
  have hinv : algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      (mvPowerSeries_12 ω o w pointSubmodule ν I₀)⁻¹ =
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
        (mvPowerSeries_12 ω o w pointSubmodule ν I₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h₀, map_one])
  rw [IsAlgClosedCharZeroCondition_2.matrixIdentity_3, map_div₀, algebraMapIdentity_124 ω o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 ν hmaxIdx,
    algebraMapIdentity_124 ω o Z T w pointSubmodule e hOIdentity_2 mvPowerSeries_47 ν hmaxIdx, mvPowerSeries_14, map_mul, hinv, div_eq_mul_inv]

theorem mvPowerSeriesIdentity_12 {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (pointSubmodule : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) {d : ℕ} (realInProof_69 : ι)
    (hcov : ∀ i, i = realInProof_69 ∨ ∃ l, i = pointSubmodule l) (x : ι → F)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69)) (V : Fin d → Derivation ℚ Z.K Z.K)
    (cUImpl : Fin d → T → MvPowerSeries T F)
    (hV : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V j y) = algebraMap _ _ (∑ t, cUImpl j t * MvPowerSeries.pderiv t Y))
    (hcomm : ∀ i j, ⁅V i, V j⁆ = 0) (i j : Fin d) (t : T) :
    ∑ t', cUImpl i t' * MvPowerSeries.pderiv t' (cUImpl j t) =
      ∑ t', cUImpl j t' * MvPowerSeries.pderiv t' (cUImpl i t) := by
  classical
  have hX : ∀ t' : T, MvPowerSeries.pderiv t' (w t) = if t' = t then 1 else 0 := by
    intro t'
    rw [hwTImpl t, map_add, Derivation.map_algebraMap, zero_add]
    by_cases h : t' = t
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [h, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
  rcases hcov t with h | ⟨l, hl⟩
  · have h1 := hX t
    rw [h, hAlgebraMapIdentity_13, Derivation.map_algebraMap] at h1
    simp at h1
  · have hy : e (Z.ξ l) = algebraMap _ _ (w t) := by rw [mvPowerSeries_47 l, ← hl]
    have hAlgebraMapIdentity_204 : ∀ j', e (V j' (Z.ξ l)) = algebraMap _ _ (cUImpl j' t) := fun j' => by
      rw [hV j' _ _ hy]
      simp [hX]
    have hc : V i (V j (Z.ξ l)) = V j (V i (Z.ξ l)) := by
      have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D (Z.ξ l)) (hcomm i j)
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
      exact sub_eq_zero.mp h
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← hV i _ _ (hAlgebraMapIdentity_204 j), ← hV j _ _ (hAlgebraMapIdentity_204 i), hc]

end Corollaries.GeneratedCotangent
