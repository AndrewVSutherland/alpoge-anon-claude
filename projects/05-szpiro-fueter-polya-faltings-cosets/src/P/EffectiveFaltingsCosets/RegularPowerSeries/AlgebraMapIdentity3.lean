module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.RegAt

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r) {carrierInProof_17 : Type}
  {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ)

private theorem sumIdentity_825 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {m : Type*} (s : Finset m) (δ : m → Derivation R A A) (y : A) :
    (∑ i ∈ s, δ i) y = ∑ i ∈ s, δ i y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem IsAlgClosedCharZeroCondition_2.sumIdentity_261 {m : Type} [Fintype m] (a : Fin ω.g) (u : m → Z.K)
    (δ : m → Derivation ℚ Z.K Z.K) :
    Z.natDegreeIdentity ω a (∑ i, u i • δ i) = ∑ i, u i * Z.natDegreeIdentity ω a (δ i) := by
  simp only [IsAlgClosedCharZeroCondition_2.natDegreeIdentity, sumIdentity_825, Derivation.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {o : Fin (r + 1)} {ι F : Type} [Field F] [Algebra k F] {T : Type} [Fintype T]
  {w : ι → MvPowerSeries T F} {pointSubmodule : Fin (r + 1) → ι}
  {e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)} {m : Type} [Fintype m]

theorem sumEqAlgebraMap_3 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (δ i y) = algebraMap _ _ (∑ t, b i t * MvPowerSeries.pderiv t Y))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e ((∑ i, u i • δ i) y) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * MvPowerSeries.pderiv t Y) := by
  have key : ∀ i, e ((u i • δ i) y) =
      algebraMap _ _ (U i * ∑ t, b i t * MvPowerSeries.pderiv t Y) := by
    intro i
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hu, hδ i y Y hy, map_mul]
  rw [sumIdentity_825, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem sumEqAlgebraMap_5 {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i a, e (Z.natDegreeIdentity ω a (δ i)) = algebraMap _ _ (∑ t, b i t * mvPowerSeries_9 ω o w pointSubmodule a t))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    (a : Fin ω.g) :
    e (Z.natDegreeIdentity ω a (∑ i, u i • δ i)) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * mvPowerSeries_9 ω o w pointSubmodule a t) := by
  have key : ∀ i, e (u i * Z.natDegreeIdentity ω a (δ i)) =
      algebraMap _ _ (U i * ∑ t, b i t * mvPowerSeries_9 ω o w pointSubmodule a t) := by
    intro i
    rw [map_mul, hu, hδ, map_mul]
  rw [IsAlgClosedCharZeroCondition_2.sumIdentity_261, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable [DecidableEq T] {ν : Fin Z.n ≃ T}

theorem algebraMapIdentity_185
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (s : Fin Z.n) {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e (Z.D s y) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * MvPowerSeries.pderiv t Y) := by
  rw [hmaxIdx s y Y hy]
  simp [ite_mul]

theorem algebraMapIdentity_240
    (hform : ∀ a s, e (Z.natDegreeIdentity ω a (Z.D s)) = algebraMap _ _ (mvPowerSeries_9 ω o w pointSubmodule a (ν s)))
    (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.natDegreeIdentity ω a (Z.D s)) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * mvPowerSeries_9 ω o w pointSubmodule a t) := by
  rw [hform a s]
  simp [ite_mul]

end Corollaries.GeneratedCotangent
