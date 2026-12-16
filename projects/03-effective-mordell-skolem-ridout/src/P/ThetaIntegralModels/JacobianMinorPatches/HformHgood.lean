module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

namespace GenData

variable (π : GenData F B)

private def iteratedPreimageCoord_4 :
    iteratedPreimage B F.coord F.order →ₗ[B] (Fin g → F.carrierInProof_4) × Fin g × F.SubfieldWittVectorCondition → B where
  toFun s l := π.form l.2.2
    ⟨_, π.denCoord.fieldMemIteratedPreimage F.valueNeZero_16 l.1 l.2.1 F.origin s.2⟩
  map_add' s t := by
    ext l
    rw [Pi.add_apply, ← map_add]
    congr 1
    ext
    simp [add_div, mul_add]
  map_smul' b s := by
    ext l
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp [smul_div_assoc]

private theorem coordEqZero_2 :
    π.iteratedPreimageCoord_4 ⟨F.coord F.origin ^ F.order, powMemIteratedPreimage _ _ _⟩ = 0 := by
  ext l
  refine (congrArg (π.form l.2.2) (Subtype.ext ?_)).trans (map_zero _)
  simp [div_self (pow_ne_zero F.order (F.valueNeZero_16 F.origin))]

private theorem matrixEqZero_171 (s : Fin (F.rank + 1) → iteratedPreimage B F.coord F.order)
    (γ : Fin (F.rank + 1) → (Fin g → F.carrierInProof_4) × Fin g × F.SubfieldWittVectorCondition) :
    (Matrix.of fun i j => π.iteratedPreimageCoord_4 (s j) (γ i)).det = 0 := by
  have : IsDomain B := π.injective.isDomain (algebraMap B K)
  let one : iteratedPreimage B F.coord F.order := ⟨F.coord F.origin ^ F.order, powMemIteratedPreimage _ _ _⟩
  have hDepPos_3 : ¬LinearIndependent B fun k => Option.elim k one s := fun h => by
    have := h.cardinal_le_rank.trans π.rank_le
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  have hsum : ∑ j, c (some j) • π.iteratedPreimageCoord_4 (s j) = 0 := by
    have honeImpl : π.iteratedPreimageCoord_4 one = 0 := π.coordEqZero_2
    have h1 : π.iteratedPreimageCoord_4 (c none • Option.elim none one s) = 0 := by
      rw [map_smul]
      exact (congrArg _ honeImpl).trans (smul_zero _)
    have := congrArg π.iteratedPreimageCoord_4 hc
    rw [Fintype.sum_option, map_add, h1, zero_add, map_sum] at this
    simpa only [map_smul, Option.elim, map_zero] using this
  have hNeInProof : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have h0Impl : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply π.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, h0Impl, one, Algebra.smul_def, F.valueNeZero_16] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (h0Impl j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNeInProof, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsum (γ i)

end GenData

private theorem submoduleEqTop_42 {M : Type} [AddCommGroup M] [Module B M] :
    Submodule.span T (Set.range fun s : M => (1 : T) ⊗ₜ[B] s) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x with
  | tmul a s =>
    rw [show a ⊗ₜ[B] s = a • ((1 : T) ⊗ₜ[B] s) by rw [smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private theorem orderIffLinearMap {π : GenData F B} {𝒟 : OrderCoordCarrier F B T} (hgood : OriginOrderCondition F B T)
    (hstdImpl : π.BaseAlgebraMapCondition 𝒟) (z : T ⊗[B] submoduleLeSum B F.coord) :
    z ∈ 𝒟.specialisesLeLogHeight F.order ↔ z ∈ LinearMap.range (iteratedPreimageCoord F B T F.order) := by
  obtain ⟨-, -, -, hchart, valuationWithZero_4, -⟩ := hstdImpl
  rw [← (hgood.2.2.2.2 F.order le_rfl).2 z]
  change (∀ c, 𝒟.pole c ^ F.order * z ∈ 𝒟.chartImpl c) ↔ _
  simp only [hchart, valuationWithZero_4]

theorem hformHgood_3 : RankConditionCondition_3 := by
  intro hform R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hgood hstdImpl hmarkImpl z γ
  have hmem : ∀ t, iteratedPreimageCoord F B T F.order t ∈ 𝒟.specialisesLeLogHeight F.order := fun t =>
    (orderIffLinearMap hgood hstdImpl _).2 ⟨t, rfl⟩
  let v : T ⊗[B] iteratedPreimage B F.coord F.order →ₗ[T] Fin (F.rank + 1) → T :=
    LinearMap.pi fun i => μ.form (γ i) ∘ₗ 𝒟.formsInProof ∘ₗ
      (iteratedPreimageCoord F B T F.order).codRestrict _ hmem
  let Φ := (Matrix.detRowAlternating (n := Fin (F.rank + 1)) (R := T)).compLinearMap v
  have hΦ : Φ.toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (g := fun _ s => (1 : T) ⊗ₜ[B] s)
      (fun _ => submoduleEqTop_42) fun s => ?_
    have hvImpl : ∀ j i, v ((1 : T) ⊗ₜ[B] s j) i =
        algebraMap B T (π.iteratedPreimageCoord_4 (s j) (γ i)) := fun j i =>
      hform R K g F B T π 𝒟 μ hstdImpl hmarkImpl (s j) _ (LinearMap.baseChange_tmul _ _ _)
        (γ i).1 (γ i).2.1 (γ i).2.2
    change (Matrix.of fun j i => v ((1 : T) ⊗ₜ[B] s j) i).det = 0
    simp_rw [hvImpl]
    rw [← Matrix.det_transpose]
    refine ((RingHom.map_det (algebraMap B T) _).symm.trans ?_).trans (map_zero (algebraMap B T))
    exact congrArg _ (π.matrixEqZero_171 s γ)
  choose t ht using fun j => (orderIffLinearMap hgood hstdImpl _).1 (z j).2
  have hz : ∀ j, (iteratedPreimageCoord F B T F.order).codRestrict _ hmem (t j) = z j := fun j =>
    Subtype.ext (ht j)
  rw [← Matrix.det_transpose]
  refine Eq.trans ?_ (congrArg (fun φ => φ t) hΦ)
  change _ = (Matrix.of fun j i => v (t j) i).det
  congr 1
  ext j i
  simp [v, hz]

end Arithmetic.AbelianHeights.MinorPatches
