module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

@[expose] public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

private theorem tEqSum {B T M ι : Type} [CommRing B] [CommRing T] [Algebra B T]
    [AddCommGroup M] [Module B M] [Fintype ι] (l : ι → M →ₗ[B] B) (s : ι → M)
    (hs : ∀ m, m = ∑ i, l i m • s i) (t : T ⊗[B] M) :
    t = ∑ i, algebraTensorModuleRid B T (l i) t • ((1 : T) ⊗ₜ[B] s i) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    conv_lhs => rw [hs m, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algebraTensorModuleRid, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, smul_tmul', smul_eq_mul, mul_one, smul_tmul]
  | add t t' ht ht' =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ht, ← ht']

private theorem isUnitExpBound {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : OpenFrameMemberRedData R K g} {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : GenData F B) (i : Fin g) : IsUnit (π.expBound i) := by
  unfold GenData.expBound arithmeticAbelianHeights_10
  split_ifs
  exacts [isUnit_one, π.isUnitDenCoord]

theorem hgoodHchart : ArithmeticAbelianHeightsCondition_308 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hgood hstdImpl hμ
  classical
  obtain ⟨-, -, -, hchart, valuationWithZero_4, -, -⟩ := hstdImpl
  obtain ⟨s, hs⟩ := π.hIteratedPreimageEqForm
  have hsecImpl : ∀ z, z ∈ 𝒟.specialisesLeLogHeight (F.order + 2) ↔
      z ∈ LinearMap.range (iteratedPreimageCoord F B T (F.order + 2)) := fun z => by
    rw [← (hgood.2.2.2.2 (F.order + 2) (by omega)).2 z]
    change (∀ c, 𝒟.pole c ^ (F.order + 2) * z ∈ 𝒟.chartImpl c) ↔ _
    simp only [valuationWithZero_4, hchart]
  have idealSpan_48 : ∀ ω : Fin g → T ⊗[B] submoduleLeSum B F.coord,
      ω ∈ 𝒟.formsImpl ↔ ∀ i, ω i ∈ LinearMap.range (iteratedPreimageCoord F B T (F.order + 2)) := fun ω => by
    simp [BaseRedAlgebraMapOnFunData.formsImpl, Submodule.mem_pi, hsecImpl]
  have hMatrixGt := (hF B K _ _ g F.coord π.denCoord π.injective).2.2.1 π.base
  have hform : ∀ (ω : 𝒟.formsImpl) j l t, iteratedPreimageCoord F B T _ t =
      algebraMap B T (π.expBound j) • (ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) j →
      μ.form (π.base, j, l) ω = algebraTensorModuleRid B T (π.form l) t := fun ω j l t ht =>
    hμ.2 _ _ _ _ _ <| by
      rw [ht, smul_smul, ← map_mul, Finset.sum_eq_single j]
      · simp [GenData.aevalEqZero_4]
      · intro i _ hij
        simp [GenData.aevalEqZero_4, hMatrixGt, hij]
      · simp
  let c : Fin g → T := fun j => ((((isUnitExpBound π j).map (algebraMap B T)).unit)⁻¹ : Tˣ)
  have hc : ∀ j, c j * algebraMap B T (π.expBound j) = 1 := fun j =>
    ((isUnitExpBound π j).map (algebraMap B T)).val_inv_mul
  let Φ : Fin g → T ⊗[B] iteratedPreimage B F.coord (F.order + 2) →ₗ[T] Fin g → T ⊗[B] submoduleLeSum B F.coord :=
    fun j => LinearMap.single T _ j ∘ₗ iteratedPreimageCoord F B T _
  have hΦ : ∀ j t, Φ j t ∈ 𝒟.formsImpl := fun j t => (idealSpan_48 _).2 fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Φ]
    · simp [Φ, hij]
  let ω : (Fin g → F.carrierInProof_4) × Fin g × F.SubfieldWittVectorCondition → 𝒟.formsImpl := fun e =>
    if e.1 = π.base then c e.2.1 • ⟨_, hΦ e.2.1 (1 ⊗ₜ s e.2.2)⟩ else 0
  refine ⟨ω, fun η => ?_⟩
  have ht : ∀ j, ∃ t, iteratedPreimageCoord F B T _ t =
      algebraMap B T (π.expBound j) • (η : Fin g → T ⊗[B] submoduleLeSum B F.coord) j := fun j =>
    (idealSpan_48 _).1 (𝒟.formsImpl.smul_mem (algebraMap B T (π.expBound j)) η.2) j
  choose t ht using ht
  have hj : ∀ j, ∑ l, μ.form (π.base, j, l) η • (ω (π.base, j, l) : Fin g → _) =
      Pi.single j ((η : Fin g → T ⊗[B] submoduleLeSum B F.coord) j) := fun j => by
    simp only [ω, ↓reduceIte, hform η j _ _ (ht j), Submodule.coe_smul, smul_comm _ (c j),
      ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun l _ => (Φ j).map_smul _ _, ← map_sum,
      ← tEqSum _ _ hs]
    simp only [Φ, LinearMap.comp_apply, LinearMap.single_apply, ht, ← Pi.single_smul, smul_smul,
      hc, one_smul]
  ext1
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single π.base fun E hE => by simp [ω, hE],
    Fintype.sum_prod_type, Submodule.coe_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hj, Finset.univ_sum_single]

end Arithmetic.AbelianHeights.MinorPatches
