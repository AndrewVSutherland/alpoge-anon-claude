module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

private theorem powIdentity_622 {B K : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (D : Derivation B K K) (d : ℤ) (v : K) : D (2 ^ d * v) = 2 ^ d * D v := by
  simpa using map_ratCast_smul D K K ((2 : ℚ) ^ d) v

private theorem scaleEqOrigin {R K B : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : OpenFrameMemberRedData R K g} [CommRing B] [Algebra B K] (a : F.carrierInProof_3) :
    F.scale ((valInvSubtype B F.valueNeZero_16 F.origin a : submoduleLeSum B F.coord) : K) =
      2 ^ (0 : ℤ) * ((valInvSubtype B F.valueNeZero_16 F.origin a : submoduleLeSum B F.coord) : K) := by
  simp [valInvSubtype, F.hScaleEqCoord]

private theorem scaleEqDerivation {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    {g : ℕ} {F : OpenFrameMemberRedData R K g} {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (hL : ScaleAlgebraMapCondition) {π : GenData F B}
    {𝒟 : OrderCoordCarrier F B T} (hs : π.BaseAlgebraMapCondition 𝒟) (i : Fin g) {d : ℤ} {v : submoduleLeSum B F.coord}
    (hvImpl : F.scale v = 2 ^ d * (v : K)) :
    F.scale (𝒟.derivationInProof_7 i v : K) = 2 ^ (d + integerNatural F i) * (𝒟.derivationInProof_7 i v : K) := by
  obtain ⟨hm, hf⟩ := hL R K g F B π
  have hg : 1 ≤ g := i.pos
  have key : F.scale (algebraMap B K (π.expBound i)) * F.scale (𝒟.derivationInProof_7 i v : K) =
      2 ^ (((F.integerInProof_2 + (g - 1) * F.naturalInProof_5 : ℕ) : ℤ) + d) *
        (algebraMap B K (π.expBound i) * 𝒟.derivationInProof_7 i v) := by
    rw [← map_mul, hs.2.2.2.2.2.2, hf, hvImpl, powIdentity_622, ← hs.2.2.2.2.2.2,
      zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  by_cases h0 : (i : ℕ) = 0
  · have hw : π.expBound i = 1 := by simp [GenData.expBound, arithmeticAbelianHeights_10, h0]
    rw [hw, map_one, map_one, one_mul, one_mul] at key
    rw [key]
    simp only [integerNatural, h0, ↓reduceIte]
    congr 2
    push_cast [Nat.cast_sub hg]
    ring
  · have hw : π.expBound i = π.denCoord.minor π.base := by simp [GenData.expBound, arithmeticAbelianHeights_10, h0]
    have hNeInProof : algebraMap B K (π.expBound i) ≠ 0 := hw ▸ (π.isUnitDenCoord.map _).ne_zero
    have hw' : algebraMap B K (π.expBound i) = algebraMap R K (F.minor π.base) := by
      rw [hw, π.evalIdentity_15, ← IsScalarTower.algebraMap_apply]
    rw [hw', hm] at key
    rw [hw'] at hNeInProof
    refine mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (F.integerInProof_2 + g * F.naturalInProof_5) two_ne_zero) hNeInProof) ?_
    have e : ((F.integerInProof_2 + (g - 1) * F.naturalInProof_5 :          ℕ) : ℤ) + d =
        ((F.integerInProof_2 + g * F.naturalInProof_5 : ℕ) : ℤ) + (d        + integerNatural F i) := by
      simp only [integerNatural, h0, ↓reduceIte]
      push_cast [Nat.cast_sub hg]
      ring
    rw [key, e, zpow_add₀ two_ne_zero, zpow_natCast]
    ring

theorem twistTensorProduct : ArithmeticAbelianHeightsCondition_390 := by
  intro hL hT R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ Γ t σ hs hΓ hσ
  obtain ⟨γ, hγ⟩ := Γ.twist _ (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom
    (Units.map (algebraMap T (T ⊗[B] submoduleLeSum B F.coord)).toMonoidHom t)
  have hγ' (d : ℤ) (v : submoduleLeSum B F.coord) (hvImpl : F.scale v = 2 ^ d * (v : K)) :
      γ v = ((t ^ d : Tˣ) : T) ⊗ₜ[B] v := by
    rw [hγ d v ((hΓ.2 d v).2 hvImpl), ← map_zpow, Units.coe_map]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hcompat : ((algebraMap T (T ⊗[B] submoduleLeSum B F.coord)).comp σ).comp (algebraMap B T) =
      γ.comp (algebraMap B (submoduleLeSum B F.coord)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => ?_)
    obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
    simp only [RingHom.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : ((algebraMap B (submoduleLeSum B F.coord) (algebraMap R B (c d)) : submoduleLeSum B F.coord) :
        K) = algebraMap R K (c d) := (IsScalarTower.algebraMap_apply R B K (c d)).symm
    rw [hσ d (c d) (hc d), hγ' d _ (by rw [hx, zpow_natCast]; exact hc d),
      Algebra.algebraMap_eq_smul_one (A := submoduleLeSum B F.coord), tmul_smul,
      smul_tmul', Algebra.smul_def, zpow_natCast]
    simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
  obtain ⟨ψ, hψ⟩ := hT B T (submoduleLeSum B F.coord) _
    ((algebraMap T _).comp σ) γ fun b => RingHom.congr_fun hcompat b
  have evalEqNatDegree (d : ℤ) (r : T) (v : submoduleLeSum B F.coord) (hvImpl : F.scale v = 2 ^ d * (v : K)) :
      ψ (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * σ r) ⊗ₜ v := by
    simp [hψ, hγ' d v hvImpl, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  have hu (u : (T ⊗[B] submoduleLeSum B F.coord)ˣ) : ψ u = (Units.map ψ.toMonoidHom u : _) := rfl
  have hfix (a : F.carrierInProof_3) : Units.map ψ.toMonoidHom (coordInProof_4 F B T a) = coordInProof_4 F B T a :=
    Units.ext <| by
      change ψ (1 ⊗ₜ[B] (valInvSubtype B F.valueNeZero_16 F.origin a : submoduleLeSum B F.coord)) = 1 ⊗ₜ[B] _
      rw [evalEqNatDegree 0 1 _ (scaleEqOrigin a)]
      simp
  have halg (r : T) : ψ (algebraMap T _ r) = algebraMap T _ (σ r) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using evalEqNatDegree 0 r 1 (by simp)
  have hfieldImpl (i : Fin g) (s : T) (v : submoduleLeSum B F.coord) :
      𝒟.field i (s ⊗ₜ v) = s ⊗ₜ 𝒟.derivationInProof_7 i v := by
    have e (w : submoduleLeSum B F.coord) : s ⊗ₜ[B] w = s • 𝒟.red w := by
      rw [hs.2.1, smul_tmul', smul_eq_mul, mul_one]
    rw [e, Derivation.map_smul, 𝒟.hFieldEqRed, ← e]
  refine ⟨{ mvPolynomialInProof_36 := σ
            onFun := ψ
            matrix := Matrix.diagonal fun i => ((t ^ (-integerNatural F i) : Tˣ) : T)
            hOnFunEqAlgebraMap := halg
            hChartMembership_3 := fun c z hz => ?_
            hOnFunEqPole := fun c => by rw [hs.2.2.2.2.1 c, hu, map_inv, hfix]
            hFieldEqMatrix := fun i z => ?_ }, rfl, evalEqNatDegree, rfl⟩
  · rw [hs.2.2.2.1] at hz ⊢
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hu, map_mul, map_inv, hfix, hfix]
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap r => exact halg r ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact (map_add ψ x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul ψ x y).symm ▸ mul_mem hx hy
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r v =>
      have hvImpl : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := Γ.hAddSubgroupEqTop ▸ trivial
      induction hvImpl using AddSubgroup.closure_induction with
      | mem v hvImpl =>
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hvImpl
        have hd' := (hΓ.2 d v).1 hd
        rw [evalEqNatDegree d r v hd', hfieldImpl, hfieldImpl, evalEqNatDegree _ r _ (scaleEqDerivation hL hs i hd'),
          smul_tmul', smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
          neg_add_cancel_comm_assoc]
      | zero => simp
      | add v w _ _ hvImpl hw => simp only [tmul_add, map_add, smul_add, hvImpl, hw]
      | neg v _ hvImpl => simp only [tmul_neg, map_neg, smul_neg, hvImpl]

end Arithmetic.AbelianHeights.MinorPatches
