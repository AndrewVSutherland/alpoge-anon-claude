module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition3

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace ArithmeticVariantsCondition_87

private def discrInProof (m : ℕ) : ℕ := 2 ^ m

private lemma powLePowRightLe_2 (m : ℕ) (h : 5 ≤ m) : 20 ≤ discrInProof m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma corollariesBound_2 : 20 ≤ corollariesInProof_4 := powLePowRightLe_2 (2 ^ 160) (by norm_num)

private lemma mulIdentity_1518 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    zMod_56 ρ S (fun y => c * φ y) x = c * zMod_56 ρ S φ x := by
  simp only [zMod_56, zMod_13, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma mulIdentity_1038 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    zMod_56 ρ S (fun y => φ y * c) x = zMod_56 ρ S φ x * c := by
  simp only [zMod_56, zMod_13, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end ArithmeticVariantsCondition_87

open ArithmeticVariantsCondition_87 in
theorem hTypeHcompat : ArithmeticVariantsCondition_87 := by
  intro wittVector_117 hTypeInProof_27 hTypeInProof_24 hTypeInProof_26 hTypeInProof_25 sumElimInProof_5 hTypeInProof_23 hTypeInProof_21 hquotInProof hMod hInt naturalInProof_50 hTypeInProof_20
    F _ _ W p n s k _ κ ρ H ι τ μ f ζ hΔ hFieldTermLeMul hType hκ hρ hμ hf hζ hMem_20 hNeInProof
  have memComplSingletonIff : 20 ≤ p := corollariesBound_2.trans hFieldTermLeMul
  obtain ⟨L, _, _, _, complexInProof_27, z, hcyc, hcompat, hz⟩ := wittVector_117 F p ρ H ι f ζ hρ hζ hMem_20
  have hfunImpl : (fun y => ι (f y)) = fun y => μ ^ k * dualInProof κ s τ y := funext hf
  have hcoord : AlgebraMapZModCondition W p s k κ ρ (Finset.univ.filter (· ∈ H)) z := by
    refine ⟨complexInProof_27, τ, μ, ?_, fun x => ?_⟩
    · rw [hcompat, hcompat]
      exact hμ
    · rw [hz x, hfunImpl, mulIdentity_1518]
  obtain ⟨x, hx⟩ : ∃ x, zMod_56 ρ (Finset.univ.filter (· ∈ H)) (expInProof_4 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero, hfunImpl, mulIdentity_1518] at h1
    have h2 : zMod_56 ρ (Finset.univ.filter (· ∈ H)) (dualInProof κ s τ) x =
        zMod_56 ρ (Finset.univ.filter (· ∈ H)) (expInProof_4 κ τ) x * ModularForm.eta τ ^ s :=
      mulIdentity_1038 ρ _ _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have onePointData := hTypeInProof_24 hInt (hTypeInProof_27 hMod (hTypeInProof_25 hMod))
  have haveILimUnder := hTypeInProof_26 hMod naturalInProof_50 hTypeInProof_20 (hTypeInProof_25 hMod) sumElimInProof_5 hTypeInProof_23 hTypeInProof_21 hquotInProof
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => onePointData F W p n s k κ ρ _ L z hΔ memComplSingletonIff hType hκ hρ hcyc hcoord w x,
    fun σ => haveILimUnder F W p n s k κ ρ _ L z hΔ hFieldTermLeMul hType hκ hρ hcoord σ x⟩

end Arithmetic.Variants.ModularFormHeights
