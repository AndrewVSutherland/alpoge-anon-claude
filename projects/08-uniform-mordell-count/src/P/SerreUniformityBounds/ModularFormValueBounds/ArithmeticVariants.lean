module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition3
public import P.SerreUniformityBounds.ModularFormValueBounds.TorsionPointsRange

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries Matrix
open scoped MatrixGroups Classical

namespace NumberFieldPrimeCondition_24

variable {p : ℕ} [Fact p.Prime]

theorem univIdentity_40 {M : Type*} [AddCommMonoid M] {H : Subgroup SL(2, ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ H) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ Finset.univ.filter (· ∈ H), h (n * g) = ∑ n ∈ Finset.univ.filter (· ∈ H), h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn hg)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn (H.inv_mem hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)

end NumberFieldPrimeCondition_24

open NumberFieldWeierstrassCurveCondition_46 NumberFieldPrimeCondition_24 in
theorem arithmeticVariants_23 : Arithmetic.Variants.ModularFormHeights.NumberFieldPrimeCondition_24 := by
  intro F _ _ p _ ρ H ι f ζ hW hζ hσ
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_6 ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with hLogIdentity_4
  choose c hcKImpl hc using derivationEqAlgebraMap (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ Finset.univ.filter (· ∈ H), ∑ y, (∏ i, c m (x i) (y i)) * h y
  have hZImpl : ∀ h x, ι (Z h x) =
      ∑ m ∈ Finset.univ.filter (· ∈ H), zMod_13 ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, zMod_13, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ hRingHomIdentity_4 x
    have cardInProof_127 : ∀ a ∈ K, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hRingHomIdentity_4 a ha
    obtain ⟨g, hMulEqMulNonneg, hfg⟩ := hσ σ (cardInProof_127 ζ (IntermediateField.mem_adjoin_simple_self F ζ))
    have hLocEqZ : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => cardInProof_127 _ (hcKImpl _ _ _)
    apply ι.injective
    rw [hLocEqZ, hZImpl, hZImpl]
    simp_rw [hfg]
    rw [show (fun y => zMod_13 ρ g (fun y => ι (f y)) y) = zMod_13 ρ g (fun y => ι (f y)) from rfl]
    simp_rw [zModIdentity_45]
    exact univIdentity_40 hMulEqMulNonneg (fun m => zMod_13 ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [hZImpl]
  simp only [zMod_56, Finset.sum_apply]

end Arithmetic.Variants.ModularFormHeights
