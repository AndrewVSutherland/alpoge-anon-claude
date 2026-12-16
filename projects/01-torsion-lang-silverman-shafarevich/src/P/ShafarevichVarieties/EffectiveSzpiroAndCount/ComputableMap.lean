import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ShafarevichVarieties.GoodReductionOfForms.AlgebraMapResidueFieldEqZeroFinsuppAntidiag
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.CoeffEqZeroIsHomogeneousMonomial

set_option autoImplicit false
namespace SmoothHypersurfaces.EffectiveFormImpl
open MvPolynomial SmoothHypersurfaces.submoduleMatrix_10

theorem computableMap_2 : PrimrecFactorialCondition → MvPolynomialIsHomogeneousCondition_41 → IsHomogeneousAddSubmonoidCondition := by
  intro evalEqPow cardMemIdeal
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((evalEqPow _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((evalEqPow _ _).2 a b).2.1
  have finrankEqSubmodule : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ ^ g σ := fun a b => ((evalEqPow _ _).2 a b).2.2.1
  have fa : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => (f σ).factorial := fun a => ((evalEqPow _ _).2 a a).2.2.2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have o : Computable fun _ : ℕ => 1 := Computable.const 1
  obtain ⟨N, cN, hN⟩ : ∃ N : ℕ → ℕ, Computable N ∧ ∀ σ, N σ = σ * (σ * σ + 1) ^ σ + σ := ⟨_, ad (mu i (finrankEqSubmodule (ad (mu i i) o) i)) i, fun _ => rfl⟩
  obtain ⟨M, countableMvPolynomial, hM⟩ : ∃ M : ℕ → ℕ, Computable M ∧ ∀ σ, M σ = (N σ + 1) ^ σ := ⟨_, finrankEqSubmodule (ad cN o) i, fun _ => rfl⟩
  refine ⟨fun σ => N σ + (M σ + (M σ + 1) * (M σ).factorial * σ ^ M σ), ad cN (ad countableMvPolynomial (mu (mu (ad countableMvPolynomial o) (fa countableMvPolynomial)) (finrankEqSubmodule i countableMvPolynomial))), fun σ n ln d ld d2 => ?_⟩
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin n) (MvPolynomial (FilterExpCondition_2 n) ℤ), U = ∑ α : finsuppAntidiagUniv n d, monomial α.1 (X α.1) := ⟨_, rfl⟩
  have hom : U.IsHomogeneous d := by
    rw [hU]
    exact IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (zModIff.1 α.2)
  have e₀ : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), map (val F) U = ∑ α : finsuppAntidiagUniv n d, monomial α.1 (F.coeff α.1) := fun A _ F => by
    rw [hU, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, val, eval₂Hom_X']
  have e : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ j, map (val F) (pderiv j U) = pderiv j F := fun A _ F hF j => by
    rw [← pderiv_map, e₀]
    exact congrArg _ ((zMemRange (e := d) hF).trans (if_pos rfl))
  have hXIdentity_3 : n * (n * (d - 1) + 1) ^ n ≤ σ * (σ * σ + 1) ^ σ := Nat.mul_le_mul ln ((Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.mul_le_mul ln ((Nat.sub_le d 1).trans ld))) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ln))
  have q := hN σ
  obtain ⟨s, φ, G, h1, h2, h3, h4⟩ := HasDerivAtCondition_2.mvPolynomialMemIsHomogeneous (U := fun j => pderiv j U) (m := d - 1) (N := N σ) (fun j => hom.pderiv) (by omega)
  refine ⟨⟨s, N σ, φ, G, fun A _ F hF l i => ?_, fun L _ F h0 hF smImpl => h3 L (val F) ((n * (d - 1) + 1) ^ n) (by omega) ?_⟩, Nat.le_add_right _ _, show d ≤ N σ by omega, h2,
    fun F H H1 hF l => ?_⟩
  · have := congrArg (map (val F)) (h1 l i)
    simp only [map_sum, map_mul, map_pow, map_C, map_X, e A F hF] at this
    exact this.symm
  · simp only [e L F hF]
    exact cardMemIdeal n (d - 1) L _ (by omega) (fun j => hF.pderiv) fun i =>
      idealMembership h0 hF i fun k _ ψ a b => congrFun (smImpl k (ψ.comp C) (ψ ∘ X) ((ev ψ F).trans a) fun j => (ev ψ _).trans (b j)) i
  have H0 : 0 ≤ H := zero_le_one.trans H1
  obtain ⟨a, b⟩ := h4 (val F) (d * H) (M σ) (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) H1)
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ln).trans_eq (hM σ).symm) (HasDerivAtCondition_2.aevalEqPolynomial hom _ H0 fun α => by
      rw [← coeff_map, e₀, Finset.sum_coe_sort _ fun α => monomial α (F.coeff α)]
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs
      exacts [hF α, by rwa [norm_zero]]) l
  exact ⟨HasDerivAtCondition_2.fin H1 ld (Nat.le_add_left _ _) (k := 1) (le_add_of_nonneg_left (Nat.cast_nonneg _)) (a.trans_eq (one_mul _).symm),
    fun i j β => HasDerivAtCondition_2.fin H1 ld (Nat.le_add_left _ _) (le_add_of_nonneg_right zero_le_one) (b i j β)⟩
end SmoothHypersurfaces.EffectiveFormImpl
