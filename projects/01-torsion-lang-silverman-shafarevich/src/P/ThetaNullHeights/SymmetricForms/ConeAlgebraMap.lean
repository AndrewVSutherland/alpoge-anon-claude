module
public import P.ThetaNullHeights.SymmetricForms.SubalgebraOpens

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition
open MvPolynomial Matrix Arithmetic.MatrixConditionSubmonoidSingleData

public theorem coneAlgebraMap : MatrixUpdateCondition := by
  intro g M s T R U hM _ hR _
  have hg : 0 < g := by have := hM.1; omega
  have hmem : ∀ P, T.ρ P = 0 → P ∈ T.cone.I := fun P h => by rw [← T.hRingHomEqCone]; exact h
  let algebraMapSubalgebraOpens_8 : FractionRingSubalgebraOpensCarrier g := (T.c : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_8 g ^ (g + 2))
  let V : EvenCarrier g M → Fin g → FractionRingSubalgebraOpensCarrier g :=
    fun e j => algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_9 {j} M e.1)
  have hD : ∀ E : Fin g → (coneInProof_16 T R U).E, T.ρ ((coneInProof_16 T R U).D E) =
      algebraMapSubalgebraOpens_8 * (Matrix.of fun i j => V (E i) j).det := by
    intro E
    change T.ρ (T.D (Subtype.val ∘ E)) = _
    rw [T.hAlgebraMapIdentity, subalgebraOpens_4, map_mul, RingHom.map_det, mul_assoc]
    rfl
  refine ⟨fun E₀ E => hmem _ ?_, fun E₀ i j hij => hmem _ ?_, fun a e e' => hmem _ ?_⟩
  ·
    let A₀ : Matrix (Fin g) (Fin g) (FractionRingSubalgebraOpensCarrier g) := Matrix.of fun i j => V (E₀ i) j
    let B : Matrix (Fin g) (Fin g) (FractionRingSubalgebraOpensCarrier g) := Matrix.of fun i j => V (E i) j
    have mulLeAdd : ∀ i j, (Matrix.of fun i' j' => V (Function.update E₀ j (E i) i') j') = A₀.updateRow j (B i) := by
      intro i j
      ext i' j'
      by_cases h : i' = j
      · subst h
        simp [A₀, B]
      · simp [A₀, B, updateRow_apply, Function.update_apply, h]
    have hC : T.ρ.mapMatrix (Matrix.of fun i j => (coneInProof_16 T R U).D (Function.update E₀ j (E i))) =
        algebraMapSubalgebraOpens_8 • Matrix.of fun i j => (A₀.updateRow j (B i)).det := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hD, mulLeAdd, Matrix.smul_apply, of_apply, smul_eq_mul]
    have hpowImpl : ∀ y : FractionRingSubalgebraOpensCarrier g, y ^ g = y * y ^ (g - 1) := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, RingHom.map_det, hC, det_smul, matrixEqDet_14,
      Fintype.card_fin, hD, hD]
    change (algebraMapSubalgebraOpens_8 * A₀.det) ^ g * (algebraMapSubalgebraOpens_8 * B.det) = algebraMapSubalgebraOpens_8 * A₀.det * (algebraMapSubalgebraOpens_8 ^ g * (B.det * A₀.det ^ (g - 1)))
    rw [mul_pow, hpowImpl A₀.det]
    ring
  ·
    rw [hD, Matrix.det_zero_of_row_eq hij, mul_zero]
    ext j'
    simp [Function.update_apply, hij]
  ·
    have hρ : T.ρ (∑ c, (coneInProof_16 T R U).R a e e' c * X (.inl c)) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
        (∑ c, subalgebraOpens_25 R (T.hConeEquiv a) e e' (T.hConeEquiv c) * expInProof_5 M (T.hConeEquiv c)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, coneEqAlgebraMap, T.hInlEqAlgebraMap]
    rw [hρ]
    convert map_zero (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))
    apply fEqG_16
    intro p
    have hτ : SiegelImpl (matrixInProof_68 p.1) := p.2
    have h : ∑ c', aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M)
        (expInProof M (matrixInProof_68 p.1))) (R (T.hConeEquiv a) e e' c') * expInProof M (matrixInProof_68 p.1) c' = 0 :=
      ((hR (T.hConeEquiv a) e e').2 _ hτ).1
    rw [map_sum, map_zero]
    simp only [map_mul]
    rw [Equiv.sum_comp T.hConeEquiv (fun c' => subalgebraInProof_12.valueImpl p (subalgebraOpens_25 R (T.hConeEquiv a) e e' c') *
      subalgebraInProof_12.valueImpl p (expInProof_5 M c'))]
    simp only [subalgebraEqMatrix]
    have hsum : ∑ c', subalgebraInProof_12.valueImpl p (subalgebraOpens_25 R (T.hConeEquiv a) e e' c') *
        (p.1 none * expInProof M (matrixInProof_68 p.1) c') = p.1 none ^ 4 * ∑ c', aeval (fun o : Option (CharZeroDerivationRankGermData g M) =>
          o.elim (expInProof_7 M) (expInProof M (matrixInProof_68 p.1))) (R (T.hConeEquiv a) e e' c') *
            expInProof M (matrixInProof_68 p.1) c' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by rw [subalgebraEqAeval hR p (T.hConeEquiv a) e e' c']; ring
    rw [hsum, h, mul_zero]

end Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition
