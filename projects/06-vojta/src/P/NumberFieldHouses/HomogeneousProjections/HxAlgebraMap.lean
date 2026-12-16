import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.HomogeneousProjections.CastNeZeroOut

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open D (MatrixDetCondition wittVector notAlgebraicIndependent isReducedIdeal isTranscendenceBasisEqTrdeg mvPolynomialRename_2 coeffInProof_7 arithmeticInProof_107)

namespace IntermediateFieldModelCondition

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem wittVectorIdentity_146 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) (i : ℕ) :
    mvPolynomialRename_2 K (analyticAtMatrix p K a N G i) = (wittVector_46 p K a N G m0 0).coeff i := by
  have h : mvPolynomialRename_2 K (analyticAtMatrix p K a N G i) = (WittVector.map (mvPolynomialRename_2 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_125 a N G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (mvPolynomialRename_2 K).toRingHom ∘ wittVector p K = aevalIdentity p notAlgebraicIndependent K ∘ arithmeticInProof_107 :=
    funext fun j => D.wittVectorEqAevalIdentity_6 j
  rw [h, MvPolynomial.eval₂_comp_left, D.wittVectorIdentity_89, hu, wittVector_46, ← MvPolynomial.eval₂_rename]
  rfl

theorem coeffEqMvPolynomial_8 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    (wittVector_46 p K a N G m0 1).coeff 0 = MvPolynomial.C (isReducedIdeal m0) -
      (MvPolynomial.X (isTranscendenceBasisEqTrdeg 3 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0) + MvPolynomial.X (isTranscendenceBasisEqTrdeg 4 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)) := by
  have hc : ∀ x : WittVector p (idealMvPowerSeries K notAlgebraicIndependent), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : matrixZMod a N G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittVector_46, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

theorem mvPolynomialEqZero_100 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (matrixZMod a N G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (coeffInProof_7 ζ) (analyticAtMatrix p K a N G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (coeffInProof_7 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* MatrixDetCondition K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (coeffInProof_7 ζ) (analyticAtMatrix p K a N G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (coeffInProof_7 ζ)) (wittVector p K j)) (mvPolynomialInProof_125 a N G)).coeff i := by
    rw [analyticAtMatrix, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ arithmeticInProof_107) (mvPolynomialInProof_125 a N G) = 0 := by
    rw [← MvPolynomial.eval_rename]
    exact hζ
  have e3Impl := D.wittVectorIdentity_74 2 (mvPolynomialInProof_125 a N G)
    (fun j => WittVector.map (MvPolynomial.eval (coeffInProof_7 ζ)) (wittVector p K j)) (ζ ∘ arithmeticInProof_107) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [D.wittVector, coeffInProof_7]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, e3Impl, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end surjectiveEqCoeff

theorem mvPolynomialMemRestrictSupportIffMem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ) (w : Fin 3 × Fin 2 → ℕ) (c : ℝ)
    (hω : ∀ v : Fin 3 × Fin 2, ω (arithmeticInProof_107 v.1) * natDegreeBound p (isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) ≤ (w v : ℝ) / c)
    {e : ℕ} {P : MatrixDetCondition K} (hP : P.IsWeightedHomogeneous w e) :
    mvPolynomialRename_2 K P ∈ submoduleDep p notAlgebraicIndependent K ω ((e : ℝ) / c) := by
  rw [submoduleDep, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, asIdealEqP, D.finsuppIdentity_6, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem mulIdentity_812 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (hN : (N : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a N (arithmeticInProof_107 v.1) * natDegreeBound p (isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) = (subMembership (subMembership_5 a N) p v : ℝ) / (p * (2 * N)) := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, subMembership_5, subMembership, arithmeticInProof_107, isTranscendenceBasisEqTrdeg, natDegreeBound] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem mulBoundInProof_191 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (hN : 1 ≤ N) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (arithmeticInProof_107 v.1) * natDegreeBound p (isTranscendenceBasisEqTrdeg (arithmeticInProof_107 v.1) v.2) ≤ (subMembership (subMembership_5 a N) p v : ℝ) / p := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < p := lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)
  have h0 : ∀ l, natDegreeBound p (isTranscendenceBasisEqTrdeg l 0) = 1 / p := fun l => by
    simp only [natDegreeBound, isTranscendenceBasisEqTrdeg, D.notAlgebraicIndependent, Fin.val_zero, zero_add, pow_one]; field_simp
  have h1 : ∀ l, natDegreeBound p (isTranscendenceBasisEqTrdeg l 1) = 1 := fun l => by
    simp only [natDegreeBound, isTranscendenceBasisEqTrdeg, D.notAlgebraicIndependent, Fin.val_one]; field_simp
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [subMembership_5, subMembership, arithmeticInProof_107, h0, h1] <;>
    first | done | (rw [div_le_div_iff_of_pos_right hpos]; nlinarith) | nlinarith |
      (rw [le_div_iff₀ hpos]; nlinarith) | (rw [leDivIff hpos]; nlinarith) |
      (field_simp; nlinarith)

end IntermediateFieldModelCondition

open IntermediateFieldModelCondition in
theorem hxAlgebraMap : IntermediateFieldModelCondition := by
  intro p _ K _ a N G m0 ζ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun i _ => wittVectorIdentity_146 a N G m0 i, coeffEqMvPolynomial_8 a N G m0, D.mvPolynomialIdentity_302 ζ,
    fun h i hi => mvPolynomialEqZero_100 a N G m0 ζ h i hi, fun ha hN e P hP => ⟨?_, ?_⟩, D.grpOverEqMvPolynomial⟩
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact mvPolynomialMemRestrictSupportIffMem _ _ _ (fun      v => (mulIdentity_812 a N p hp hN' v).le) hP
  · exact mvPolynomialMemRestrictSupportIffMem _ _ _ (mulBoundInProof_191 a N p hp ha hN) hP

end Arithmetic.IntegralPoints
