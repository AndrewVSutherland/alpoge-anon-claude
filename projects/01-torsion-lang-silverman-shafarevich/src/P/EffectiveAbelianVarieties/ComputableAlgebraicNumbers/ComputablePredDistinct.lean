import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.RangeSumCondition
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ExistsSubalgebraMatrixKeyPrime
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.AlgebraicNumbersIffGen

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory Polynomial ComputableAlgebraicNumbers.affineHeightIdeal

attribute [local irreducible] Computable

variable [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass]

theorem computablePredGtGetD_2 : ComputablePred fun x : ((((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers) × ℕ) × ℕ =>
    RangeSumCondition x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 x.1.1.2 (fun L B => (x.1.1.1.2.getD L []).getD B 0) x.1.2 x.2 := by
  unfold RangeSumCondition rangeSum_2 castLEInProof_3 castLEInProof_2
  exact computablePredIdentity (by fun_prop) (by fun_prop)

theorem computablePredDistinct : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧
    x.1.2.1 ∣ x.1.2.2 ∧ AlgebraicNumbersValuationIdentity (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (finProdFinEquivFinFunctionFinEquiv l) []).getD (finProdFinEquivFinFunctionFinEquiv b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := nDvdRangeSum
  obtain ⟨e, he⟩ := AlgebraicNumberSetting.existsSubalgebraMatrixKeyPrime PrimcodableAlgebraicNumbersClass.add PrimcodableAlgebraicNumbersClass.mul
  obtain ⟨R, hR, mem⟩ := ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff
  let y (x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) : List AlgebraicNumbers := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (rangeSum_2 (x.1.2.1 * x.1.2.2) x.1.1 (castLEInProof_3 x.1.2.2 x.1.1 j) (castLEInProof_2 x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y rangeSum_2 castLEInProof_3 castLEInProof_2
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    computablePredGt_2 (computablePredIdentity (by fun_prop) (.const 1)) (computablePredGt_3 (computablePredInProof (computablePredIdentity (by fun_prop) (.const 1)) (computablePredIdentity .snd (.const 0))) (by fun_prop))
  have null := computablePredGt (subfieldInProof_13.computablePredGtGetD he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          RangeSumCondition x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine computablePredGt_3 ?_ (by fun_prop)
    refine computablePredGt_3 ?_ (by fun_prop)
    exact computablePredGtGetD_2
  have some {P : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers → Prop} (k : ComputablePred P) := computablePredGt_4 (r := fun x ζ => P (x, ζ)) k
    (l := fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => R (2 * x.1.2.2 ^ 2)) (by fun_prop)
  have c₁ : Computable fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.1 := by fun_prop
  have c₂ : Computable fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.2 := by fun_prop
  refine (computablePredGt_2 (computablePredIdentity c₂ (.const 0)).not (computablePredGt_2 (powerSeriesIff (.const 8) c₁) (computablePredGt_2 (powerSeriesIff c₁ c₂)
    (some (computablePredGt_2 root (computablePredGt_2 null rule)))))).of_eq
    fun ⟨⟨g, N, M⟩, w⟩ => and_congr_right fun M₀ => and_congr_right fun h8Impl =>
        and_congr_right fun hM => ?_
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  refine .trans (exists_congr fun ζ => ?_) (h g N M (fun L B => (w.getD L []).getD B 0)
    (fun j => (y ((g, N, M), w)).getD j 0) M₀ h8Impl hM fun j l => by simp [y, l]).symm
  simp only [List.mem_range, ← and_assoc]
  refine and_congr_left' (and_congr_left' (and_congr_left' ⟨fun k => .mk_of_lt _ pos k.1.2 fun d a b c =>
    a.ne' (k.2 d b c), fun k => ⟨⟨(mem _ _).2 ⟨X ^ (2 * M ^ 2) - C 1, X_pow_sub_C_ne_zero pos 1,
      natDegree_X_pow_sub_C.le, fun i => ?_, by simp [k.pow_eq_one]⟩, k.pow_eq_one⟩, fun d a b =>
        Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩⟩))
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp <;> omega

end ExplicitAbelianVarieties
