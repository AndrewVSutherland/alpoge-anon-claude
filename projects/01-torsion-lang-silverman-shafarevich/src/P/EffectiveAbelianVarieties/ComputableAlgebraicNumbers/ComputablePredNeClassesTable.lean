import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.EvalEqN
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ComputablePredDistinct
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.AlgebraicNumbersIffSubmodule
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.SubalgebraMatrixComputable2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField ComputableConditionCondition

variable [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] {α : Type} [Primcodable α] {g k m q d : α → ℕ} {β : α → AlgebraicNumbers}
  {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers}

attribute [local irreducible] Computable in
private theorem computablePredDistinct_2 : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers =>
    z.1.1.2.2 ≠ 0 ∧ 8 ∣ z.1.1.2.1 ∧ z.1.1.2.1 ∣ z.1.1.2.2 ∧
      AlgebraicNumbersValuationIdentity_2 z.2 (g := z.1.1.1) (N := z.1.1.2.1) (M := z.1.1.2.2) (s := z.1.1.2.1 * z.1.1.2.2) fun l b =>
        (z.1.2.getD (finProdFinEquivFinFunctionFinEquiv l) []).getD (finProdFinEquivFinFunctionFinEquiv b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := rangeSumIdentity_2
  obtain ⟨e, he⟩ := AlgebraicNumberSetting.existsSubalgebraMatrixKeyPrime PrimcodableAlgebraicNumbersClass.add PrimcodableAlgebraicNumbersClass.mul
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
  have c₁ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers => x.1.1.2.1 := by fun_prop
  have c₂ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers => x.1.1.2.2 := by fun_prop
  refine (computablePredGt_2 (computablePredIdentity c₂ (.const 0)).not (computablePredGt_2 (powerSeriesIff (.const 8) c₁) (computablePredGt_2 (powerSeriesIff c₁ c₂) (computablePredGt_2 root (computablePredGt_2 null rule))))).of_eq
    fun ⟨⟨⟨g, N, M⟩, w⟩, ζ⟩ => and_congr_right fun M₀ => and_congr_right fun h8Impl => and_congr_right fun hM => ?_
  have := NeZero.mk M₀
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  have key := fun e z => h g N M (fun L B => (w.getD L []).getD B 0) (fun j => (y ((g, N, M), w)).getD j 0) ζ e M₀ h8Impl hM z
    fun j l => by simp [y, l]
  simp only [List.mem_range]
  refine ⟨fun ⟨k, p⟩ => ?_, fun ⟨e, Ω, κ, z, p⟩ => ⟨?_, (key e z).1 ⟨Ω, κ, p⟩⟩⟩
  · obtain ⟨e, z⟩ := isPrimitiveRootIffAlgebraicNumbers.1 (.mk_of_lt ζ pos k.1 fun d a b c => a.ne' (k.2 d b c))
    obtain ⟨Ω, κ, p⟩ := (key e z).2 p
    exact ⟨e, Ω, κ, z, p⟩
  · have k := isPrimitiveRootIffAlgebraicNumbers.2 ⟨e, z⟩
    exact ⟨k.pow_eq_one, fun d a b => Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩

theorem computablePredNeClassesTable (hg : Computable g) (hk : Computable k) (hq : Computable q) (hd : Computable d)
    (hβ : Computable β) (hC : Computable C) (hW : Computable W) : ComputablePred fun a => k a ≠ 0 ∧
      (classesTable (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AtTopMeasureCondition (β a) (q a) (d a) := by
  have x := computablePredGt_7 (computablePredInProof (computablePredIdentity_2 (hg.comp .fst) (hk.comp .fst) .snd (hq.comp .fst))
    (evalMembership .snd (hC.comp .fst))) (computableGtRange_3 hg hk)
  refine (computablePredGt_2 (powerSeriesIff (mul (mul hq hq) (instFactorialMax hd)) hk) (computablePredGt_2 x (computablePredGt computablePredDistinct_2
    (evalEqZero (evalEqZero (evalEqZero hg (evalEqZero (mul (const 16) hk) (computableGt_10 hg hk))) hW) hβ)))).of_eq fun a => ?_
  simp only [← rangeIff_5 (finFunctionFinEquivProdCongr _ _), ← liftIdentity_7]
  exact ⟨fun ⟨p₁, p₂, p₃, _, _, p₄⟩ => ⟨fun e => p₃ (by simp [denseInProof_2, e]), p₁, p₂, p₄⟩, fun ⟨k₀, h⟩ =>
    ⟨h.dvd, h.exponent, by simp [denseInProof_2, denseInProof, k₀], by omega, dvd_mul_right _ _, h.table⟩⟩

end ExplicitAbelianVarieties
