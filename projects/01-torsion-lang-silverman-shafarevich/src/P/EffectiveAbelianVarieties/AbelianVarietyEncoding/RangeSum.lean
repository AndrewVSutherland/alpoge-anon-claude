import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.AbelianVariety
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Factorial

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory NumberField Module AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem NumberFieldLogHeightCondition_4.goodAlgebraicNumbers (h : NumberFieldLogHeightCondition_4 (8 * g) M C) (hM : M ≠ 0) (h8Impl : 8 ∣ M)
    (hB : ∀ n ≤ factorialTowerConst (g + M + d), C n ≤ B) :
    NumberFieldDimCondition_6 g M d (factorialTowerConst (g + M + d)) (factorialTowerConst (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, ρ, k⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (comapIffValuation A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ := aevalAevalEqEvalEval (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrixFromCols_3 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, metricStrictBound⟩ := liftNumberField (n := GaloisIsCommMonObjOfIsProperOfTheory.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) metricStrictBound⟩

theorem NumberFieldLogHeightCondition_4.goodKer (h : NumberFieldLogHeightCondition_4 g M C) (hM : M ≠ 0) (h8Impl : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ factorialTowerConst (g + M + d + m), C n ≤ B) :
    NumberFieldDimCondition_3 g M d m (factorialTowerConst (g + M + d + m)) (factorialTowerConst (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x mvPowerSeriesPderiv hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN hm ker exp
  obtain ⟨L, _, y, e, deg, metricStrictBound⟩ := liftNumberField (n := GaloisIsCommMonObjOfIsProperOfTheory.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good (b.detNeAlgebraMap hm q) (by omega) hm (by omega) fun _ => b.natDegreeEqQ hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) metricStrictBound⟩

def rangeSum_3 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  factorialTowerConst n + factorialTowerConst n * ((List.range (factorialTowerConst n + 1)).map (factorialInProof_62 e C g)).sum

def rangeSum (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  rangeSum_3 e C (8 * x.1) (x.1 + factorialInProof_47 e (8 * x.1) + x.2.1) +
    rangeSum_3 e C x.1 (x.1 + factorialInProof_47 e x.1 + x.2.1 + x.2.2)

theorem rangeSum_4 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) :
    AbelianVarietyEnumeration.CharZeroIntermediateFieldCondition_2 (rangeSum e C) :=
  have h := factorialInProof_96 h
  AbelianVarietyEnumeration.addGt_16
    (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ => (h (8 * g)).2.2.goodAlgebraicNumbers (h _).1 (h _).2.1 fun _ => rangeBound_3 _⟩)
    fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk => (h g).2.2.goodKer (h g).1 (h g).2.1 hk fun _ => rangeBound_3 _⟩

attribute [local irreducible] Computable factorialTowerConst factorialInProof_62 factorialInProof_47 in
theorem computableRangeSum {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (rangeSum e C) := by
  have hM := computableFactorial_2 he
  have hP : Computable fun x : ℕ × ℕ => factorialTowerConst x.2 := computableInProof_2.comp .snd
  have hB : Computable₂ (rangeSum_3 e C) := ComputableAlgebraicNumbers.affineHeightIdeal.add hP (ComputableAlgebraicNumbers.affineHeightIdeal.mul hP (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange (Computable.succ.comp hP)) (h := fun x n => factorialInProof_62 e C x.1 n)
      ((computableFactorial_8 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact ComputableAlgebraicNumbers.affineHeightIdeal.add (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by fun_prop))

end ExplicitAbelianVarieties
