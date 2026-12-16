import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem locFill : SpanConditionPointsCondition_3 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have grImpl := T.evalEqPow.form.redInProof L Ω F t hB X b S M hM
  have cn := fun n : ℕ => T.evalEqPow.form.sSupInProof L Ω F t hB X b S M hM n (Int.natCast_nonneg n)
  have g0Impl : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := (T.loc.rangeEqTop L Ω F t hB X b S M hM β).2.1
    simp [h, EtaleCoordinates.mvPolynomialEqEval_2] at this
  have coeffIffRange : ∀ (n : ℕ) q β x, M.Over x β → (x.oneLeFinrank 0 (q * M.gen X β ^ n) ↔ x.oneLeFinrank (-(((n : ℤ) • X.K + 0) x)) q) :=
    fun n q β x hx => by
    by_cases hq : q = 0
    · simp [hq, PlaceImpl.oneLeFinrank]
    · have := (grImpl β n q).2.2.1 hq x hx
      rw [zpow_natCast] at this
      rw [x.valuationIdentityIff hq, x.valuationIdentityIff (mul_ne_zero hq (pow_ne_zero _ (g0Impl β))), this]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
      omega
  have key : ∀ (n : ℕ) q, q ∈ tailGt X b.1 n ↔ ∀ β, q * M.gen X β ^ n ∈ M.idealMvPowerSeries β := fun n q => by
    constructor
    · rintro ⟨h1, h2⟩ β
      rw [(cn n q h1).2, Finset.sup_le_iff] at h2
      refine ⟨fun x hx => (coeffIffRange n q β x hx).mpr ((hC.placeCondition Ω F _ q).mp h1 x), ?_, ?_⟩
      · rw [← zpow_natCast, (grImpl β n q).1]
        exact h2 _ (Finset.mem_univ _)
      · rw [← zpow_natCast, (grImpl β n q).2.1]
        exact h2 _ (Finset.mem_univ _)
    · intro h
      have h1 : q ∈ X.R n 0 := (hC.placeCondition Ω F _ q).mpr fun x =>
        (coeffIffRange n q _ x (M.overInProof x)).mp ((h _).1 x (M.overInProof x))
      refine ⟨h1, ?_⟩
      rw [(cn n q h1).2, Finset.sup_le_iff]
      intro i _
      obtain ⟨P⟩ := (hC.ratFunc_8 L (S.K i)).nonempty
      have := (h ⟨i, P⟩).2.1
      rwa [← zpow_natCast, (grImpl ⟨i, P⟩ n q).1] at this
  intro n
  refine ⟨key n, ?_, fun q hq => (key n q).mpr fun β => ?_, ?_⟩
  · obtain ⟨i⟩ := S.pos
    refine (hm.dim (fun i => (X.D (M.z i) ^ (n : ℤ))⁻¹) (X.R n 0) (fun h => ?_) (hC.ratFunc_5 Ω F _)).congr
      fun q hq => ?_
    · exact inv_ne_zero (zpow_ne_zero _ (T.loc.vertex L Ω F t hB X b S M hM i).2.2) (congrFun h i)
    · simp only [(cn n q hq).2, EtaleCoordinates.mvPolynomialEqEval_2, div_eq_mul_inv]
  · refine submoduleIdentitySubmodule (fun q => q * M.gen X β ^ n ∈ M.ring hC β) (by simp) (fun a h => (key n a).mp h β)
      (fun a a' h h' => add_mul a a' _ ▸ add_mem h h') (fun c a hc h => ?_) hq
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData β hc) h
  · rintro n' _ ⟨a, ha, a', ha', rfl⟩
    refine (key _ _).mpr fun β => ?_
    rw [pow_add, mul_mul_mul_comm]
    exact (M.ring hC β).mul_mem ((key _ _).mp ha β) ((key _ _).mp ha' β)

end Arithmetic.Parshin.Loc
