import P.EffectiveAbelianVarieties.TraceHeightBounds.Range
import P.EffectiveAbelianVarieties.TraceHeightBounds.FinrankEqForm
import P.EffectiveAbelianVarieties.RationalPeriodLattices.LtOfLtOfLeUnfold

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory Height Module NumberField

def factorialRange_5 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N n : ℕ) : ℕ :=
  let d := factorialInProof_87 g k N n
  let c := rangeInProof_55 e C g k N (systemInProof_4 g N) d * (n + 1)
  (c + (1 + c) * sumInProof_9 g N d (1 + c * 2 + 4 ^ g * d) ^ 2 + 1) * d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N n c c' : ℕ} {p : ℤ → Prop}

theorem NumberFieldRingHomCondition_2.mono (h : NumberFieldRingHomCondition_2 g k N n c p) (hc : c ≤ c') : NumberFieldRingHomCondition_2 g k N n c' p :=
  fun K _ A σ m X P z η a b d f q => by
    obtain ⟨L, f₁, f₂, i, y, r, deg, le⟩ := h K A σ m X P z η a b d f q
    have : 0 < c * η := by linarith [logHeight_nonneg y]
    exact ⟨L, f₁, f₂, i, y, r, deg.trans hc, le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc)
      (pos_of_mul_pos_right this c.cast_nonneg).le)⟩

theorem factorialInProof_146 (level : FactorialCondition_6 g N) (h : ∀ (K : snocLast) [NumberField K] (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (o : MatrixValuationIdentityDenseLogData g N L) η, finrank ℚ L ≤ factorialInProof_87 g k N n →
      p (discr K) → o.FilterAtTopCondition η → (∀ e C c, IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C → NumberFieldMatrixCondition_5 g N c → logHeight (o.y 0) ≤
        rangeInProof_55 e C g k N c (factorialInProof_87 g k N n) * (η + 1 + Real.log |(discr K : ℝ)|)) →
      1 + logHeight (o.y 0) ≤ c * η) : NumberFieldRingHomCondition_2 g k N n ((c + 1) * factorialInProof_87 g k N n) p := by
  intro K _ A σ m X P z η hK hp dense hz rankLePow
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) level.2.1).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) level.2.2)
  obtain ⟨L, f₁, f₂, _, _, Y, deg, mvPowerSeriesPderiv, -, rfl⟩ := X.finrankEqForm N₀ (.trans (by decide) level.2.2) hK dense hz
  obtain ⟨o, D, e₁, e₂, -, algebraMapGt, value, formsImpl⟩ := Y.evalEqZero_58 N₀ even
  replace algebraMapGt := algebraMapGt η rankLePow
  have specCommRingCat_9 : 0 ≤ η := nonneg_of_mul_nonneg_right algebraMapGt.valueNonneg_3 (Nat.cast_pos.2 finrank_pos)
  refine ⟨L, f₁, f₂, o.i, o.y 0, by rw [← mvPowerSeriesPderiv, ← e₁, ← o.matrixIdentityEqOne_2]; exact o.addSubgroupInProof_4 0,
    deg.trans (Nat.le_mul_of_pos_left _ c.succ_pos), (h K L o _ deg hp algebraMapGt fun e C c algebraicIndependentIdentity mvPolynomialInProof_4 =>
      o.logHeightLeRange algebraicIndependentIdentity mvPolynomialInProof_4 N₀ even Y.ne_zero deg e₁ e₂ D value formsImpl algebraMapGt).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  gcongr
  · exact c.le_succ
  · exact (Nat.le_mul_of_pos_left _ finrank_pos).trans ((finrank_mul_finrank ℚ K L).trans_le deg)

theorem factorialRangeBound (algebraicIndependentIdentity : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 e C) (level : FactorialCondition_6 g N) (k n : ℕ) :
    NumberFieldRingHomCondition_2 g k N n (factorialRange_5 e C g k N n) (·.natAbs ≤ n) :=
  factorialInProof_146 level fun K _ L _ _ _ _ o η deg hp algebraMapGt h => algebraMapGt.logHeightLePow level.1
    (lt_of_lt_of_le (by unfold factorialInProof; positivity) level.2.1).ne'
    (even_iff_two_dvd.2 (.trans (by decide) level.2.2)) deg
    ((h e C _ algebraicIndependentIdentity (ltOfLtOfLeUnfold_2 level.2.1 (.trans (by decide) level.2.2))).trans (by
      have : Real.log |(discr K : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 hp)
      rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
      gcongr
      nlinarith [mul_nonneg n.cast_nonneg algebraMapGt.valueNonneg_3]))

open QExpansionSystems in
private theorem computableInProof_74 : Computable₂ systemInProof_4 := by
  have h₁ : Computable factorialInProof_24 := by
    unfold factorialInProof_24
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => towerConstantsGt (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (hvImpl : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold towerConstantsGt
    generalize factorialInProof_24 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => domainInProof (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold domainInProof
    fun_prop
  exact computableInProof.comp (h₃ _ _ (h₂ _ _ .fst .snd) .fst)

attribute [local irreducible] Computable in
theorem computableGtFactorialRange (he : Computable e) (hC : Computable₂ C) {α : Type} [Primcodable α] {g k N t : α → ℕ}
    (hg : Computable g) (hk : Computable k) (hN : Computable N) (ht : Computable t) :
    Computable fun x => factorialRange_5 e C (g x) (k x) (N x) (t x) := by
  have name {f : α → ℕ} (h : Computable f) : ∃ u : α → ℕ, Computable u ∧ ∀ x, f x = u x := ⟨f, h, fun _ => rfl⟩
  obtain ⟨d, hd, mvPolynomialInProof_20⟩ := name (f := fun x => factorialInProof_87 (g x) (k x) (N x) (t x))
    (by unfold factorialInProof_87; fun_prop)
  obtain ⟨n, hn, en⟩ := name (f := fun x => denseInProof_7 (g x) (k x) (N x) (d x))
    (by unfold denseInProof_7 denseInProof; fun_prop)
  obtain ⟨s, hs, mvPolynomialSubring⟩ := name (f := fun x => formInProof_2 (n x)) (by unfold formInProof_2; fun_prop)
  obtain ⟨b, hb, evalIdentity⟩ := name (f := fun x => boundInProof e (n x) (s x * d x + 1))
    ((IsLeftHeightTheory.computableGtBound he).comp (by fun_prop))
  obtain ⟨u, hu, euImpl⟩ := name (f := fun x => ∑ t ∈ Finset.range (d x + 1), ∑ m ∈ Finset.range (b x), C m t)
    (show Computable fun x => ((List.range (d x + 1)).map fun t => ((List.range (b x)).map (C · t)).sum).sum from
      ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (by fun_prop) (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange (hb.comp .fst))
        (hC.comp .snd (Computable.snd.comp .fst))))))
  obtain ⟨w, hw, vAddRingChar⟩ := name (computableInProof_74.comp hg hN)
  obtain ⟨m, hm, em⟩ := name (f := fun x => negOneSmul (g x) (2 * k x) ((b x + n x * n x) * (d x * N x ^ 2)))
    (by unfold negOneSmul; fun_prop)
  obtain ⟨c, hc, polynomialEqMvPolynomial⟩ := name (f := fun x => rangeInProof_55 e C (g x) (k x) (N x) (w x) (d x) * (t x + 1)) (by
    simp only [rangeInProof_55, factorialInProof_128, factorialInProof_26, boundInProof_3, en, mvPolynomialSubring, evalIdentity, euImpl, em]
    fun_prop)
  obtain ⟨z, hz, ez⟩ := name (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (computableGtPow_2.comp
    (g := fun x => 3 ^ (1 + c x * 2 + 4 ^ g x * d x + d x)) (by fun_prop)) (h := fun _ => List.length)
      (Computable.list_length.comp .snd)))
  simp only [factorialRange_5, sumInProof_9, negOneSmul, mvPolynomialInProof_20, vAddRingChar, polynomialEqMvPolynomial, ez]
  fun_prop

theorem levelSum : ValuationFactorialConditionCondition := by
  refine ⟨fun ⟨_, _, h⟩ g k N n level => ⟨_, factorialRangeBound h level k n⟩, fun ⟨e, C, he, hC, h⟩ => ?_,
    fun h g k N d level => ?_⟩
  · have sum {α : Type} [Primcodable α] {f : α × ℕ → ℕ} {t : α → ℕ} (hf : Computable f) (ht : Computable t) :
        Computable fun x => ((List.range (t x + 1)).map fun i => f (x, i)).sum :=
      ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (by fun_prop) hf)
    refine ⟨_, sum (sum (sum (computableGtFactorialRange he hC (g := (·.1.1.2)) (k := (·.1.2)) (t := (·.1.1.1))
      (by fun_prop) (by fun_prop) .snd (by fun_prop)) (Computable.fst.comp .fst)) .fst) .id,
      fun g k N n le level => (factorialRangeBound h level k n).mono ?_⟩
    refine le_trans ?_ (rangeBound_3 _ (show g ≤ n by omega))
    refine le_trans ?_ (rangeBound_3 _ (show k ≤ n by omega))
    exact rangeBound_3 (factorialRange_5 e C g k · n) (show N ≤ n by omega)
  · obtain ⟨c, hc⟩ := (fourMvPolynomial g N _ level.1 level.2.1 (.trans (by decide) level.2.2)).1 h
    exact ⟨_, factorialInProof_146 level fun _ _ L _ _ _ _ o η deg _ algebraMapGt _ => hc L o η deg trivial algebraMapGt⟩

end ExplicitAbelianVarieties
