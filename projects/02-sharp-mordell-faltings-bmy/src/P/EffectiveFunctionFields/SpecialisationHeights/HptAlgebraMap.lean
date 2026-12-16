import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField CoversAndRothBounds

section primeAlgebraicNumbers
variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

private theorem maximalIdealIdentity_4 (v : FinitePlace E) :
    ∃ v₁ : FinitePlace E₁, v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 E₁)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, hAsIdealIff⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E₁)
    v.maximalIdeal.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hNeInProof : P ≠ ⊥ := by
    rintro rfl
    apply v.maximalIdeal.ne_bot
    rw [← hAsIdealIff]
    exact Ideal.comap_bot_of_injective _ hinj
  refine ⟨FinitePlace.mk ⟨P, hP, hNeInProof⟩, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  exact hAsIdealIff

private theorem hwIdealNotMem {F : Type} [Field F] [NumberField F] [Algebra F E] [Algebra F E₁]
    [IsScalarTower F E E₁] (S : Set (FinitePlace F)) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) (hvImpl : v ∉ aevalEqZero_3 E S) :
    v₁ ∉ aevalEqZero_3 E₁ S := by
  rintro ⟨w, hw, hw'⟩
  exact hvImpl ⟨w, hw, by rw [← h, Ideal.under_under]; exact hw'⟩

private theorem algebraMapEqPow_9 (hR : SubringMatrixCondition_2) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : E, v₁ (algebraMap E E₁ y) = v y ^ k := by
  obtain ⟨w, k, hk, ⟨w', hw', hw⟩, hpowImpl⟩ := (hR E₁ v₁).2 E
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  obtain rfl : w' = v :=
    (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hw.symm.trans h))
  exact ⟨k, hk, hpowImpl⟩
end primeAlgebraicNumbers

section Integers
variable {L : Type} [Field L] [NumberField L]

private def valuationSubringInProof_105 (v : FinitePlace L) : ValuationSubring L where
  carrier := {y | v y ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le v a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' y := by
    by_cases h : v y ≤ 1
    · exact Or.inl h
    · right
      show v y⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

private theorem valuationSubringIff_21 (v : FinitePlace L) (y : L) : y ∈ valuationSubringInProof_105 v ↔ v y ≤ 1 := Iff.rfl

private theorem valuationSubringIff_13 (v : FinitePlace L) (y : L) :
    (valuationSubringInProof_105 v).valuation y = 1 ↔ v y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hO : ∀ t, (valuationSubringInProof_105 v).valuation t ≤ 1 ↔ v t ≤ 1 := fun t =>
    ((valuationSubringInProof_105 v).valuation_le_one_iff t).trans (valuationSubringIff_21 v t)
  constructor
  · intro h
    have h1 : v y ≤ 1 := (hO y).1 h.le
    have h2 : v y⁻¹ ≤ 1 := (hO y⁻¹).1 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    have hmul : v y * v y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    calc (1 : ℝ) = v y * v y⁻¹ := hmul.symm
      _ ≤ v y * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = v y := mul_one _
  · intro h
    have h1 := (hO y).2 h.le
    have h2 := (hO y⁻¹).2 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    calc (1 : _) = (valuationSubringInProof_105 v).valuation y * (valuationSubringInProof_105 v).valuation y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      _ ≤ (valuationSubringInProof_105 v).valuation y * 1 := by gcongr
      _ = _ := mul_one _
end Integers

theorem hptAlgebraMap : ValuationConditionJumpCondition_5 := by
  intro _ rpowNonneg_2 hclosedInProof_4 systemInProof_20 Q F E _ _ _ _ _ x x' S hL hM hG v hvImpl hW
  obtain ⟨hpt', hHpt, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨v₁, hv₁⟩ := maximalIdealIdentity_4 (E₁ := E₁) v
  obtain ⟨k, hk, hpowImpl⟩ := algebraMapEqPow_9 hclosedInProof_4 v v₁ hv₁
  have hSystem_8 := hwIdealNotMem S v v₁ hv₁ hvImpl
  set ρ := algebraMap E E₁ with hρ
  have hMapNatCastIdentity_4 : v₁ (Q.W : E₁) = 1 := by rw [← map_natCast ρ, hpowImpl, hW, one_pow]
  obtain ⟨-, -, hS⟩ := rpowNonneg_2 Q E E₁ ρ x' ν hL hpt' hν
  obtain ⟨hsplit, -, -⟩ := hS hHpt
  have distInProof_17 : algebraMap F E₁ ∘ x = Q.evalIff ν (ρ ∘ x') := hx
  rw [← distInProof_17] at hsplit
  obtain ⟨μ, hμ, z₁, hz₁, hint, hδ, hValuationIff⟩ := hG E₁ hsplit v₁ hSystem_8 hMapNatCastIdentity_4
  set μ' := algebraMap F E₁ μ * ν with algebraMapInProof_214
  have hμ' : μ' ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hμ) hν
  have evalEqNatDegree : algebraMap F E₁ ∘ Q.evalIff μ x = Q.evalIff μ' (ρ ∘ x') := by
    funext q
    have hq := congrFun distInProof_17 q
    simp only [Function.comp_apply, System.evalIff] at hq ⊢
    rw [map_mul, map_zpow₀, hq, algebraMapInProof_214, mul_zpow, mul_assoc]
  rw [evalEqNatDegree] at hz₁
  obtain ⟨hBounds, -, hS₁⟩ := rpowNonneg_2 Q E E₁ ρ x' μ' hL hpt' hμ'
  obtain ⟨-, idealSpan_48, -⟩ := hS₁ hHpt
  rw [idealSpan_48] at hz₁
  obtain ⟨z, hz, rfl⟩ := hz₁
  set O := valuationSubringInProof_105 v₁
  have hvalImpl : ∀ y, O.valuation y = 1 ↔ v₁ y = 1 := valuationSubringIff_13 v₁
  obtain ⟨⟨p, hpd, hp1⟩, hunit⟩ := hL.unit E₁ _ O hBounds ((hvalImpl _).2 hMapNatCastIdentity_4) _
    (by rw [idealSpan_48]; exact ⟨z, hz, rfl⟩)
    (fun q => (valuationSubringIff_21 v₁ _).2 (hint q)) (by obtain ⟨l, hl⟩ := hδ; exact ⟨l, (hvalImpl _).2 hl⟩)
  rw [hvalImpl] at hp1
  simp only at hp1 hint hValuationIff hunit
  have hwp : 0 < Q.wt p := hL.weights.2.2 p hpd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q.wt p = n := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hwp.le).symm⟩
  have hn0Impl : n ≠ 0 := by rintro rfl; simp at hn; omega
  have submoduleZMod_125 : v₁ (n : E₁) = 1 := by
    have hdvd : (n : ℤ) ∣ (Q.W : ℤ) := hn ▸ hL.weights.2.1 p hwp.ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hna : IsNonarchimedean (v₁ : E₁ → ℝ) := FinitePlace.add_le v₁
    have h1 : v₁ (n : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    have h2 : v₁ (m : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    rw [hm, Nat.cast_mul, map_mul] at hMapNatCastIdentity_4
    refine le_antisymm h1 ?_
    by_contra hle
    have hlt := lt_of_not_ge hle
    have : v₁ (n : E₁) * v₁ (m : E₁) < 1 := by
      calc v₁ (n : E₁) * v₁ (m : E₁) ≤ v₁ (n : E₁) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨z, hz, p, hpd, fun h0 => ?_, fun a ha => ?_⟩
  · rw [System.evalIff, Function.comp_apply, h0, map_zero, mul_zero, map_zero] at hp1
    exact zero_ne_one hp1
  set η := μ' * ρ a with antidiagonalTupleInProof_5
  have hPowEqInjective : η ^ n = Q.evalIff μ' (ρ ∘ z.2) p := by
    rw [System.evalIff, Function.comp_apply, ← ha, hn, zpow_natCast, zpow_natCast, antidiagonalTupleInProof_5, mul_pow, map_pow]
  have hOneBound_22 : v₁ η = 1 := by
    have h := hp1
    rw [← hPowEqInjective, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) hn0Impl).1 h
  have hValueNonneg_21 : η ≠ 0 := fun h => by simp [h] at hOneBound_22
  have hTsupportEqBallSubsetBall : ρ a ≠ 0 := by
    intro h; apply hValueNonneg_21; rw [antidiagonalTupleInProof_5, h, mul_zero]
  have hz' : ρ ∘ Q.evalIff a⁻¹ z.2 = Q.evalIff η⁻¹ (Q.evalIff μ' (ρ ∘ z.2)) := by
    funext q
    simp only [Function.comp_apply, System.evalIff, map_mul, map_zpow₀, map_inv₀]
    rw [antidiagonalTupleInProof_5, ← mul_assoc, ← mul_zpow]
    congr 2
    field_simp
  obtain ⟨l, hl⟩ := hunit η⁻¹ ((hvalImpl _).2 (by rw [map_inv₀, hOneBound_22, inv_one]))
  rw [hvalImpl] at hl
  have hEvalIffEqSystem : ∀ q, v₁ (Q.evalIff η⁻¹ (Q.evalIff μ' (ρ ∘ z.2)) q) = v₁ (Q.evalIff μ' (ρ ∘ z.2) q) := by
    intro q
    show v₁ (η⁻¹ ^ Q.wt q * Q.evalIff μ' (ρ ∘ z.2) q) = _
    rw [map_mul, map_zpow₀, map_inv₀, hOneBound_22, inv_one, one_zpow, one_mul]
  refine ⟨fun q => ?_, ⟨l, ?_⟩, ?_⟩
  · have h1 : v₁ (ρ (Q.evalIff a⁻¹ z.2 q)) ≤ 1 := by
      rw [show ρ (Q.evalIff a⁻¹ z.2 q) = (ρ ∘ Q.evalIff a⁻¹ z.2) q from rfl, hz', hEvalIffEqSystem]
      exact hint q
    rw [hpowImpl] at h1
    exact (pow_le_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  · have h1 : v₁ (ρ (aeval (Q.evalIff a⁻¹ z.2) (Q.δ z.1 l))) = 1 := by
      rw [hρ, ← MvPolynomial.aeval_algebraMap_apply, ← hρ, hz']
      exact hl
    rw [hpowImpl] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  have hc : Q.evalIff μ' (ρ ∘ z.2) p ∈ IntermediateField.adjoin F (Set.range (Q.evalIff μ' (ρ ∘ z.2))) :=
    IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have hT : IntermediateFieldAdjoinCondition_14 F v₁ (insert η (Set.range (Q.evalIff μ' (ρ ∘ z.2)))) := by
    refine systemInProof_20 F E₁ v₁ _ η (Polynomial.X ^ n - Polynomial.C (Q.evalIff μ' (ρ ∘ z.2) p)) hValuationIff
      (Polynomial.monic_X_pow_sub_C _ hn0Impl) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hn0Impl
      · rw [sub_zero]
        exact ⟨one_mem _, by rw [map_one]⟩
      · rw [zero_sub]
        exact ⟨neg_mem hc, by rw [map_neg_eq_map, hp1]⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hPowEqInjective, sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, hOneBound_22, one_pow,
        mul_one, submoduleZMod_125]
  intro b hb
  have hMulLeOne_4 : η ∈ IntermediateField.adjoin F (insert η (Set.range (Q.evalIff μ' (ρ ∘ z.2)))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hμ0 : algebraMap F E₁ μ ≠ 0 := (map_ne_zero _).2 hμ
  have hmapImpl : IsScalarTower.toAlgHom F E E₁ b ∈
      IntermediateField.adjoin F (insert η (Set.range (Q.evalIff μ' (ρ ∘ z.2)))) := by
    have hb' : IsScalarTower.toAlgHom F E E₁ b ∈ (IntermediateField.adjoin F
        (Set.range (Fin.append (Q.evalIff a⁻¹ x') (Q.evalIff a⁻¹ z.2)))).map (IsScalarTower.toAlgHom F E E₁) :=
      ⟨b, hb, rfl⟩
    rw [IntermediateField.adjoin_map] at hb'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hb'
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · rw [Fin.append_left]
      have hq := congrFun distInProof_17 q
      simp only [Function.comp_apply, System.evalIff] at hq
      have hToAlgHomIdentity : IsScalarTower.toAlgHom F E E₁ (Q.evalIff a⁻¹ x' q) =
          η⁻¹ ^ Q.wt q * algebraMap F E₁ (μ ^ Q.wt q * x q) := by
        rw [IsScalarTower.toAlgHom_apply, System.evalIff, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hρ, hq, map_inv₀,
          ← mul_assoc, ← mul_assoc, ← mul_zpow, ← mul_zpow]
        congr 2
        rw [antidiagonalTupleInProof_5, algebraMapInProof_214]
        field_simp
      rw [hToAlgHomIdentity]
      exact mul_mem (zpow_mem (inv_mem hMulLeOne_4) _) (IntermediateField.algebraMap_mem _ _)
    · rw [Fin.append_right]
      have hToAlgHomEqEvalIff : IsScalarTower.toAlgHom F E E₁ (Q.evalIff a⁻¹ z.2 q) = Q.evalIff η⁻¹ (Q.evalIff μ' (ρ ∘ z.2)) q := by
        rw [IsScalarTower.toAlgHom_apply, ← hρ]
        exact congrFun hz' q
      rw [hToAlgHomEqEvalIff]
      show η⁻¹ ^ Q.wt q * Q.evalIff μ' (ρ ∘ z.2) q ∈ _
      exact mul_mem (zpow_mem (inv_mem hMulLeOne_4) _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  obtain ⟨c, hc⟩ := hT _ hmapImpl
  refine ⟨c, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply F E E₁, ← hρ, hpowImpl, hpowImpl] at hc
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 hc

end Arithmetic.MilnorWood.Cone
