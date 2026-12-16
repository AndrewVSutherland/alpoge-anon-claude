import P.TranscendenceValuations.MordellLangCurves.RelativeInequalityAt
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

theorem UltrafilterTendstoAtTopRepData.valueGroupEqValuation_7 (σ : UltrafilterTendstoAtTopRepData) {t : ℕ} (s : Fin (t + 1) → σ.Q) (hs : ∀ a ∈ totalDegreeEqAeval s, σ.MatrixDerivationCondition a) (h0 : s 0 ≠ 0) :
    ∃ y : Fin (t + 1) → σ.Q, y 0 = 1 ∧ (∀ a ∈ totalDegreeEqAeval y, σ.MatrixDerivationCondition a) ∧ σ.gam y = σ.gam s ∧
      (∀ (P : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) m, P.IsHomogeneous m → aeval s P = aeval y P * s 0 ^ m) ∧
      ∀ O : ValuationSubring σ.Q, (∀ a, O.valuation (y a) = 1) → valueGroupInProof O s = O.valuation (s 0) := by
  refine ⟨(s 0)⁻¹ • s, inv_mul_cancel₀ h0, ?_, σ.gamEqTor s (inv_ne_zero h0), fun P m h => ?_, fun O h => ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    exact hs _ ⟨i, j, mul_div_mul_left _ _ (inv_ne_zero h0)⟩
  · rw [FunctionFieldHeights.mvPolynomialIdentity_14 h, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  · refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.le_sup (f := fun a => O.valuation (s a)) (Finset.mem_univ 0))
    rw [← mul_inv_cancel_left₀ h0 (s a), map_mul]
    exact (congrArg _ (h a)).trans_le (mul_one _).le
theorem aevalNeMass (hV : ArithmeticUnivCondition) (t : ℕ) : ∃ C : ℕ, ∀ A : Set (MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier), (∀ P ∈ A, ∃ m, P.IsHomogeneous m) →
    (∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) → (∃ P ∈ A, P ≠ 0) → 0 < t → ∃ (G : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (e : ℕ), G ≠ 0 ∧
    G.IsHomogeneous e ∧ ∀ (σ : UltrafilterTendstoAtTopRepData) (s : Fin (t + 1) → σ.Q), (∀ a ∈ totalDegreeEqAeval s, σ.MatrixDerivationCondition a) → aeval s G ≠ 0 →
      σ.finiteDimensionalNeIsIntegral.mass {q | ∀ P ∈ A, (σ.finiteDimensionalNeIsIntegral.O q).valuation (aeval s P) < valueGroupInProof (σ.finiteDimensionalNeIsIntegral.O q) s ^ P.totalDegree} ≤ C * σ.gam s := by
  refine ⟨2 * t + 3, fun A h1 h2 _ _ => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := valuationSubringLtGam hV A h1 h2
  refine ⟨X 0 * G, 1 + e, mul_ne_zero (X_ne_zero _) a1, (isHomogeneous_X _ _).mul a2, fun σ s hs h => ?_⟩
  rw [map_mul, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨y, y0Impl, b1Impl, b2Impl, b3Impl, b4Impl⟩ := σ.valueGroupEqValuation_7 s hs h.1
  rw [← b2Impl]
  refine le_trans ?_ (a3 σ y y0Impl b1Impl (left_ne_zero_of_mul (b3Impl G e a2 ▸ h.2)))
  refine σ.matrixBound_72 _ _ fun q hq hu P hP => ?_
  rcases eq_or_ne P 0 with rfl | P0
  · simp
  obtain ⟨m, hm⟩ := h1 P hP
  have : (σ.valuationSubringInProof_7 q).valuation (aeval s P) < valueGroupInProof (σ.valuationSubringInProof_7 q) s ^ P.totalDegree := hq P hP
  rwa [b3Impl P m hm, hm.totalDegree P0, b4Impl _ hu, map_mul, map_pow,
    mul_lt_iff_lt_one_left (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h.1)) _)] at this
theorem sNeMass (hV : ArithmeticUnivCondition) (t : ℕ) : ∃ C : ℕ, ∀ (H : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (m : ℕ), H.IsHomogeneous m → Squarefree H →
    ∀ (σ : UltrafilterTendstoAtTopRepData) (s : Fin (t + 1) → σ.Q), (∀ a ∈ totalDegreeEqAeval s, σ.MatrixDerivationCondition a) → algebraicIndependentEqZero AlgebraicClosureCarrier (totalDegreeEqAeval s) = t → s ≠ 0 →
      σ.finiteDimensionalNeIsIntegral.mass {q | (σ.finiteDimensionalNeIsIntegral.O q).valuation (aeval s H) ≤
        (σ.finiteDimensionalNeIsIntegral.O q).valuation (σ.finiteDimensionalNeIsIntegral.ϖ q) ^ 2 * valueGroupInProof (σ.finiteDimensionalNeIsIntegral.O q) s ^ m} ≤ C * σ.gam s := by
  classical
  refine ⟨2 * t + 3 + (2 * t + 3), fun H m hH hq σ s hs ht s0 => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := valuationSubringLtGam hV (insert H (Set.range fun i => pderiv i H)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨m, hH⟩, ⟨_, hH.pderiv⟩]) fun β hβ => by
      by_cases h : β ∣ H
      exacts [(pderivDivisibility_2 hβ hq h).elim fun i h => ⟨_, .inr ⟨i, rfl⟩, h⟩, ⟨H, .inl rfl, h⟩]
  obtain ⟨G', e', c1, c2, c3Impl⟩ := valuationSubringIdentity_26 hV (Finset.univ.image fun i : Fin t => Function.update (fun a => X a.succ) i H)
  have h0 : s 0 ≠ 0 := by simpa using aevalNeZero_19 ht s0 (isHomogeneous_X AlgebraicClosureCarrier 0) (X_ne_zero _)
  obtain ⟨y, y0Impl, b1Impl, b2Impl, b3Impl, b4Impl⟩ := σ.valueGroupEqValuation_7 s hs h0
  rw [← b2Impl, Nat.cast_add, add_mul]
  refine (σ.matrixBound_72 _ _ fun q hq => or_iff_not_imp_right.2 fun h hu => ?_).trans ((σ.matrixBound_71 _ _).trans (add_le_add
    (a3 σ y y0Impl b1Impl (left_ne_zero_of_mul (b3Impl G e a2 ▸ aevalNeZero_19 ht s0 a2 a1)))
    (c3Impl σ y y0Impl b1Impl (left_ne_zero_of_mul (b3Impl G' e' c2 ▸ aevalNeZero_19 ht s0 c2 c1)))))
  have l : (σ.valuationSubringInProof_7 q).valuation (aeval s H) ≤ (σ.valuationSubringInProof_7 q).valuation (σ.intermediateFieldRep q) ^ 2 * valueGroupInProof (σ.valuationSubringInProof_7 q) s ^ m := hq
  rw [b3Impl H m hH, b4Impl _ hu, map_mul, map_pow,
    mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h0)) _)] at l
  obtain ⟨p, hp, hp'⟩ := (σ.overValuationSubring q).isPrimeLeValuation fun a => ((σ.valuationSubringInProof_7 q).valuation_le_one_iff _).1 (hu a).le
  have d0 : H ∈ p := (hp' H).2.1.2 (l.trans_lt (pow_lt_one₀ zero_le (σ.valuationSubringBound_3 q).2.1 two_ne_zero))
  have d1 : ∀ i : Fin t, pderiv i.succ H ∈ p := fun i => by_contra fun e => h fun _ =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (pderivEqMvPolynomial_6 i i H H).1.symm ▸ (hp' _).2.2.1 e, by
      rw [map_prod]
      exact (Finset.prod_le_prod_of_subset_of_le_one' (Finset.subset_univ {i}) fun a _ _ => (hp' _).1).trans
        (by simpa using l)⟩
  have d2 : pderiv 0 H ∈ p := (hp.mem_or_mem (x := X 0) (by
    have := hH.sum_X_mul_pderiv
    rw [Fin.sum_univ_succ, ← eq_sub_iff_add_eq] at this
    exact this ▸ sub_mem (nsmul_mem d0 m) (sum_mem fun i _ => p.mul_mem_left _ (d1 i)))).resolve_left
      ((hp' _).2.2.2 (by simp [y0Impl]))
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [(hp' _).2.1.1 d0, (hp' _).2.1.1 (Fin.cases d2 d1 i)]
theorem valueGroupBound_2 (hV : ArithmeticUnivCondition) (t : ℕ) : ∃ C : ℕ, ∀ (β : MvPolynomial (Fin (t + 1)) AlgebraicClosureCarrier) (m : ℕ), β.IsHomogeneous m →
    (∀ i, β.coeff (Finsupp.single i m) ≠ 0) → ∀ (σ : UltrafilterTendstoAtTopRepData) (s : Fin (t + 1) → σ.Q), (∀ a ∈ totalDegreeEqAeval s, σ.MatrixDerivationCondition a) →
    algebraicIndependentEqZero AlgebraicClosureCarrier (totalDegreeEqAeval s) = t → s ≠ 0 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (a : ι → σ.Q) (g : κ → σ.Q) (e e' r : ℕ), a ≠ 0 →
    (∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O → valueGroupInProof O g * valueGroupInProof O a ≤ valueGroupInProof O s ^ (e + e') ∧ (valueGroupInProof O a ≤ valueGroupInProof O s ^ e ∨
      ∃ i δ, aeval (Function.update s i (s i - δ)) β = 0 ∧ valueGroupInProof O a * O.valuation δ ^ r ≤ valueGroupInProof O s ^ (e + r))) →
    σ.gam a ≤ (e + C * r) * σ.gam s + C * r * σ.finiteDimensionalNeIsIntegral.mass {q | valueGroupInProof (σ.finiteDimensionalNeIsIntegral.O q) g < valueGroupInProof (σ.finiteDimensionalNeIsIntegral.O q) s ^ e'} := by
  refine ⟨2 * (t + 1), fun β m hβ hc σ s hs ht s0 ι κ _ _ a g e e' r ha h => ?_⟩
  obtain ⟨Ω, _, _, c, z, hz, rfl⟩ := relativeInequalityAtEqS σ s hs ht s0
  have hO : ∀ i, c.s i ∈ z.O := fun i => (z.O.valuation_le_one_iff _).1 (hz.unit i).le
  have hValuePos_27 := aevalNeZero_19 ht s0 hβ fun e => hc 0 (by rw [e]; rfl)
  have h0 : z.val (c.s 0) ≠ 0 := (z.powIdentity_124 (hO 0) (hO 0) 0).2.2.2.1.2 (hz.unit 0)
  have hd : ∀ i n, aevalEqPolynomial c.D (List.replicate n i) (aeval c.s β) = aeval c.s ((pderiv i)^[n] β) := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (congrArg (c.D i) ih).trans ?_
      simp [aevalEqSum, c.dual]
  obtain ⟨B, _, j, u, hb, hf⟩ := c.frames hV hz (fun _ : Unit => aeval c.s β) (fun _ => m) (fun _ => by
    rw [zpow_natCast, div_eq_inv_mul, ← inv_pow, ← FunctionFieldHeights.mvPolynomialIdentity_14 hβ]
    exact aevalMemE_2 _ (fun i => c.mulLeOne_4 ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) β) β.totalDegree
  have pos : ∀ O : ValuationSubring σ.Q, 0 < O.valuation (z.val (c.s 0)) ∧ 0 < valueGroupInProof O (z.val ∘ c.s) := fun O =>
    have p := zero_lt_iff.2 ((map_ne_zero O.valuation).2 h0)
    ⟨p, p.trans_le (Finset.le_sup (f := fun i => O.valuation (z.val (c.s i))) (Finset.mem_univ 0))⟩
  have fin : ∀ (O : ValuationSubring σ.Q) b, valueGroupInProof O a ≤ (O.valuation (j b) * (valueGroupInProof O (z.val ∘ c.s) /
      O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ (2 * r) * valueGroupInProof O (z.val ∘ c.s) ^ e →
      O.valuation (z.val (c.s 0) ^ ((t + 1) * (2 * r))) * valueGroupInProof O a ≤
        O.valuation (j b) ^ (2 * r) * valueGroupInProof O (z.val ∘ c.s) ^ (e + (t + 1) * (2 * r)) := fun O b l => by
    refine (mul_le_mul_right l _).trans_eq ?_
    have := (pos O).1.ne'
    rw [map_pow, mul_pow, ← pow_mul, div_pow, pow_add _ e]
    field_simp
  have plain := fun O hO (l : valueGroupInProof O a ≤ valueGroupInProof O (z.val ∘ c.s) ^ e) => (hf O hO _ _ rfl fun _ => rfl).1.imp fun b q =>
    And.intro q.1 (fin O b (l.trans (le_mul_of_one_le_left' (one_le_pow₀ q.2.1))))
  have m1 := σ.gamBound_2 (z.val ∘ c.s) ha hb (2 * r) 0 _ (pow_ne_zero _ h0) ∅
    {q | valueGroupInProof (σ.valuationSubringInProof_7 q) g < valueGroupInProof (σ.valuationSubringInProof_7 q) (z.val ∘ c.s) ^ e'} (fun O hO' => ?_) (fun q hq => plain _ (σ.overValuationSubring q) ?_)
    fun _ h => h.elim
  · rw [Nat.cast_zero, zero_mul, add_zero, mul_zero, add_zero] at m1
    refine m1.trans (add_le_add (le_of_eq ?_) (mul_le_mul_left ?_ _))
    · push_cast; ring
    · exact_mod_cast Nat.mul_le_mul_right r (by omega)
  · obtain l | ⟨i, δ, e1, l⟩ := (h O hO').2
    · exact (plain O hO' l).imp fun _ q => q.2
    obtain ⟨b, q⟩ := (hf O hO' _ _ rfl fun _ => rfl).2 () fun e => hValuePos_27 (by
      rw [← (z.mvPolynomialIdentity_3 hO β).2, show aeval c.s β = 0 from e]; exact (z.evalIdentity_13 0).trans (map_zero _))
    obtain ⟨n, n0, n1, l1⟩ := totalDegreePos_2 O hO' β _ i δ e1 hValuePos_27
    have l2Impl := q (List.replicate n i) (by simpa using n1)
    rw [hd, (z.mvPolynomialIdentity_3 hO _).2, (z.mvPolynomialIdentity_3 hO _).2, List.length_replicate, pow_mul] at l2Impl
    refine ⟨b, fin O b ?_⟩
    rw [pow_mul]
    generalize (O.valuation (j b) * (valueGroupInProof O (z.val ∘ c.s) / O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ 2 = ρ at l2Impl ⊢
    have expLeNorm : valueGroupInProof O (z.val ∘ c.s) ≤ O.valuation δ * ρ := le_of_pow_le_pow_left₀ n0.ne' zero_le (le_of_mul_le_mul_left
      ((mul_le_mul_left l1 _).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_right l2Impl _).trans_eq (by
        rw [mul_pow]; ac_rfl)))) (zero_lt_iff.2 ((map_ne_zero _).2 hValuePos_27)))
    refine le_of_mul_le_mul_right ((mul_le_mul_right (pow_le_pow_left' expLeNorm r) _).trans ?_) (pow_pos (pos O).2 r)
    rw [mul_pow, ← mul_assoc, mul_assoc (ρ ^ r), ← pow_add, mul_comm (ρ ^ r)]
    exact mul_le_mul_left l _
  · refine le_of_mul_le_mul_left ((mul_le_mul_left (not_lt.1 hq) _).trans ((h _ (σ.overValuationSubring q)).1.trans_eq ?_))
      (pow_pos (pos _).2 e')
    rw [pow_add, mul_comm]

end
end ValuationHeightToolkit
