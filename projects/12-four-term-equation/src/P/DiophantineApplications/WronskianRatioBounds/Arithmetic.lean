import P.DiophantineApplications.WronskianRatioBounds.SubgroupEquiv

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem xEqY_51 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le' hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le' hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem mulIdentity_1463 (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    coordinateWronskian D (fun k => u k * a (σ k)) i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
  simp only [coordinateWronskian, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem mulIdentity_1151 (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    maxCoordinateValuation w (fun k => u k * a (σ k)) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (fun k => u k * a (σ k)) = maxWronskianRatio D w a := by
  have hvImpl : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : maxCoordinateValuation w (fun k => u k * a (σ k)) = maxCoordinateValuation w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [hvImpl]; exact leSupMemUnivLe_2 w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := leSupMemUnivLe_2 w (fun k => u k * a (σ k)) (τ i)
      simp only [hvImpl] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio; rw [hn]; congr 1
  have hp : ∀ i j, w (coordinateWronskian D (fun k => u k * a (σ k)) i j) = w (coordinateWronskian D a (σ i) (σ j)) := fun i j => by
    rw [mulIdentity_1463 a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (coordinateWronskian D a q.1 q.2) ≤ _
    calc w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem powBoundOneBound_11 {a : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D a) : FourTermEighthPowers.SubMatrixRelEqCases D (existsFrameFlat a) := by
  obtain ⟨e, n, ⟨oneMemPow, powBoundInProof, oneBound⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l existsDenCast => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [existsFrameFlat, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact oneMemPow (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => powBoundInProof h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact oneBound (by linear_combination e + h)
  · have : coordinateWronskian D (existsFrameFlat a) k l = coordinateWronskian D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> first | rfl | simp [pl, existsFrameFlat]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem valueEqZero_1312 [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [powIdentity_362 D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz0Impl : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have h8Impl : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hz0Impl)
  exact (mul_eq_zero.1 h).resolve_left h8Impl

theorem oneIdentity_268 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact xEqY_51 (by norm_num) h

theorem mulIdentity_1549 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ FourTermEighthPowers.subMemSubmodule a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots, FourTermEighthPowers.evalEqZero_3, existsFrameFlat]⟩

theorem valueNeZero_309 (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : maxCoordinateValuation w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (leSupMemUnivLe_2 w c 0))

theorem valueNeZero_282 (w : Valuation F Γ) {c : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D c) : maxWronskianRatio D w c ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (s.atTopAlgebraMap 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (valueNeZero_309 w s.ne)

theorem valueNeZero_470 (w : Valuation F Γ) {c : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D c) : FourTermEighthPowers.firstWronskianRatio D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.atTopAlgebraMap 0 1 (by decide))) (pow_ne_zero 2 (valueNeZero_309 w s.ne))

theorem powLeX_2 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : FourTermEighthPowers.SubMatrixRelEqCases D a) (hO : FourTermEighthPowers.PostCarrier D w δ a ζ X) :
    (∀ q, ¬ FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1) ∧ maxWronskianRatio D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := valueEqZero_1312 hz
  have hwz := oneIdentity_268 w hz
  have aevalElim_16 : ∀ q, FourTermEighthPowers.SubMatrixRelEqCases D (FourTermEighthPowers.subMemSubmodule a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact finCasesInProof_4 hz hDz s i
    · exact powBoundOneBound_11 (finCasesInProof_4 hz hDz s i)
  have hep : ∀ q, maxWronskianRatio D w (FourTermEighthPowers.subMemSubmodule a ζ q) = maxWronskianRatio D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := mulIdentity_1549 a ζ q
    rw [e]
    refine (mulIdentity_1151 w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, residueEqZero_2⟩ := hO
  have hEvalLeSingle : ¬ ∃ q, FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ q) < 1 := by
    intro hq
    unfold FourTermEighthPowers.xi2 at hxi
    rw [dif_neg hnR, dif_pos hq] at hxi
    unfold FourTermEighthPowers.padicIntIffValuation at residueEqZero_2
    rw [dif_neg hnR, dif_pos hq] at residueEqZero_2
    have hem : FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) < 1 := hq.choose_spec
    have hsbImpl := aevalElim_16 hq.choose
    have detFinThree_15 := hep hq.choose
    have hmax := xEqY_51 two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (valueNeZero_470 w hsbImpl) (valueNeZero_282 w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le')
    have hR : ¬ FourTermEighthPowers.ToMultisetCondition D w δ (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    rw [if_pos hem, detFinThree_15] at hR
    have hsq : (FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) * maxWronskianRatio D w a) ^ 2 ≤ X := by
      by_cases hp : FourTermEighthPowers.firstWronskianRatio D w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) < FourTermEighthPowers.firstPairValuationRatio w (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) * maxWronskianRatio D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le' hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : FourTermEighthPowers.univSup_4 D w δ (FourTermEighthPowers.subMemSubmodule a ζ hq.choose) < X :=
      lt_of_le_of_lt residueEqZero_2 (by simpa using mulStrictBound_3 h2 hX)
    obtain ⟨r1, r2⟩ := powLtMul w δ hsbImpl hem (by rw [detFinThree_15]; exact hsq)
      (by rw [detFinThree_15]; exact hmax ▸ le_max_left _ _) h3
    rw [detFinThree_15] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => hEvalLeSingle ⟨q, h⟩, ?_⟩
  unfold FourTermEighthPowers.xi2 at hxi
  rw [dif_neg hnR, dif_neg hEvalLeSingle] at hxi
  have h4 : (max (maxWronskianRatio D w a) (FourTermEighthPowers.maxScaledMinorRatio D w δ a) ^ 2) ^ 2 = X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := xEqY_51 two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le' (le_max_left _ _) 2

theorem arithmeticInProof_196 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact powLeX_2 w δ h2 hz s hO

end
end Arithmetic.TwoAdicEighthPowers
