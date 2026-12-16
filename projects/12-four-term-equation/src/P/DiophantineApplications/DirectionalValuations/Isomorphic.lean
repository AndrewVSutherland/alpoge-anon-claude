import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace choiceCondition

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem unfoldLeSupLe (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ maxCoordinateValuation w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem maxIdentity_3 (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨unfoldLeSupLe w b 0, unfoldLeSupLe w b 1⟩, unfoldLeSupLe w b 2, unfoldLeSupLe w b 3⟩

theorem valuePos_92 (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < maxCoordinateValuation w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (unfoldLeSupLe w b 0)

theorem adjoinEqTop_3 (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def univSup_22 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)

theorem unfoldLeAntisymmEq (w : Valuation F Γ) (b : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  rw [maxIdentity_3, maxIdentity_3]; simp [existsFrameFlat, max_comm]

theorem maxEqUnivSup (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hNeInProof : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : ToMultisetCondition D w δ b) :
    (max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b ∧ w (b 2) = maxCoordinateValuation w b ∧ w (b 3) = maxCoordinateValuation w b) ∨
    ((∀ i, w (b i) = maxCoordinateValuation w b) ∧ w (coordinateWronskian D b 0 1) < univSup_22 D w b ∧ w (coordinateWronskian D b 2 3) < univSup_22 D w b) := by
  have hN := valuePos_92 w b hNeInProof
  have hNDistinct : (0 : Γ) < maxCoordinateValuation w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold ToMultisetCondition at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b := by
      rwa [firstPairValuationRatio, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := by
      rw [maxIdentity_3 w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, adjoinEqTop_3 w h23 hs⟩
  · right
    obtain ⟨hSigInProof_6, hnb, hnn, -⟩ := h
    have hMaxEqDivLtOne : max (w (b 0)) (w (b 1)) = maxCoordinateValuation w b := by
      refine le_antisymm (max_le (unfoldLeSupLe w b 0) (unfoldLeSupLe w b 1)) ?_
      rw [firstPairValuationRatio, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have hMaxEqDivEqOneIffEq : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := by
      rw [firstPairValuationRatio, unfoldLeAntisymmEq, div_eq_one_iff_eq (ne_of_gt hN)] at hSigInProof_6
      rw [← hSigInProof_6]; simp [existsFrameFlat]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < maxCoordinateValuation w b ^ 8 := by
      rwa [eighthPowerGapRatio, div_lt_one₀ hNDistinct] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := adjoinEqTop_3 w hMaxEqDivLtOne hs
    obtain ⟨h2, h3⟩ := adjoinEqTop_3 w hMaxEqDivEqOneIffEq hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < maxCoordinateValuation w b ^ 2 := pow_pos hN 2
    rw [pairedWronskianRatio, maxWronskianRatio, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuationMapNegEq_13 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [coordinateWronskian]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (coordinateWronskian D b x y) = w (coordinateWronskian D a (σ x) (σ y))) ∧
      maxCoordinateValuation w b = maxCoordinateValuation w a ∧ univSup_22 D w b = univSup_22 D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (coordinateWronskian D b x y) = w (coordinateWronskian D a (σ x) (σ y)) := fun x y => by
    have : coordinateWronskian D b x y = c x * c y * coordinateWronskian D a (σ x) (σ y) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ unfoldLeSupLe w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ unfoldLeSupLe w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem univSupIdentity_8 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (hNeInProof : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : ToMultisetCondition D w δ b) :
    (w (a (σ 0)) < maxCoordinateValuation w a ∧ w (a (σ 1)) < maxCoordinateValuation w a ∧ w (a (σ 2)) = maxCoordinateValuation w a ∧
      w (a (σ 3)) = maxCoordinateValuation w a) ∨
    ((∀ i, w (a i) = maxCoordinateValuation w a) ∧ w (coordinateWronskian D a (σ 0) (σ 1)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (σ 1) (σ 0)) < univSup_22 D w a ∧ w (coordinateWronskian D a (σ 2) (σ 3)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (σ 3) (σ 2)) < univSup_22 D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases maxEqUnivSup D w δ b hNeInProof heq h with ⟨hm, hb2, coeffInProof_53⟩ | ⟨hallImpl, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 coeffInProof_53
    exact ⟨hm.1, hm.2, hb2, coeffInProof_53⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [valuationMapNegEq_13], hq, by rwa [valuationMapNegEq_13]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, hallImpl x, h3]

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem totalDegreeIdentity [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h8Impl : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 h8Impl with h | h
  · norm_num at h
  · linear_combination h

theorem analyticAtEqEval (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem valuationEqAlgebraMap_2 (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem eStrictBound_2 (w : Valuation F Γ) {u1 primrecGtUnpair wittVector p1 p2 p3Impl : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w primrecGtUnpair = N) (h3 : w wittVector = N)
    (h : u1 ^ 7 * p1 + primrecGtUnpair ^ 7 * p2 + wittVector ^ 7 * p3Impl = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w p3Impl < E :=
  (valuationEqAlgebraMap_2 w hN h3).1 (analyticAtEqEval w h ((valuationEqAlgebraMap_2 w hN h1).2 hp1) ((valuationEqAlgebraMap_2 w hN h2).2 hp2))

theorem univSupLtOfLeOfLt (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (coordinateWronskian D a x y) < univSup_22 D w a) : False := by
  have hE : (0 : Γ) < univSup_22 D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : univSup_22 D w a < univSup_22 D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [coordinateWronskian] using hE
    · rw [valuationMapNegEq_13]; exact h y x hxy
  exact lt_irrefl _ this

theorem valueEqZero_46 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * coordinateWronskian D a 1 0 + (a 2) ^ 7 * coordinateWronskian D a 2 0 + (a 3) ^ 7 * coordinateWronskian D a 0 3 = 0 ∧
    (a 0) ^ 7 * coordinateWronskian D a 0 1 + (a 3) ^ 7 * coordinateWronskian D a 3 1 + (a 2) ^ 7 * coordinateWronskian D a 1 2 = 0 ∧
    (a 0) ^ 7 * coordinateWronskian D a 0 2 + (a 3) ^ 7 * coordinateWronskian D a 3 2 + (a 1) ^ 7 * coordinateWronskian D a 2 1 = 0 := by
  have hd := totalDegreeIdentity D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coordinateWronskian]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem valuePos_189 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hallImpl : ∀ i, w (a i) = maxCoordinateValuation w a) (h01Impl : w (coordinateWronskian D a 0 1) < univSup_22 D w a)
    (h23 : w (coordinateWronskian D a 2 3) < univSup_22 D w a) (hAddSubgroupBound : w (coordinateWronskian D a 0 2) < univSup_22 D w a)
    (h13 : w (coordinateWronskian D a 1 3) < univSup_22 D w a) : False := by
  have hN := valuePos_92 w a hNeInProof
  obtain ⟨tendstoGtAtTop, r1, -⟩ := valueEqZero_46 D a heq
  have hAddNeZero_2 := eStrictBound_2 w hN (hallImpl 1) (hallImpl 2) (hallImpl 3) tendstoGtAtTop (by rwa [valuationMapNegEq_13]) (by rwa [valuationMapNegEq_13])
  have h12 := eStrictBound_2 w hN (hallImpl 0) (hallImpl 3) (hallImpl 2) r1 h01Impl (by rwa [valuationMapNegEq_13])
  refine univSupLtOfLeOfLt D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem colEqOne (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hallImpl : ∀ i, w (a i) = maxCoordinateValuation w a) (h01Impl : w (coordinateWronskian D a 0 1) < univSup_22 D w a)
    (h23 : w (coordinateWronskian D a 2 3) < univSup_22 D w a) (hAddNeZero_2 : w (coordinateWronskian D a 0 3) < univSup_22 D w a)
    (h12 : w (coordinateWronskian D a 1 2) < univSup_22 D w a) : False := by
  have hN := valuePos_92 w a hNeInProof
  obtain ⟨tendstoGtAtTop, r1, -⟩ := valueEqZero_46 D a heq
  have submoduleSubsetSpan : (a 1) ^ 7 * coordinateWronskian D a 1 0 + (a 3) ^ 7 * coordinateWronskian D a 0 3 + (a 2) ^ 7 * coordinateWronskian D a 2 0 = 0 := by
    linear_combination tendstoGtAtTop
  have hOfRealEqDet : (a 0) ^ 7 * coordinateWronskian D a 0 1 + (a 2) ^ 7 * coordinateWronskian D a 1 2 + (a 3) ^ 7 * coordinateWronskian D a 3 1 = 0 := by
    linear_combination r1
  have hAddSubgroupBound := eStrictBound_2 w hN (hallImpl 1) (hallImpl 3) (hallImpl 2) submoduleSubsetSpan (by rwa [valuationMapNegEq_13]) hAddNeZero_2
  have h13 := eStrictBound_2 w hN (hallImpl 0) (hallImpl 2) (hallImpl 3) hOfRealEqDet h01Impl h12
  rw [valuationMapNegEq_13] at hAddSubgroupBound h13
  refine univSupLtOfLeOfLt D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem valuePosLinearCombination (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hallImpl : ∀ i, w (a i) = maxCoordinateValuation w a) (hAddSubgroupBound : w (coordinateWronskian D a 0 2) < univSup_22 D w a)
    (h13 : w (coordinateWronskian D a 1 3) < univSup_22 D w a) (hAddNeZero_2 : w (coordinateWronskian D a 0 3) < univSup_22 D w a)
    (h12 : w (coordinateWronskian D a 1 2) < univSup_22 D w a) : False := by
  have hN := valuePos_92 w a hNeInProof
  obtain ⟨-, r1, r2⟩ := valueEqZero_46 D a heq
  have hOfRealEqDet : (a 3) ^ 7 * coordinateWronskian D a 3 1 + (a 2) ^ 7 * coordinateWronskian D a 1 2 + (a 0) ^ 7 * coordinateWronskian D a 0 1 = 0 := by
    linear_combination r1
  have hOfRealEqDet_2 : (a 0) ^ 7 * coordinateWronskian D a 0 2 + (a 1) ^ 7 * coordinateWronskian D a 2 1 + (a 3) ^ 7 * coordinateWronskian D a 3 2 = 0 := by
    linear_combination r2
  have h01Impl := eStrictBound_2 w hN (hallImpl 3) (hallImpl 2) (hallImpl 0) hOfRealEqDet (by rwa [valuationMapNegEq_13]) h12
  have h23 := eStrictBound_2 w hN (hallImpl 0) (hallImpl 1) (hallImpl 3) hOfRealEqDet_2 hAddSubgroupBound (by rwa [valuationMapNegEq_13])
  rw [valuationMapNegEq_13] at h23
  refine univSupLtOfLeOfLt D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def rNeAlgebraMap (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem surjectiveSig (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem chartImpl (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    subMemSubmodule a ζ q x = rNeAlgebraMap ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, sig, rNeAlgebraMap]

theorem oneIdentity_410 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem valueEqZero_1161 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem valueEqZero_1370 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (rNeAlgebraMap ζ i x) = 0 := by
  have := valueEqZero_1161 D hz
  unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> simp [this]

theorem oneIdentity_292 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (rNeAlgebraMap ζ i x) = 1 := by
  have := oneIdentity_410 w hz
  unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> simp [this]

theorem addIdentity_273 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool) : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := valueEqZero_1161 D hz
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [chartImpl]; exact mul_ne_zero (by unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> simp [hζ]) (hNeInProof _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, mul_pow, hz] at h <;>
      first
      | exact oneMemPow (by linear_combination h) | exact oneMemPow (by linear_combination -h)
      | exact oneMemPow (by linear_combination h + heq) | exact oneMemPow (by linear_combination h - heq)
      | exact oneMemPow (by linear_combination -h + heq) | exact oneMemPow (by linear_combination -h - heq)
      | exact powBoundInProof (by linear_combination h) | exact powBoundInProof (by linear_combination -h)
      | exact powBoundInProof (by linear_combination h + heq) | exact powBoundInProof (by linear_combination h - heq)
      | exact powBoundInProof (by linear_combination -h + heq) | exact powBoundInProof (by linear_combination -h - heq)
      | exact oneBound (by linear_combination h) | exact oneBound (by linear_combination -h)
      | exact oneBound (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (surjectiveSig q)
    have : coordinateWronskian D (subMemSubmodule a ζ q) x y = rNeAlgebraMap ζ q.1 x * rNeAlgebraMap ζ q.1 y * coordinateWronskian D a (sig q x) (sig q y) := by
      simp only [coordinateWronskian, chartImpl, Derivation.leibniz, valueEqZero_1370 D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (algebraMapInProof_147 _ _ fun h => hxy (hinj h)) <;>
      (unfold rNeAlgebraMap; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem sigIdentity_8 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool) (h : ToMultisetCondition D w δ (subMemSubmodule a ζ q)) :
    (w (a (sig q 0)) < maxCoordinateValuation w a ∧ w (a (sig q 1)) < maxCoordinateValuation w a ∧ w (a (sig q 2)) = maxCoordinateValuation w a ∧
      w (a (sig q 3)) = maxCoordinateValuation w a) ∨
    (w (a 0) = maxCoordinateValuation w a ∧ w (a 1) = maxCoordinateValuation w a ∧ w (a 2) = maxCoordinateValuation w a ∧ w (a 3) = maxCoordinateValuation w a ∧
      w (coordinateWronskian D a (sig q 0) (sig q 1)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (sig q 1) (sig q 0)) < univSup_22 D w a ∧ w (coordinateWronskian D a (sig q 2) (sig q 3)) < univSup_22 D w a ∧
      w (coordinateWronskian D a (sig q 3) (sig q 2)) < univSup_22 D w a) := by
  have hb := addIdentity_273 D a hz hs q
  rcases univSupIdentity_8 D w δ a (subMemSubmodule a ζ q) (sig q) (surjectiveSig q) (rNeAlgebraMap ζ q.1) (valueEqZero_1370 D hz q.1)
    (oneIdentity_292 w hz q.1) (chartImpl a ζ q) hb.ne hb.eq h with h | ⟨hallImpl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hallImpl 0, hallImpl 1, hallImpl 2, hallImpl 3, h⟩

set_option maxHeartbeats 800000 in
theorem isomorphicImpl (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q q' : Fin 3 × Bool) (h : ToMultisetCondition D w δ (subMemSubmodule a ζ q))
    (h' : ToMultisetCondition D w δ (subMemSubmodule a ζ q')) : q'.1 = q.1 := by
  have i1Impl := sigIdentity_8 D w δ a hz hs q h
  have i2Impl := sigIdentity_8 D w δ a hz hs q' h'
  by_contra hNeInProof
  have heq := hs.eq
  have hne0 := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at hNeInProof <;> cases s <;> cases s' <;>
    simp [sig] at i1Impl i2Impl <;>
    rcases i1Impl with ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ | ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6, powBoundAddBoundLe, mulLePow_7, powBoundInProof_43⟩ <;>
    rcases i2Impl with ⟨y1Impl, y2, hRLeY, maxInProof⟩ | ⟨y1Impl, y2, hRLeY, maxInProof, ofRealInv, hAddEqCastAdd, hMulEqCastMul, hPowEqPowMul_4⟩ <;>
    first
    | order
    | exact valuePos_189 D w a heq hne0 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact colEqOne D w a heq hne0 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact valuePosLinearCombination D w a heq hne0 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
include hap

theorem matrixIdentity_152 (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem matrixEqY_2 : w (δ 1) ≤ w 2 := by
  have h := matrixIdentity_152 w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem mulBoundInProof_470 (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact matrixIdentity_152 w δ hap x y

theorem powBoundInProof_433 (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (mulBoundInProof_470 w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem addBound_631 (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := mulBoundInProof_470 w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (matrixEqY_2 w δ hap) l)

theorem powBoundInProof_969 (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := mulBoundInProof_470 w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := powBoundInProof_433 w δ hap h⁻¹ hk 7
  have e3Impl := addBound_631 w δ hap h hh
  have mulIdentity_213 : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' mulIdentity_213 e3Impl
    _ = w 2 := one_mul _

end approx

theorem symbolEqPow (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem equivPermIdentity_5 (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
  simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem subEqEquivPerm (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (hNeInProof : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : eighthPowerDifference b ≠ 0) (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ b - equivPermLam_2 D δ (existsFrameFlat b) =
      -(eighthPowerDifference b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (coordinateWronskian D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := hNeInProof 0; have h1 := hNeInProof 1; have h3 := hNeInProof 3
  have hg : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := symbolEqPow D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) hg hh
  have singleIdentity : equivPermLam_2 D δ (existsFrameFlat b) = eighthPowerDifference b * -lam D b *
      symbol D δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : eighthPowerDifference b / b 1 ^ 8 = (eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have e3Impl : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have e4 : lam D (existsFrameFlat b) = -lam D b := by
      simp only [lam, coordinateWronskian, existsFrameFlat]; simp; field_simp; ring
    rw [← e2, ← e3Impl, ← e4, ← equivPermIdentity_5 b heq]
    rfl
  have heightLeExp : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, coordinateWronskian]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have lamBinEntropy : D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * coordinateWronskian D b 1 0 / (eighthPowerDifference b * b 1) := by
    have hb : eighthPowerDifference b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, coordinateWronskian]
    have hSubEqMvPolynomial : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [singleIdentity]
  unfold equivPermLam_2
  rw [lamBinEntropy, heightLeExp] at s
  generalize δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (eighthPowerDifference b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem subLeMax_7 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hNeInProof : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : eighthPowerDifference b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hallImpl : ∀ i, w (b i) = maxCoordinateValuation w b) :
    w (equivPermLam_2 D δ b - equivPermLam_2 D δ (existsFrameFlat b)) ≤ max (eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2) (pairedWronskianRatio D w b * maxWronskianRatio D w b) := by
  have hN := valuePos_92 w b hNeInProof
  have inlInr : maxCoordinateValuation w b ≠ 0 := ne_of_gt hN
  have hg : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNeInProof 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hPowBoundIdentity_8 := powBoundInProof_969 w δ hap hw (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) hg hh
  have hAddBoundIdentity_5 := addBound_631 w δ hap (b 1 / b 3) hh
  rw [subEqEquivPerm D δ b hNeInProof heq hbe h2]
  generalize (δ ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((eighthPowerDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at hPowBoundIdentity_8 ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at hAddBoundIdentity_5 ⊢
  have matrixInProof_104 : w (eighthPowerDifference b / b 3 ^ 8) = eighthPowerGapRatio w b := by rw [Valuation.map_div, map_pow, hallImpl 3]; rfl
  have isWeightedHomogeneousIffFilter : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, hallImpl, hallImpl, div_self inlInr]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, hallImpl, hallImpl, div_self inlInr]
  have hN2 : (0 : Γ) < maxCoordinateValuation w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ maxWronskianRatio D w b := by
    rw [lam, Valuation.map_div, map_mul, hallImpl, hallImpl, ← sq, maxWronskianRatio, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (coordinateWronskian D b 1 0 / (b 1 * b 3)) ≤ pairedWronskianRatio D w b := by
    rw [Valuation.map_div, map_mul, hallImpl, hallImpl, ← sq, pairedWronskianRatio, div_le_div_iff_of_pos_right hN2,
      valuationMapNegEq_13]
    exact le_max_left _ _
  have hValuationIdentity_101 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have submoduleInProof_20 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, isWeightedHomogeneousIffFilter, one_pow, div_one, map_mul, map_mul,
      map_pow, matrixInProof_104, Valuation.map_div]
    calc eighthPowerGapRatio w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ hValuationIdentity_101).2 hPowBoundIdentity_8)
      _ = eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, isWeightedHomogeneousIffFilter, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' submoduleInProof_20 (le_trans hAddBoundIdentity_5 (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (coordinateWronskian D b 1 0 / (b 1 * b 3)) ≤ 1 * maxWronskianRatio D w b * pairedWronskianRatio D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = pairedWronskianRatio D w b * maxWronskianRatio D w b := by rw [one_mul, mul_comm]

end choiceCondition

namespace choiceCondition
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem aIdentity_28 (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext x; fin_cases x <;> rfl

theorem oneBound_293 (w : Valuation F Γ) (b : Fin 4 → F) (hNeInProof : ∀ i, b i ≠ 0) : firstPairValuationRatio w b ≤ 1 := by
  rw [firstPairValuationRatio, div_le_one₀ (valuePos_92 w b hNeInProof)]
  exact max_le (unfoldLeSupLe w b 0) (unfoldLeSupLe w b 1)

theorem maxIdentity_22 (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem unfoldLeAntisymmEq_2 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  have t := transfer D w b (existsFrameFlat b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [existsFrameFlat])
  show univSup_22 D w (existsFrameFlat b) / maxCoordinateValuation w (existsFrameFlat b) ^ 2 = univSup_22 D w b / maxCoordinateValuation w b ^ 2
  rw [t.2.2.2, unfoldLeAntisymmEq]

theorem nonnegativeIdentity_5 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio; rw [unfoldLeAntisymmEq, max_comm]; rfl

theorem unfoldEqInProof_12 (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio; rw [equivPermIdentity_5 b heq, unfoldLeAntisymmEq]

theorem univSupIdentity_9 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    univSup_4 D w δ (existsFrameFlat b) = univSup_4 D w δ b := by
  have hk : ∀ k, equivPermLam k (existsFrameFlat b) = equivPermLam (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold univSup_4
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem withLpIdentity [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hr : ToMultisetCondition D w δ b)
    (hr' : ToMultisetCondition D w δ (existsFrameFlat b)) :
    maxNonnegative_3 D w δ b = maxNonnegative_3 D w δ (existsFrameFlat b) ∧ maxNonnegativeNonnegative D w δ b = maxNonnegativeNonnegative D w δ (existsFrameFlat b) := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := valuePos_92 w b hNeInProof
  have hem : firstPairValuationRatio w b = 1 := by
    by_contra hc
    have hlt : firstPairValuationRatio w b < 1 := lt_of_le_of_ne (oneBound_293 w b hNeInProof) hc
    have hr2Impl := hr'
    unfold ToMultisetCondition at hr2Impl
    have ha : ¬ firstPairValuationRatio w (existsFrameFlat b) < 1 := by
      rcases maxEqUnivSup D w δ b hNeInProof heq hr with ⟨-, h2', h3Impl⟩ | ⟨hallImpl, -⟩
      · rw [firstPairValuationRatio, unfoldLeAntisymmEq, div_lt_one₀ hN]
        simp [existsFrameFlat, h2', h3Impl]
      · rw [firstPairValuationRatio, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [hallImpl 0, hallImpl 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), aIdentity_28] at hr2Impl
    exact hc hr2Impl.1
  have hr1 := hr
  unfold ToMultisetCondition at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨symbolInProof_4, hnb, -, -⟩ := hr1
  have hallImpl : ∀ i, w (b i) = maxCoordinateValuation w b := by
    rcases maxEqUnivSup D w δ b hNeInProof heq hr with ⟨hm, -⟩ | ⟨hallImpl, -⟩
    · rw [firstPairValuationRatio, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact hallImpl
  have close := subLeMax_7 D w δ b hNeInProof heq hbe h2 hw hap hallImpl
  have hValuationIdentity_78 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have submoduleInProof_20 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : eighthPowerGapRatio w b ^ 2 * maxWronskianRatio D w b ^ 4 ≤ weightedWronskianRatio D w b := by
    rw [weightedWronskianRatio, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le hValuationIdentity_78 (le_max_right _ _)), mul_comm (maxWronskianRatio D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) submoduleInProof_20)
  have hd : w (equivPermLam_2 D δ b - equivPermLam_2 D δ (existsFrameFlat b)) ^ 2 ≤
      max ((pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2) (weightedWronskianRatio D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (eighthPowerGapRatio w b * maxWronskianRatio D w b ^ 2) (pairedWronskianRatio D w b * maxWronskianRatio D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : maxNonnegative_3 D w δ b = maxNonnegative_3 D w δ (existsFrameFlat b) := by
    unfold maxNonnegative_3
    rw [nonnegativeIdentity_5, unfoldLeAntisymmEq_2, unfoldEqInProof_12 w b heq, symbolInProof_4, hem, one_pow]
    have hp : weightedWronskianRatio D w (existsFrameFlat b) = weightedWronskianRatio D w b := by
      unfold weightedWronskianRatio; rw [unfoldEqInProof_12 w b heq, unfoldLeAntisymmEq_2, hem, symbolInProof_4]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact maxIdentity_22 w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold maxNonnegativeNonnegative
  rw [← hz2, hem, symbolInProof_4, unfoldLeAntisymmEq_2, nonnegativeIdentity_5, univSupIdentity_9]

end choiceCondition

theorem choiceCondition : ChoiceCondition := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨choiceCondition.addIdentity_273 D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, ToMultisetCondition D w δ (subMemSubmodule a ζ q0) → q0.1 = q.1 →
      maxNonnegative_3 D w δ (subMemSubmodule a ζ q0) = maxNonnegative_3 D w δ (subMemSubmodule a ζ q) ∧
      maxNonnegativeNonnegative D w δ (subMemSubmodule a ζ q0) = maxNonnegativeNonnegative D w δ (subMemSubmodule a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : SubMatrixRelEqCases D (evalEqZero_3 ζ i0 a) := by
      simpa [subMemSubmodule, resultantIffRoots] using choiceCondition.addIdentity_273 D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [subMemSubmodule, resultantIffRoots] at h0 hq ⊢
      exact choiceCondition.withLpIdentity D w δ _ hb hw hap h0 hq
    · simp only [subMemSubmodule, resultantIffRoots] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := choiceCondition.withLpIdentity D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := choiceCondition.isomorphicImpl D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => choiceCondition.isomorphicImpl D w δ a hz hs q q' hq hq'⟩
  · unfold xi2; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold padicIntIffValuation; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end Arithmetic.FourTermEighthPowers
