import P.DiophantineApplications.WronskianRatioBounds.PowBoundOneBound

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem oneIdentity_91 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) : w t = 1 := by
  have h := hw.2 Polynomial.X
  simpa using h

theorem hcInProof_2 {V : Type} (S : V → DualNumberInProof 2 K F D) {t g : F} {c : K}
    (hN : ∀ x, InfDetFinDimData K (S x).finsuppStrictBound) (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (S x).finsuppStrictBound.IsEquiv w)
    (h : ∀ x, (∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound g ≤ (S x).finsuppStrictBound (ι c)) :
    Le K t g ‖c‖ := by
  intro w hw c' hc'
  obtain ⟨x, hx⟩ := hcov w hw
  have h1 := h x ⟨w, hw, hx⟩
  have h2 : (S x).finsuppStrictBound (ι c) ≤ (S x).finsuppStrictBound (ι c') := ((hN x) c c').2 hc'
  exact (hx g (ι c')).1 (h1.trans h2)

theorem scaleIsEmptyOrNonempty {V : Type} [Finite V] (S : V → DualNumberInProof 2 K F D) {t g : F}
    (hN : ∀ x, InfDetFinDimData K (S x).finsuppStrictBound) (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (S x).finsuppStrictBound.IsEquiv w)
    (h : ∀ x, (∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound g < 1) :
    LtImpl K t g 1 := by
  choose c hc using fun x => (S x).scale g
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, zero_lt_one, fun w hw => ?_⟩
    obtain ⟨x, _⟩ := hcov w hw
    exact (IsEmpty.false x).elim
  · let f : V → ℝ := fun x => if (∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w) then ‖c x‖ else 0
    obtain ⟨x0, hx0⟩ := Finite.exists_max f
    refine ⟨f x0, ?_, fun w hw c' hc' => ?_⟩
    · simp only [f]
      split_ifs with hG
      · have h1 := h x0 hG
        rw [hc x0] at h1
        have h5 : ¬ ‖(1:K)‖ ≤ ‖c x0‖ := fun h2 => by
          have h6Impl := ((hN x0) 1 (c x0)).2 h2
          rw [map_one, map_one] at h6Impl
          exact absurd h1 (not_lt.2 h6Impl)
        simpa using not_le.1 h5
      · exact zero_lt_one
    · obtain ⟨x, hx⟩ := hcov w hw
      have hG : ∃ w ∈ valuationInProof K t, (S x).finsuppStrictBound.IsEquiv w := ⟨w, hw, hx⟩
      have h3 : ‖c x‖ ≤ ‖c'‖ := by
        have h7 := hx0 x
        simp only [f, if_pos hG] at h7
        exact h7.trans hc'
      have h4 : (S x).finsuppStrictBound g ≤ (S x).finsuppStrictBound (ι c') := by rw [hc x]; exact ((hN x) _ _).2 h3
      exact (hx g (ι c')).1 h4

end

section
variable {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)

theorem leSupMemUnivLe_2 (i : Fin 4) : v (a i) ≤ maxCoordinateValuation v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)

theorem existsExistsMemEqSupUniv : ∃ i, v (a i) = maxCoordinateValuation v a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  exact ⟨i, hi.symm⟩

theorem leAntisymmFinCasesEq : maxCoordinateValuation v (existsFrameFlat a) = maxCoordinateValuation v a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv v (existsFrameFlat a)
    rw [← hi]
    fin_cases i <;> simp [existsFrameFlat] <;> exact leSupMemUnivLe_2 v a _
  · obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv v a
    rw [← hi]
    have e : ∀ j : Fin 4, ∃ k : Fin 4, existsFrameFlat a k = a j := fun j => by
      fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := e i
    rw [← hk]
    exact leSupMemUnivLe_2 v _ k

end

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem leMaxLeftLeMaxRightEq {x y : F} {M : Γ} (hM : M ≠ 0) (hmax : max (v x) (v y) = M)
    (hs : v (x ^ 8 - y ^ 8) < M ^ 8) : v x = M ∧ v y = M := by
  have hx : v x ≤ M := hmax ▸ le_max_left _ _
  have hy : v y ≤ M := hmax ▸ le_max_right _ _
  by_contra hc
  rcases max_choice (v x) (v y) with h | h
  · have hAevalEqRange : v x = M := h.symm.trans hmax
    have toExtInProof_19 : v y < M := lt_of_le_of_ne hy (fun e => hc ⟨hAevalEqRange, e⟩)
    have h8Impl : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow, hAevalEqRange]; exact pow_lt_pow_left₀ toExtInProof_19 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h8Impl, map_pow, hAevalEqRange] at hs
    exact lt_irrefl _ hs
  · have toExtInProof_19 : v y = M := h.symm.trans hmax
    have hAevalEqRange : v x < M := lt_of_le_of_ne hx (fun e => hc ⟨e, toExtInProof_19⟩)
    have h8Impl : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, toExtInProof_19]; exact pow_lt_pow_left₀ hAevalEqRange zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, toExtInProof_19] at hs
    exact lt_irrefl _ hs

theorem powStrictBound_30 {x y z : F} {M : Γ} (hx : v x < M) (hy : v y < M) (hz : v z < M) :
    v (x ^ 8 + y ^ 8 - z ^ 8) < M ^ 8 := by
  have p : ∀ {g : F}, v g < M → v (g ^ 8) < M ^ 8 := fun hg => by
    rw [map_pow]; exact pow_lt_pow_left₀ hg zero_le' (by norm_num)
  exact lt_of_le_of_lt ((v.map_sub _ _).trans (max_le_max (v.map_add _ _) le_rfl))
    (max_lt (max_lt (p hx) (p hy)) (p hz))

theorem mStrictBound {x : F} {M : Γ} (h : v (x ^ 8) < M ^ 8) : v x < M := by
  by_contra hc
  have : M ^ 8 ≤ v x ^ 8 := pow_le_pow_left₀ zero_le' (not_lt.1 hc) 8
  rw [map_pow] at h
  exact absurd h (not_lt.2 this)

theorem powStrictBound_21 {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F}
    (hNeInProof : ∀ i, a i ≠ 0) (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h13 : v (a 1) = v (a 3)) (s : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots s a)) :
    (∀ i, v (a i) = maxCoordinateValuation v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation v a ^ 8 := by
  have hle := leSupMemUnivLe_2 v a
  have hM : maxCoordinateValuation v a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (hNeInProof 0))) (hle 0))
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  obtain ⟨i0, hi0Impl⟩ := existsExistsMemEqSupUniv v a
  have hMaxEqBy_33 : ¬ max (v (a 0)) (v (a 1)) < maxCoordinateValuation v a := by
    intro h
    have h0 : v (a 0) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_left _ _) h
    have h1 : v (a 1) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : v (a 3) < maxCoordinateValuation v a := h13 ▸ h1
    have h2 : v (a 2) < maxCoordinateValuation v a := mStrictBound v (by
      have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]; exact powStrictBound_30 v h0 h3 h1)
    fin_cases i0 <;> simp at hi0Impl <;> simp_all
  have hMaxEqBy_49 : ¬ max (v (a 2)) (v (a 3)) < maxCoordinateValuation v a := by
    intro h
    have h2 : v (a 2) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_left _ _) h
    have h3 : v (a 3) < maxCoordinateValuation v a := lt_of_le_of_lt (le_max_right _ _) h
    have h1 : v (a 1) < maxCoordinateValuation v a := h13 ▸ h3
    have h0 : v (a 0) < maxCoordinateValuation v a := mStrictBound v (by
      have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]; exact powStrictBound_30 v h1 h2 h3)
    fin_cases i0 <;> simp at hi0Impl <;> simp_all
  have hMaxEqLeAntisymm : max (v (a 0)) (v (a 1)) = maxCoordinateValuation v a := le_antisymm (max_le (hle 0) (hle 1)) (not_lt.1 hMaxEqBy_33)
  have hMaxEqLeAntisymm_2 : max (v (a 2)) (v (a 3)) = maxCoordinateValuation v a := le_antisymm (max_le (hle 2) (hle 3)) (not_lt.1 hMaxEqBy_49)
  have fin : v (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation v a ^ 8 → (∀ i, v (a i) = maxCoordinateValuation v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation v a ^ 8 := by
    intro h3
    obtain ⟨p0, p1⟩ := leMaxLeftLeMaxRightEq v hM hMaxEqLeAntisymm h3
    obtain ⟨p2, p3Impl⟩ := leMaxLeftLeMaxRightEq v hM hMaxEqLeAntisymm_2 (by rw [e2]; exact h3)
    exact ⟨fun i => by fin_cases i <;> assumption, h3⟩
  have hpos : 0 < maxCoordinateValuation v a := zero_lt_iff.2 hM
  have hSubalgebraEqMulNonneg_3 : 0 < maxCoordinateValuation v a ^ 8 := pow_pos hpos 8
  cases s
  · have hs : FourTermEighthPowers.resultantIffRoots false a = a := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    split_ifs at hR with hem
    · exact absurd ((div_lt_one₀ hpos).1 (by     simpa [FourTermEighthPowers.firstPairValuationRatio] using hem)) hMaxEqBy_33
    · apply fin
      have := hR.2.1
      simp only [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference] at this
      exact (div_lt_one₀ hSubalgebraEqMulNonneg_3).1 this
  · have hs : FourTermEighthPowers.resultantIffRoots true a = existsFrameFlat a := by simp [FourTermEighthPowers.resultantIffRoots]
    rw [hs] at hR
    unfold FourTermEighthPowers.ToMultisetCondition at hR
    have hA := leAntisymmFinCasesEq v a
    split_ifs at hR with hem
    · simp only [FourTermEighthPowers.firstPairValuationRatio, hA] at hem
      exact absurd ((div_lt_one₀ hpos).1 (by simpa      [existsFrameFlat] using hem)) hMaxEqBy_49
    · apply fin
      have := hR.2.1
      simp only [FourTermEighthPowers.eighthPowerGapRatio, FourTermEighthPowers.eighthPowerDifference, hA] at this
      rw [← e2]
      exact (div_lt_one₀ hSubalgebraEqMulNonneg_3).1 (by simpa [existsFrameFlat] using this)

end
end Arithmetic.TwoAdicEighthPowers
