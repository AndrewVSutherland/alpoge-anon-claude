module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IteCondEqFalseIteCondEqTrue

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.NEqNumLeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem flat :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      (∀ p : R.supp, ∀ b : Fin subalgebraInProof.I,
        (R.L' p).LocalResolutionDataNatSumLeFlatData subalgebraInProof.a₀ (fun k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b} => R.S k.1) subalgebraInProof.sc.n ⌈subalgebraInProof.x ^ (a + 3)⌉₊) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ?_⟩
  refine ⟨max 8 (15 + 3 * ((a + 12) * cH + 10 * (a + 8))), fun subalgebraInProof R hx p b => ?_⟩
  have hSubalgebraEqPowNonneg : 8 ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hxC : 15 + 3 * ((a + 12) * cH + 10 * (a + 8)) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have hCLeH : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have hE1 : 1 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hLe_62 := subalgebraInProof.hLe_3
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hValuePos_9
  have existsCongr : 0 < R.valuationBound_2 := div_pos hη (by linarith)
  have hValuationBoundEqDivLeSelf : R.valuationBound_2 ≤ subalgebraInProof.η := div_le_self hη.le hM
  have hValuationBoundIdentity_14 : R.valuationBound_2 ≤ 1 / 10 := by linarith
  have hSubalgebraEqBy_2 : subalgebraInProof.x ≤ (R.q₀ : ℝ) := by
    have h1 : subalgebraInProof.x ≤ subalgebraInProof.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hE1
    exact h1.trans R.hSubalgebraBound_2
  have hq0Impl : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
  have hLogIdentity_8 : Real.log subalgebraInProof.x ≤ R.shiftLastCoord := Real.log_le_log hx0 hSubalgebraEqBy_2
  have hL2 : 2 ≤ R.shiftLastCoord := by
    have he : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.exp 2 ≤ R.q₀ := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 2) this
    rw [Real.log_exp] at h2
    exact h2
  have hT : (1 : ℝ) ≤ subalgebraInProof.sc.T ^ c := one_le_pow₀ (by linarith [subalgebraInProof.sc.tEqLeSelfPowLe])
  have hh : 1 ≤ subalgebraInProof.h := hT.trans subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have ha₀ : 0 < subalgebraInProof.a₀ := mul_pos (by linarith) hx0
  have hn : subalgebraInProof.x ≤ (subalgebraInProof.sc.n : ℝ) := by rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]; exact Nat.le_ceil _
  have hnm : ∀ ν τ u, polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ≠ 0 →
      (subalgebraInProof.start ν : ℝ) * subalgebraInProof.η ≤ u ∧ u < subalgebraInProof.start ν * subalgebraInProof.η + β₀ ∧ ∃ j, subalgebraInProof.ψ ν τ j ≠ 0 :=
    fun ν τ u h => LeEdivIffMulLeIteCondEqFalseTheory.scalarColumnImageNeZero hη (fun j hj => subalgebraInProof.ψ_zero ν τ j hj) h
  have hPolyDistinct : ∀ ν τ u, polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ≠ 0 →
      0 ≤ u ∧ u < Real.log subalgebraInProof.x := by
    intro ν τ u h
    obtain ⟨h1, h2, -⟩ := hnm ν τ u h
    have := subalgebraInProof.powBoundInProof_61 ν
    exact ⟨le_trans (by positivity) h1, by linarith⟩
  have hnd : ∀ ν ν' τ u, ν ≠ ν' → subalgebraInProof.detEqFromCols ν = subalgebraInProof.detEqFromCols ν' →
      polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ≠ 0 →
      polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν' τ j : ℝ)) (subalgebraInProof.start ν') u ≠ 0 → False := by
    intro ν ν' τ u hNeInProof hb h h'
    obtain ⟨h1, h2, h3⟩ := hnm ν τ u h
    obtain ⟨h1Impl, h2', h3Impl⟩ := hnm ν' τ u h'
    rcases subalgebraInProof.matrixInProof_15 ν ν' hNeInProof hb τ h3 h3Impl with hc | hc <;> linarith
  have hSubalgebraEqBy_38 : ∀ b' τ u, 0 ≤ subalgebraInProof.repEqZero b' τ u := by
    intro b' τ u; unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
    exact Finset.sum_nonneg fun ν _ => LeEdivIffMulLeIteCondEqFalseTheory.scalarColumnImageNonneg _ _ _ _
  have hSubalgebraIdentity_73 : ∀ b' τ u, ∃ m : ℕ, subalgebraInProof.repEqZero b' τ u = m := by
    intro b' τ u; unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
    refine Finset.sum_induction _ (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩
      fun ν _ => LeEdivIffMulLeIteCondEqFalseTheory.polyEqM _ _ _ _
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have hSubalgebraEqBy_34 : ∀ b' τ u, subalgebraInProof.repEqZero b' τ u ≤ subalgebraInProof.sc.n := by
    intro b' τ u; unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
    by_cases h : ∃ ν, subalgebraInProof.detEqFromCols ν = b' ∧ polyInProof subalgebraInProof.η (fun j => (subalgebraInProof.ψ ν τ j : ℝ)) (subalgebraInProof.start ν) u ≠ 0
    · obtain ⟨ν, zMod_272, hν⟩ := h
      rw [Finset.sum_eq_single_of_mem ν (by simp [zMod_272]) ?_]
      · have := subalgebraInProof.num_le ν
        exact (LeEdivIffMulLeIteCondEqFalseTheory.scalarColumnImageLeAdd (M := subalgebraInProof.num ν) (fun j => subalgebraInProof.hNumBound ν τ j) u).trans (by linarith)
      · intro ν' hν' hNeInProof; by_contra hc
        exact hnd ν' ν τ u hNeInProof ((Finset.mem_filter.1 hν').2.trans zMod_272.symm) hc hν
    · push Not at h
      rw [Finset.sum_eq_zero fun ν hν => h ν (Finset.mem_filter.1 hν).2]; positivity
  have hValuationBoundDistinct_2 : ∀ b' (i : ℕ) τ u, logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b') i τ u ≠ 0 →
      R.shiftLastCoord ≤ u ∧ u < 2 * R.shiftLastCoord := by
    intro b' i τ u h
    have hp : mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b') τ u ≠ 0 := by
      unfold logInProof_36 at h; split_ifs at h
      · exact h
      · exact absurd rfl h
    constructor
    · by_contra hc; push Not at hc
      exact hp (valueEqZero_296 existsCongr τ (Or.inl hc))
    · by_contra hc; push Not at hc
      exact hp (valueEqZero_296 existsCongr τ (Or.inr hc))
  have hpc : ∀ b' (i : ℕ) τ u, logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b') i τ u = 0 ∨
      logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b') i τ u = mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b') τ u := by
    intro b' i τ u; unfold logInProof_36; split_ifs <;> simp
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := by
    intro k τ u; cases k with
    | inl ν => exact LeEdivIffMulLeIteCondEqFalseTheory.scalarColumnImageNonneg _ _ _ _
    | inr bi =>
      show 0 ≤ logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      exact valueNonneg_142 (hSubalgebraEqBy_34 bi.1) τ u
  have hBiInProof : ∀ k τ u, ∃ m : ℕ, R.S k τ u = m := by
    intro k τ u; cases k with
    | inl ν => exact LeEdivIffMulLeIteCondEqFalseTheory.polyEqM _ _ _ _
    | inr bi =>
      show ∃ m : ℕ, logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u = m
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · exact ⟨0, by simp⟩
      · exact mIdentity_23 (hSubalgebraEqBy_38 bi.1) (hSubalgebraEqBy_34 bi.1) (hSubalgebraIdentity_73 bi.1) τ u
  have hSLeMul : ∀ k τ u, R.S k τ u ≤ subalgebraInProof.sc.n := by
    intro k τ u; cases k with
    | inl ν =>
      have := subalgebraInProof.num_le ν
      exact (LeEdivIffMulLeIteCondEqFalseTheory.scalarColumnImageLeAdd (M := subalgebraInProof.num ν) (fun j => subalgebraInProof.hNumBound ν τ j) u).trans (by linarith)
    | inr bi =>
      show logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u ≤ subalgebraInProof.sc.n
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · positivity
      · exact nBound_6 (hSubalgebraEqBy_38 bi.1) τ u
  have hShiftLastCoordEqBy_3 : ∀ k τ u, R.S k τ u ≠ 0 → 0 ≤ u ∧ u < 2 * R.shiftLastCoord := by
    intro k τ u h; cases k with
    | inl ν => have := hPolyDistinct ν τ u h; exact ⟨this.1, by linarith⟩
    | inr bi => have := hValuationBoundDistinct_2 bi.1 bi.2 τ u h; exact ⟨by linarith, this.2⟩
  have hSubalgebra : ∀ k k' τ u, R.subalgebraInProof_18 k = R.subalgebraInProof_18 k' → k ≠ k' → R.S k τ u = 0 ∨ R.S k' τ u = 0 := by
    intro k k' τ u hb hNeInProof
    by_contra hc; push Not at hc; obtain ⟨h, h'⟩ := hc
    cases k with
    | inl ν => cases k' with
      | inl ν' => exact hnd ν ν' τ u (fun e => hNeInProof (by rw [e])) hb h h'
      | inr bi' => have := hPolyDistinct ν τ u h; have := (hValuationBoundDistinct_2 bi'.1 bi'.2 τ u h').1; linarith
    | inr bi => cases k' with
      | inl ν' => have := hPolyDistinct ν' τ u h'; have := (hValuationBoundDistinct_2 bi.1 bi.2 τ u h).1; linarith
      | inr bi' =>
        obtain ⟨b1Impl, i⟩ := bi; obtain ⟨b2Impl, i'⟩ := bi'
        have hb' : b1Impl = b2Impl := hb
        subst hb'
        have hii : (i : ℕ) ≠ i' := fun e => hNeInProof (by rw [Fin.ext e])
        rcases unfoldIfNegEq (η' := R.valuationBound_2) (L := R.shiftLastCoord) (n := subalgebraInProof.sc.n) (F := subalgebraInProof.repEqZero b1Impl) hii τ u with e | e
        · exact h e
        · exact h' e
  refine
    { hValuePos_22 := ha₀
      nonneg := fun k τ u => hS0 k.1 τ u
      nat := fun k τ u => hBiInProof k.1 τ u
      sum_le := ?_
      disjointSpan := fun k k' τ u hNeInProof => hSubalgebra k.1 k'.1 τ u (k.2.trans k'.2.symm) (fun e => hNeInProof (Subtype.ext e))
      subInProof := ?_
      supp := ?_
      singleIdentity_5 := ?_ }
  · intro τ u
    by_cases h : ∃ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, R.S k.1 τ u ≠ 0
    · obtain ⟨mvPolynomialInProof, hk0Impl⟩ := h
      rw [Finset.sum_eq_single mvPolynomialInProof (fun k _ hNeInProof => (hSubalgebra k.1 mvPolynomialInProof.1 τ u (k.2.trans mvPolynomialInProof.2.symm)
        (fun e => hNeInProof (Subtype.ext e))).resolve_right hk0Impl) (by simp)]
      exact hSLeMul mvPolynomialInProof.1 τ u
    · push Not at h; rw [Finset.sum_eq_zero fun k _ => h k]; positivity
  · rintro ⟨k, hk⟩
    have hl2Impl : (1 : ℝ) / 10 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    cases k with
    | inl ν =>
      refine ⟨subalgebraInProof.start ν * subalgebraInProof.η, fun τ u h => ?_⟩
      obtain ⟨h1, h2, -⟩ := hnm ν τ u h
      have := R.hLogBound_23
      exact ⟨h1, by linarith⟩
    | inr bi =>
      obtain ⟨hW, hWleImpl⟩ := logPos_22 existsCongr hValuationBoundIdentity_14
      refine ⟨(((⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logInProof_59 R.valuationBound_2 : ℝ)) * R.valuationBound_2,
        fun τ u h => ?_⟩
      have hz : u < (((⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logInProof_59 R.valuationBound_2 : ℝ)) * R.valuationBound_2 ∨
          (((⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (logInProof_59 R.valuationBound_2 : ℝ)) * R.valuationBound_2 ≤ u →
          logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero bi.1) bi.2 τ u = 0 := fun hvImpl =>
        logEqZero_8 existsCongr hValuationBoundIdentity_14 _ τ (by exact_mod_cast hvImpl)
      have h' : ¬ _ := fun hvImpl => h (hz hvImpl)
      push Not at h'
      have hidImpl : (((⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (logInProof_59 R.valuationBound_2 : ℝ)) * R.valuationBound_2 =
          (((⌈R.shiftLastCoord / R.valuationBound_2⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (logInProof_59 R.valuationBound_2 : ℝ)) * R.valuationBound_2 +
            R.valuationBound_2 * (logInProof_59 R.valuationBound_2 : ℝ) := by ring
      exact ⟨h'.1, by linarith [h'.2]⟩
  · rintro ⟨k, hk⟩ τ u h
    obtain ⟨hu0, hu2⟩ := hShiftLastCoordEqBy_3 k τ u h
    have hβ : (R.L' p).g.β = R.β := R.hEqInProof_5 p.1 p.2
    have h3 : Real.exp (3 * R.shiftLastCoord) = (R.q₀ : ℝ) ^ 3 := by
      unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
      rw [show 3 * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log hq0Impl]
    constructor
    · rw [hβ, R.β_eq, ← h3, Real.exp_neg]
      show subalgebraInProof.h * subalgebraInProof.x / _ < subalgebraInProof.h * subalgebraInProof.x * _
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left ha₀ (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith))
    · have htop := R.hSubalgebraLeExp p.1 p.2
      have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc subalgebraInProof.a₀ * Real.exp (-u) ≤ subalgebraInProof.a₀ := mul_le_of_le_one_right ha₀.le hle1
        _ ≤ _ := by
          show subalgebraInProof.h * subalgebraInProof.x ≤ (R.pl p.1 p.2).g.β * Real.exp ((((R.pl p.1 p.2).intermediateFieldAlgebraicClosure - (R.pl p.1 p.2).m₁ : ℕ) : ℝ) *
            (R.pl p.1 p.2).N₁ * (R.pl p.1 p.2).g.η)
          rw [Nat.cast_sub (R.pl p.1 p.2).hLe_27, R.hEqInProof_5 p.1 p.2]
          exact htop
  · intro τ
    set m := ⌈β₀ / subalgebraInProof.η⌉₊ with hm
    have hLogEqBy_22 : β₀ ≤ m * subalgebraInProof.η := by
      have := Nat.le_ceil (β₀ / subalgebraInProof.η); rwa [div_le_iff₀ hη] at this
    set D : Finset ℝ := (Finset.univ.filter (fun ν => subalgebraInProof.detEqFromCols ν = b)).biUnion
      (fun ν => (Finset.range (m + 1)).image (fun j : ℕ => ((subalgebraInProof.start ν : ℝ) + j) * subalgebraInProof.η)) with hD
    set SSImpl : Finset ℤ := ((Finset.range (R.evalIdentity_12 + 2)).image
        (fun j : ℕ => ⌈R.shiftLastCoord / R.valuationBound_2⌉ + (j : ℤ) * (logInProof_59 R.valuationBound_2 : ℤ))) ∪ {⌊2 * R.shiftLastCoord / R.valuationBound_2⌋} ∪
      D.biUnion (fun d => {⌊(d + R.shiftLastCoord) / R.valuationBound_2⌋ - 1, ⌊(d + R.shiftLastCoord) / R.valuationBound_2⌋, ⌊(d + R.shiftLastCoord) / R.valuationBound_2⌋ + 1})
      with extInProof_4
    have hFc : ∀ v v', v ≤ v' → (∀ d ∈ D, d < v ∨ v' < d) → subalgebraInProof.repEqZero b τ v = subalgebraInProof.repEqZero b τ v' := by
      intro v v' hvv hd
      unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
      refine Finset.sum_congr rfl fun ν hν =>
        LeEdivIffMulLeIteCondEqFalseTheory.polyIdentity_5 hη m hLogEqBy_22 (fun j hj => subalgebraInProof.ψ_zero ν τ j hj) hvv fun j hj => hd _ ?_
      exact Finset.mem_biUnion.2 ⟨ν, by simpa using hν, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
    have key : ∀ (k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}) (v v' : ℝ), v ≤ v' →
        (∀ z ∈ D ∪ SSImpl.image (fun z : ℤ => (z : ℝ) * R.valuationBound_2), z < v ∨ v' < z) →
        R.S k.1 τ v = R.S k.1 τ v' := by
      rintro ⟨k, hk⟩ v v' hvv hs
      have boundedDegree_140 : ∀ d ∈ D, d < v ∨ v' < d := fun d hd => hs d (Finset.mem_union_left _ hd)
      have hsS : ∀ z ∈ SSImpl, (z : ℝ) * R.valuationBound_2 < v ∨ v' < z * R.valuationBound_2 := fun z hz =>
        hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      cases k with
      | inl ν =>
        have hk' : subalgebraInProof.detEqFromCols ν = b := hk
        refine LeEdivIffMulLeIteCondEqFalseTheory.polyIdentity_5 hη m hLogEqBy_22 (fun j hj => subalgebraInProof.ψ_zero ν τ j hj) hvv fun j hj => boundedDegree_140 _ ?_
        exact Finset.mem_biUnion.2 ⟨ν, by simpa using hk', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
      | inr bi =>
        obtain ⟨b1Impl, i⟩ := bi
        have hb1 : b1Impl = b := hk
        subst b1Impl
        obtain ⟨hW, -⟩ := logPos_22 existsCongr hValuationBoundIdentity_14
        have hCommuteIdentity : (0 : ℤ) < (logInProof_59 R.valuationBound_2 : ℤ) := by exact_mod_cast hW
        have hHomogeneousIdentity : (i : ℕ) < R.evalIdentity_12 := i.2
        show logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) i τ v = logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) i τ v'
        rw [LeEdivIffMulLeIteCondEqFalseTheory.maxIdentity_44, LeEdivIffMulLeIteCondEqFalseTheory.maxIdentity_44]
        refine LeEdivIffMulLeIteCondEqFalseTheory.floorLeFloorDivLeDivOfNonnegRightEq existsCongr _ hvv fun z hz hz' => ?_
        obtain ⟨hz1Impl, hz2⟩ := LeEdivIffMulLeIteCondEqFalseTheory.uLtAdd existsCongr hz hz'
        have hnot : z + 1 ∉ SSImpl := by
          intro hm'
          rcases hsS _ hm' with h | h <;> push_cast at h <;> linarith
        have hcol : ∀ j : ℕ, j < R.evalIdentity_12 + 2 → ⌈R.shiftLastCoord / R.valuationBound_2⌉ + (j : ℤ) * (logInProof_59 R.valuationBound_2 : ℤ) ∈ SSImpl :=
          fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
        have hDz : ∀ d ∈ D, d < (z : ℝ) * R.valuationBound_2 - R.shiftLastCoord ∨ ((z : ℝ) + 2) * R.valuationBound_2 - R.shiftLastCoord < d := by
          intro d hd
          by_contra hc; push Not at hc
          have he1 : z ≤ ⌊(d + R.shiftLastCoord) / R.valuationBound_2⌋ := Int.le_floor.2 (by rw [le_div_iff₀ existsCongr]; linarith)
          have he2Impl : ⌊(d + R.shiftLastCoord) / R.valuationBound_2⌋ < z + 3 :=
            Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ existsCongr]; nlinarith)
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hF1Impl : subalgebraInProof.repEqZero b τ ((z : ℝ) * R.valuationBound_2 - R.shiftLastCoord) = subalgebraInProof.repEqZero b τ (((z : ℝ) + 1) * R.valuationBound_2 - R.shiftLastCoord) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp id fun h => by nlinarith
        have hMap_2 : subalgebraInProof.repEqZero b τ (((z : ℝ) + 1) * R.valuationBound_2 - R.shiftLastCoord) =
            subalgebraInProof.repEqZero b τ (((z : ℝ) + 2) * R.valuationBound_2 - R.shiftLastCoord) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp (fun h => by nlinarith) id
        refine LeEdivIffMulLeIteCondEqFalseTheory.maxIdentity_49 existsCongr hCommuteIdentity ?_ ?_ ?_ ?_ hF1Impl hMap_2
        · intro e; apply hnot; rw [e]; exact hcol i (by omega)
        · intro e; apply hnot; rw [e]
          have := hcol (i + 1) (by omega); push_cast at this; exact this
        · intro e; apply hnot; rw [e]
          have := hcol 0 (by omega); simpa using this
        · intro e; apply hnot; rw [e]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    refine ⟨D ∪ SSImpl.image (fun z : ℤ => (z : ℝ) * R.valuationBound_2), ?_, ?_⟩
    · have hDrestrict : (D.card : ℝ) ≤ subalgebraInProof.x * (m + 1) := by
        have h1 : D.card ≤ (Finset.univ.filter (fun ν => subalgebraInProof.detEqFromCols ν = b)).card * (m + 1) := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum (g := fun _ => m + 1) fun ν _ => Finset.card_image_le.trans (by simp)).trans ?_
          simp
        have h2 := subalgebraInProof.hUnivLeX b
        calc (D.card : ℝ) ≤ (((Finset.univ.filter (fun ν => subalgebraInProof.detEqFromCols ν = b)).card * (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ subalgebraInProof.x * (m + 1) := by push_cast; gcongr
      have hCardEqBy_133 : SSImpl.card ≤ (R.evalIdentity_12 + 2) + 1 + 3 * D.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_image_le.trans (by simp)) (by simp))) ?_
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun d _ => Finset.card_le_three).trans ?_
        simp [mul_comm]
      have hscImpl : (D ∪ SSImpl.image (fun z : ℤ => (z : ℝ) * R.valuationBound_2)).card ≤ D.card + SSImpl.card :=
        (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
      have hE0 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by linarith
      have hP : (R.evalIdentity_12 : ℝ) ≤ 3 + 3 * ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * subalgebraInProof.x := by
        have h1 : (R.evalIdentity_12 : ℝ) ≤ 3 * R.shiftLastCoord := logLeMul_3 existsCongr hValuationBoundIdentity_14 hL2
        have h2 : R.shiftLastCoord ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log subalgebraInProof.x := by
          unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
          have hq := R.hSubalgebraBound
          calc Real.log R.q₀ ≤ Real.log (2 * subalgebraInProof.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8))) :=
                Real.log_le_log hq0Impl hq
            _ = Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log subalgebraInProof.x := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
        have h3 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h5 := mul_le_mul_of_nonneg_left h3 hE0
        linarith
      have hcard : ((D ∪ SSImpl.image (fun z : ℤ => (z : ℝ) * R.valuationBound_2)).card : ℝ) ≤ subalgebraInProof.x ^ (a + 3) :=
        (Nat.cast_le.2 hscImpl).trans (LeEdivIffMulLeIteCondEqFalseTheory.finsuppLeCard hx1 hxC hE0 ha R.hValuePos_23 R.hLogBound_23 subalgebraInProof.hPowBound_8 hη hDrestrict hP
          (by omega))
      exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil _))
    · intro k u u' hs
      rcases le_total u u' with h | h
      · exact key k u u' h fun z hz => by
          have := hs z hz; rwa [min_eq_left h, max_eq_right h] at this
      · exact (key k u' u h fun z hz => by
          have := hs z hz; rwa [min_eq_right h, max_eq_left h] at this).symm

end ArtinLSeries.NEqNumLeTheory
