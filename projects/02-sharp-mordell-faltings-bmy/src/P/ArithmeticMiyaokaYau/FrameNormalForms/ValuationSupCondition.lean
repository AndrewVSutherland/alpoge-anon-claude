import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open scoped NNReal

namespace MetricENNRealTheory_2

variable {K : Type} [Field K]

def ValuationSupCondition (H : Finset K) (hH : H.Nonempty) (c : K) : Prop :=
  ∃ e : ℕ, ∀ β : Valuation K ℝ≥0, SourceContDiffAtCondition β → β c ≤ (H.sup' hH fun h => β h) ^ e

theorem matrixGtMvPolynomial {H : Finset K} (hH : H.Nonempty) (h1 : 1 ∈ H) (β : Valuation K ℝ≥0) :
    1 ≤ H.sup' hH fun h => β h := by
  calc (1 : ℝ≥0) = β 1 := (map_one β).symm
    _ ≤ _ := Finset.le_sup' (fun h => β h) h1

theorem algebraMapLeOne_34 {β : Valuation K ℝ≥0} (hβ : SourceContDiffAtCondition β) [CharZero K] (q : ℚ) :
    β (algebraMap ℚ K q) ≤ 1 := by
  have hnatImpl : ∀ n : ℕ, β (n : K) ≤ 1 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact (hβ n hn).le
  have hint : ∀ z : ℤ, β (z : K) ≤ 1 := fun z => by
    cases z with
    | ofNat n => rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hnatImpl n
    | negSucc n => rw [Int.cast_negSucc, Valuation.map_neg]; exact hnatImpl _
  rw [eq_ratCast, Rat.cast_def, map_div₀, hβ _ q.den_ne_zero, div_one]
  exact hint _

theorem adjoinInductionMem_3 [CharZero K] {H : Finset K} (hH : H.Nonempty) (h1 : 1 ∈ H) {c : K}
    (hc : c ∈ Algebra.adjoin ℚ (H : Set K)) : ValuationSupCondition H hH c := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨1, fun β _ => by rw [pow_one]; exact Finset.le_sup' (fun h => β h) (Finset.mem_coe.1 hx)⟩
  | algebraMap q => exact ⟨0, fun β hβ => by simpa using algebraMapLeOne_34 hβ q⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', heImpl⟩ := hy
    refine ⟨max e e', fun β hβ => Valuation.map_add_le _ ?_ ?_⟩
    · exact (he β hβ).trans (pow_le_pow_right₀ (matrixGtMvPolynomial hH h1 β) (le_max_left _ _))
    · exact (heImpl β hβ).trans (pow_le_pow_right₀ (matrixGtMvPolynomial hH h1 β) (le_max_right _ _))
  | mul x y _ _ hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', heImpl⟩ := hy
    refine ⟨e + e', fun β hβ => ?_⟩
    rw [map_mul, pow_add]
    exact mul_le_mul' (he β hβ) (heImpl β hβ)

theorem mBound_3 {β : Valuation K ℝ≥0} {M : ℝ≥0} (hM : 1 ≤ M) (d : ℕ) (c : ℕ → K) (x : K)
    (hc : ∀ i < d, β (c i) ≤ M) (hx : x ^ d + ∑ i ∈ Finset.range d, c i * x ^ i = 0) : β x ≤ M := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hx1 : 1 ≤ β x := hM.trans hlt.le
  cases d with
  | zero => simp at hx
  | succ d =>
    have hsum : β (∑ i ∈ Finset.range (d + 1), c i * x ^ i) ≤ M * β x ^ d :=
      Valuation.map_sum_le _ fun i hi => by
        have hi' := Finset.mem_range.1 hi
        rw [map_mul, map_pow]
        exact mul_le_mul' (hc i hi') (pow_le_pow_right₀ hx1 (Nat.lt_succ_iff.1 hi'))
    have heq : x ^ (d + 1) = -∑ i ∈ Finset.range (d + 1), c i * x ^ i := eq_neg_of_add_eq_zero_left hx
    have hle : β x ^ (d + 1) ≤ M * β x ^ d := by
      rw [← map_pow, heq, Valuation.map_neg]
      exact hsum
    have hpos : 0 < β x ^ d := pow_pos (zero_lt_one.trans_le hx1) d
    have hlt' : M * β x ^ d < β x ^ (d + 1) := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hlt hpos
    exact absurd hle (not_le.2 hlt')

theorem coeffRange_3 [CharZero K] {H : Finset K} (hH : H.Nonempty) (h1 : 1 ∈ H) {x : K}
    (hx : IsIntegral (Algebra.adjoin ℚ (H : Set K)) x) : ValuationSupCondition H hH x := by
  obtain ⟨p, hmonImpl, hp⟩ := hx
  choose e he using fun i => adjoinInductionMem_3 hH h1 (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup e, fun β hβ => ?_⟩
  refine mBound_3 (one_le_pow₀ (matrixGtMvPolynomial hH h1 β)) p.natDegree
    (fun i => ((p.coeff i : Algebra.adjoin ℚ (H : Set K)) : K)) x (fun i hi => ?_) ?_
  · exact (he i β hβ).trans (pow_le_pow_right₀ (matrixGtMvPolynomial hH h1 β)
      (Finset.le_sup (f := e) (Finset.mem_range.2 hi)))
  · rw [hmonImpl.as_sum] at hp
    simpa [Polynomial.eval₂_finsetSum] using hp

end MetricENNRealTheory_2

open MetricENNRealTheory_2 in
theorem keyAdjoin : AlgebraicDualCondition_2 := by
  intro K _ _ H S h1 halg
  classical
  have hH : H.Nonempty := ⟨1, h1⟩
  have key : ∀ s : K, ∃ y : Algebra.adjoin ℚ (H : Set K), y ≠ 0 ∧
      IsIntegral (Algebra.adjoin ℚ (H : Set K)) ((y : K) * s) := fun s => by
    obtain ⟨y, hy, hint⟩ :=
      (IntermediateField.isAlgebraic_adjoin_iff.mp (halg.isAlgebraic s)).exists_integral_multiple
    exact ⟨y, hy, by simpa [Algebra.smul_def] using hint⟩
  choose y hy hint using key
  have finsuppSingle_53 : ∀ s ∈ S, ValuationSupCondition H hH ((∏ t ∈ S, (y t : K)) * s) := fun s hs => by
    refine coeffRange_3 hH h1 ?_
    have hmem : (∏ t ∈ S.erase s, (y t : K)) ∈ Algebra.adjoin ℚ (H : Set K) :=
      Subalgebra.prod_mem _ fun t _ => (y t).2
    have heq : (∏ t ∈ S, (y t : K)) * s = (∏ t ∈ S.erase s, (y t : K)) * ((y s : K) * s) := by
      rw [← Finset.mul_prod_erase S _ hs]
      ring
    rw [heq]
    exact (isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin ℚ (H : Set K)))).mul (hint s)
  choose e he using finsuppSingle_53
  refine ⟨∏ t ∈ S, (y t : K), S.attach.sup fun s => e s.1 s.2,
    Finset.prod_ne_zero_iff.2 fun t _ h => hy t (Subtype.ext h), ?_⟩
  intro β hβ x hx
  obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_mul.1 hx
  rw [Finset.mem_singleton.1 ha]
  obtain ⟨h, hh, hmax⟩ := Finset.exists_mem_eq_sup' hH fun h => β h
  refine ⟨h ^ (S.attach.sup fun s => e s.1 s.2), Finset.pow_mem_pow hh, ?_⟩
  rw [map_pow, ← hmax]
  exact (he s hs β hβ).trans (pow_le_pow_right₀ (matrixGtMvPolynomial hH h1 β)
    (Finset.le_sup (f := fun s : S => e s.1 s.2) (Finset.mem_attach S ⟨s, hs⟩)))

end Arithmetic.Parshin.SpecialisationHeights
