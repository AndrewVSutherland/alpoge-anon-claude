module
public import P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight
public import P.AbcPolynomialMethod.ArtinHasseExponentials.ComapSubmodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem castPosOutLt : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem pStrictBound : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem expBoundEqIci (w : elimInr dep → ℝ) (s : ProjectiveVarietiesCondition dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • w i) fun _ => zero_smul ℕ _]
  exact Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem addIdentity_292 (ω : ι → ℝ) (s s' : ProjectiveVarietiesCondition dep) : finsuppWeight p ω (s + s') = finsuppWeight p ω s + finsuppWeight p ω s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem affineHeightIdentity_9 (s s' : ProjectiveVarietiesCondition dep) : affineHeightImpl p (s + s') = affineHeightImpl p s + affineHeightImpl p s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem finsuppEqPow_5 (ω : ι → ℝ) (β : elimInr dep) (e : ℕ) :
    finsuppWeight p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  rw [finsuppWeight, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] [Fintype ι] in
theorem depEq (l l' : ι) : valuationLtOne_2 {l} l' = if l' = l then 1 else 0 := by
  unfold valuationLtOne_2; by_cases h : l' = l <;> simp [h]

omit [Fact p.Prime] [Fintype ι] in
theorem valueNonneg_21 (l l' : ι) : 0 ≤ valuationLtOne_2 {l} l' := by
  unfold valuationLtOne_2; split_ifs <;> norm_num

theorem powBoundInProof_687 {s : ProjectiveVarietiesCondition dep} {β : elimInr dep} (h : s β ≠ 0) :
    1 / (p : ℝ) ^ β.1.2 ≤ finsuppWeight p (valuationLtOne_2 {β.1.1}) s := by
  have hp := castPosOutLt (p := p)
  have hs : (1 : ℝ) ≤ s β := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  calc 1 / (p : ℝ) ^ β.1.2 ≤ s β * (valuationLtOne_2 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) := by
        rw [depEq, if_pos rfl]; exact le_mul_of_one_le_left (by positivity) hs
    _ ≤ finsuppWeight p (valuationLtOne_2 {β.1.1}) s := by
        rw [finsuppWeight, expBoundEqIci]
        exact Finset.single_le_sum
          (f := fun γ : elimInr dep => (s γ : ℝ) * (valuationLtOne_2 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (valueNonneg_21 _ _) (by positivity)))
          (Finset.mem_univ β)

variable (p) in
def DepCondition (u : ι → ℕ) (s : ProjectiveVarietiesCondition dep) : Prop :=
  ∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def DepConditionDegreeCondition (u : ι → ℕ) (s : ProjectiveVarietiesCondition dep) : Prop := DepCondition p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem depConditionDep : AddCommMonoidData (DepCondition p (dep := dep)) :=
  ⟨fun l => by rw [finsuppWeight, map_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_div],
    fun u u' s s' h h' l => by
      rw [addIdentity_292, h l, h' l, Pi.add_apply, Nat.cast_add, add_mul, add_div]⟩

omit [Fintype ι] in
theorem DepCondition.finrankBound_28 {u : ι → ℕ} {s : ProjectiveVarietiesCondition dep} (h : DepCondition p u s) (hu : u ≠ 0) :
    1 ≤ s.degree := by
  have hp := castPosOutLt (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := h l
  rw [show s = 0 by simpa [Finsupp.degree_eq_zero_iff] using h0, finsuppWeight, map_zero] at h1
  have hul : (0 : ℝ) < u l := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith [show (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l by positivity]

omit [Fintype ι] in
theorem mapAddAddLeAdd (u u' : ι → ℕ) (s s' : ProjectiveVarietiesCondition dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : DepCondition p u s)
    (h' : DepCondition p u' s') : DepConditionDegreeCondition p (u + u') (s + s') := by
  have h1 := h.finrankBound_28 hu
  have h2 := h'.finrankBound_28 hu'
  exact ⟨depConditionDep.add _ _ _ _ h h', by rw [map_add]; omega⟩

omit [Fintype ι] in
theorem depConditionSingle (β : elimInr dep) {k : ℕ} (hk : k ≤ β.1.2) :
    DepCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := castPosOutLt (p := p)
  intro l
  rw [finsuppEqPow_5, depEq]
  by_cases hl : β.1.1 = l
  · subst hl
    rw [if_pos rfl, Pi.single_eq_same]
    push_cast
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_succ, ← pow_add,
      ← pow_add]
    have := β.2
    congr 1; omega
  · simp [hl, Pi.single_apply, Ne.symm hl]

variable (p) in
def subInProof_13 (a s : ProjectiveVarietiesCondition dep) : Prop :=
  (∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) a) ∧ affineHeightImpl p a ≤ affineHeightImpl p s

variable (p) in
def AffineHeightCondition (a s : ProjectiveVarietiesCondition dep) : Prop :=
  (∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) a) ∧ affineHeightImpl p a < affineHeightImpl p s

omit [Fact p.Prime] [Fintype ι] in
theorem depInProof_63 : AddCommMonoidData (subInProof_13 p (dep := dep)) :=
  ⟨⟨fun _ => rfl, le_rfl⟩, fun a b s s' h h' =>
    ⟨fun l => by simp only [addIdentity_292, h.1 l, h'.1 l],
      by simpa only [affineHeightIdentity_9] using add_le_add h.2 h'.2⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem addIdentityAddLtAddOfLtOfLe (a b s s' : ProjectiveVarietiesCondition dep) (h : AffineHeightCondition p a s) (h' : subInProof_13 p b s') : AffineHeightCondition p (a + b) (s + s') :=
  ⟨fun l => by simp only [addIdentity_292, h.1 l, h'.1 l],
    by simpa only [affineHeightIdentity_9] using add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem DepConditionDegreeCondition.finsuppSingle_18 {β : elimInr dep} {s : ProjectiveVarietiesCondition dep}
    (h : DepConditionDegreeCondition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    AffineHeightCondition p (Finsupp.single β 1) s := by
  have hp := castPosOutLt (p := p)
  have hdegImpl : ∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) (Finsupp.single β 1) := fun l => by
    have h1 := depConditionSingle (p := p) β (le_refl β.1.2) l
    rw [Nat.sub_self, pow_zero, ← h.1 l] at h1; exact h1.symm
  have hβ : finsuppWeight p (valuationLtOne_2 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [hdegImpl, finsuppEqPow_5, depEq, if_pos rfl, Nat.cast_one, one_mul]
  have hsupp : ∀ γ : elimInr dep, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := powBoundInProof_687 (p := p) hγ
    have htow : γ.1.1 = β.1.1 := by
      by_contra hNeInProof
      rw [hdegImpl, finsuppEqPow_5, depEq, if_neg (Ne.symm hNeInProof), zero_div, mul_zero] at h1
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ γ.1.2 by positivity]
    refine ⟨htow, not_lt.1 fun hlt => ?_⟩
    rw [htow, hβ] at h1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (p : ℝ) ^ γ.1.2)
      (pow_lt_pow_right₀ pStrictBound hlt)]
  have htermImpl : ∀ γ : elimInr dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (valuationLtOne_2 {β.1.1} γ.1.1 /
      (p : ℝ) ^ γ.1.2)) = s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [depEq, if_pos (hsupp γ hγ).1]
    ring
  obtain ⟨γ₀, linkInProof_2, hupImpl⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra! hno
    have hsum : finsuppWeight p (valuationLtOne_2 {β.1.1}) s = (s.degree : ℝ) * (1 / (p : ℝ) ^ β.1.2) := by
      rw [finsuppWeight, expBoundEqIci, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (s γ) 0 with h0 | h0
      · simp [h0]
      rw [depEq, if_pos (hsupp γ h0).1, le_antisymm (hno γ h0) (hsupp γ h0).2]
    have h2 : (2 : ℝ) ≤ s.degree := by exact_mod_cast h.2
    have hx : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    rw [hβ] at hsum
    nlinarith
  refine ⟨hdegImpl, ?_⟩
  have hlowImpl : affineHeightImpl p (Finsupp.single β 1) = β.1.2 * finsuppWeight p (valuationLtOne_2 {β.1.1}) s := by
    rw [hβ, affineHeightImpl, Finsupp.weight_single, one_smul, mul_one_div]
  rw [hlowImpl, finsuppWeight, affineHeightImpl, expBoundEqIci, expBoundEqIci, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne (s γ) 0 with h0 | h0
    · simp [h0]
    have : (β.1.2 : ℝ) ≤ γ.1.2 := by exact_mod_cast (hsupp γ h0).2
    rw [htermImpl γ h0]; gcongr
  · have : (0 : ℝ) < s γ₀ := by exact_mod_cast Nat.pos_of_ne_zero linkInProof_2
    have : (β.1.2 : ℝ) < γ₀.1.2 := by exact_mod_cast hupImpl
    rw [htermImpl γ₀ linkInProof_2]; gcongr

theorem DepCondition.logBound_12 {l : ι} {n : ℕ} {s : ProjectiveVarietiesCondition dep} (h : DepCondition p (Pi.single l n) s) (hn : p ^ dep l ≤ n)
    (D : ℕ) : (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := castPosOutLt (p := p)
  have hn' : (p : ℝ) ^ dep l ≤ n := by exact_mod_cast hn
  have h1 : (p : ℝ) ≤ finsuppWeight p (valuationLtOne_2 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hn' hp.le
  refine h1.trans ?_
  rw [finsuppWeight, expBoundEqIci]
  refine Finset.sum_le_sum fun β _ => ?_
  have hle : valuationLtOne_2 {l} β.1.1 ≤ 1 := by rw [depEq]; split_ifs <;> norm_num
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [← mul_one_div (s β : ℝ)]; gcongr

theorem rangeLePow_5 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, show p ^ (j + 1) * p ^ D = p ^ (D + j) * p by ring,
      show p ^ (D + 1 + j) = p ^ (D + j) * p by ring]
    have h3 : p ^ (D + j) * 2 ≤ p ^ (D + j) * p := Nat.mul_le_mul_left _ hp2
    omega

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
