module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxProfiles.RationalPointProperty.IsRatLeDist
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SumRangeIdChooseTwoRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.Filter ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.RampProfiles

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sumEqAdd_15 (r : ℕ) :
    ∑ l : Fin (r + 1), ((r - (l : ℕ) : ℕ) : ℝ) = (((r + 1).choose 2 : ℕ) : ℝ) := by
  have h : ∑ l : Fin (r + 1), (r - (l : ℕ)) = (r + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => r - l) (r + 1)]
    have h1 := Finset.sum_range_reflect (fun l => l) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast h

private theorem addIdentity_925 (r : ℕ) : (((r + 1).choose 2 : ℕ) : ℝ) * 2 = r * (r + 1) := by
  have h1 : (r + 1).choose 2 = ∑ i ∈ Finset.range (r + 1), i := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have h2 : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [h1, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have h3 : ((((r + 1).choose 2 * 2 : ℕ)) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  linarith

private theorem distBound_44 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem submoduleMatrix_7 {Γ : Type} {Z : MixedSampleSpace → Γ} {a : w.A.M.F} (h : ResidueGeometry.IsFixedByStabilizer Z a ∧ a.firstMoment = 0) (c : ℝ≥0) :
    ResidueGeometry.IsFixedByStabilizer Z (c • a) ∧ (c • a).firstMoment = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [L2Filtration.mulIdentity_2, h.2, mul_zero]

private theorem spanEqZero_4 {ι : Type} (s : Finset ι) : boxSum s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact RadialMetricAction.boxEqTop 0

theorem rationalPointLog_2 {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) {r : ℕ} (hr1 : 1 ≤ r) {q : ℕ} [NeZero q]
    {y : FamImpl w (Box fun _ : σ => q)} {R D o : ℝ} (hR0Impl : 0 ≤ R) (hD0 : 0 ≤ D) (hONonneg_2 : 0 ≤ o)
    (hR : ((r : ℝ) + 1) ^ 2 * (R + 1) ≤ S₁)
    (hD : ((r : ℝ) + 1) ^ 2 * (D + S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (famBox_5 r y) (((r : ℝ) + 1) ^ 2 * (R + δ))
      (((r + 1).choose 2 : ℕ) * D + ((r : ℝ) + 1) ^ 2 * S₁ ^ 6 * Real.log S) (((r : ℝ) + 1) ^ 2 * (o + δ)) := by
  have hS := hr.hPowLeS
  have hS₁ := hr.hPowBound_6
  have hSBound_8 := hr.hSBound
  have hδ1 := hr.hOneBound
  have hMulNonnegIdentity : (0 : ℝ) < S₁ := by linarith
  have hValueNonneg : 0 ≤ δ := le_trans (one_div_nonneg.2 hMulNonnegIdentity.le) hr.hLe_9
  have hSBound_5 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le hMulNonnegIdentity hSBound_8) hr.hLe_9
  have differentiableOnEqExp : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have frameInProof_14 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) differentiableOnEqExp
  have hFinrankIdentity_2 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set n : ℝ := (r : ℝ) + 1 with hn
  set C : ℝ := (((r + 1).choose 2 : ℕ) : ℝ) with hCdef
  have submoduleMatrix_8 : C * 2 = r * n := addIdentity_925 r
  have hC0Impl : 0 ≤ C := Nat.cast_nonneg _
  have hn0Impl : 0 ≤ n := by linarith
  have hrn : (r : ℝ) ≤ n := by linarith
  have shortInProof_3 : C ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrn hn0Impl]
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) hn0Impl]
  have hn1 : 1 ≤ n ^ 2 := by linarith
  have hPowIdentity_644 : (r : ℝ) ≤ n ^ 2 := by linarith
  have hR' : n ^ 2 * R + n ^ 2 ≤ S₁ := by linarith [hR]
  have hD' : n ^ 2 * D + n ^ 2 * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by linarith [hD]
  have hPowEqMulNonneg_20 : n ^ 2 ≤ S₁ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) hR0Impl]
  set c : Fin (r + 1) → ℝ≥0 := fun l => (((r - (l : ℕ) : ℕ)) : ℝ≥0) with hc
  have hcR : ∀ l, (c l : ℝ) = ((r - (l : ℕ) : ℕ) : ℝ) := fun l => NNReal.coe_natCast _
  have hc0 : ∀ l, (0 : ℝ) ≤ c l := fun l => (c l).2
  have hcrImpl : ∀ l, (c l : ℝ) ≤ r := fun l => by rw [hcR]; exact_mod_cast Nat.sub_le _ _
  have hcs : ∑ l, (c l : ℝ) = C := by simp only [hcR]; exact sumEqAdd_15 r
  have hcard : ((Finset.univ : Finset (Fin (r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hnR := mul_le_mul_of_nonneg_right hn1 hR0Impl
  have hnDImpl := mul_le_mul_of_nonneg_right hn1 hD0
  have hltImpl := mul_le_mul_of_nonneg_right hn1 frameInProof_14
  have hMulNonnegIdentity_15 : R ≤ S₁ := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) hR0Impl]
  have hDS : D ≤ S / 10 ^ 9 := by linarith
  have hPowEqDivLeSelf : S / 10 ^ 9 ≤ S := by linarith
  have mulLeAdd : ∀ l, RationalPointInProof (y.smul (c l)) (c l * R + δ) (c l * D + S₁ ^ 6 * Real.log S) (c l * o + δ) :=
    fun l => rationalPointSmul hr (c l) (by linarith [hcrImpl l]) hMulNonnegIdentity_15 hDS h
  show RationalPointInProof (comapSubmodule (zMod_91 σ r q) (FamilyOperations.uniqueApplySymmApply _) (FamImpl.productSubmodules fun l : Fin (r + 1) => FamImpl.smul (c l) y)) _ _ _
  apply rationalPointComapSubmodule
  intro X hX
  have hU := (iffCardSubmoduleIndep (E := fun l ω => X ω l)).1 hX
  choose u hu hdu using fun l => mulLeAdd l _ (hU.1 l)
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  have hValueNonneg_27 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, hvImpl, hRangeNotMem, -⟩ := isRatLeDist_2 w.bGt ω hS hSBound_5 hδ1 Finset.univ (by rw [hcard]; linarith)
    (u := u) (R := fun l => (c l : ℝ) * R + δ) (B := fun l => (c l : ℝ) * D + S₁ ^ 6 * Real.log S)
    (fun l _ => hu l)
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((hcrImpl l).trans hPowIdentity_644) hR0Impl])
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((hcrImpl l).trans hPowIdentity_644) hD0]) hValueNonneg_27
  have hSMemR : ∑ l, ((c l : ℝ) * R + δ) = C * R + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsB : ∑ l, ((c l : ℝ) * D + S₁ ^ 6 * Real.log S) = C * D + n * (S₁ ^ 6 * Real.log S) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hso : ∑ l, ((c l : ℝ) * o + δ) = C * o + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hSMemR, hsB, hcard] at hvImpl
  refine ⟨v, hvImpl.mono ?_ ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right shortInProof_3 hR0Impl, mul_le_mul_of_nonneg_right hn2 hValueNonneg]
  · have h5 : (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 6 := by
      have h5' : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
      calc (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 5 * S₁ := mul_le_mul_of_nonneg_right h5' hMulNonnegIdentity.le
        _ = S₁ ^ 6 := by ring
    have hInrMembership : C * R + n * δ + 1 ≤ S₁ := by
      linarith [mul_le_mul_of_nonneg_right shortInProof_3 hR0Impl, mul_le_mul_of_nonneg_left hδ1 hn0Impl]
    have hk : 2 * 10 ^ 5 * (C * R + n * δ + 1) ≤ r * S₁ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right hFinrankIdentity_2 (by positivity : (0 : ℝ) ≤ S₁ ^ 6)]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg hn0Impl differentiableOnEqExp)
    have e : n ^ 2 * S₁ ^ 6 * Real.log S = n * (S₁ ^ 6 * Real.log S) + n * Real.log S * (r * S₁ ^ 6) := by
      rw [hn]; ring
    linarith
  · change dist v (boxSum Finset.univ fun l => (FamImpl.smul (c l) y).Y fun o => X o l) ≤ _
    have hd := distBound_44 Finset.univ u fun l => (FamImpl.smul (c l) y).Y fun o => X o l
    have hd' : ∑ l, dist (u l) ((FamImpl.smul (c l) y).Y fun o => X o l) ≤ C * o + n * δ := by
      rw [← hso]; exact Finset.sum_le_sum fun l _ => hdu l
    calc _ ≤ dist v (boxSum Finset.univ u) + dist (boxSum Finset.univ u)
          (boxSum Finset.univ fun l => (FamImpl.smul (c l) y).Y fun o => X o l) := dist_triangle _ _ _
      _ ≤ δ + (C * o + n * δ) := add_le_add hRangeNotMem (hd.trans hd')
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right shortInProof_3 hONonneg_2, mul_le_mul_of_nonneg_right hn2 hValueNonneg]

theorem submoduleLeSqrt (r : ℕ) {q : ℕ} [NeZero q] (y : FamImpl w (Box fun _ : σ => q)) :
    submoduleInProof_46 (famBox_5 r y) ≤ Real.sqrt ((r : ℝ) ^ 3) * submoduleInProof_46 y := by
  have hy0 : 0 ≤ submoduleInProof_46 y := by
    unfold submoduleInProof_46
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : MixedSampleSpace → Box (fun _ : σ × Fin (r + 1) => q), IsUniformLocal X
  · obtain ⟨X, hX⟩ := hex
    have hX' : IsUniformLocal fun ω => zMod_91 σ r q (X ω) :=
      comapGt (FamilyOperations.uniqueApplySymmApply _) X hX
    have hU := (iffCardSubmoduleIndep (E := fun l ω => zMod_91 σ r q (X ω) l)).1 hX'
    have hx : ∀ l : Fin (r + 1),
        ResidueGeometry.IsFixedByStabilizer (fun ω => zMod_91 σ r q (X ω) l)
          ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l) ∧
        ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l).firstMoment = 0 :=
      fun l => submoduleMatrix_7 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (r + 1),
        ResidueGeometry.IsFixedByStabilizer (fun ω => zMod_91 σ r q (X ω) l) (0 : w.A.M.F) ∧ (0 : w.A.M.F).firstMoment = 0 :=
      fun l => ⟨fun g _ => valueEqZero_4 g, L2Filtration.valueEqZero_6⟩
    have hb := (distIdentity_26 w.A hU.2 hx hx0).1
    rw [spanEqZero_4] at hb
    rw [submoduleIdentity_5 _ X hX]
    change radius (boxSum Finset.univ fun l : Fin (r + 1) =>
      (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l) ≤ _
    have htermImpl : ∀ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l) 0 ^ 2 ≤
          (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) * submoduleInProof_46 y ^ 2 := by
      intro l
      have e1 : dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l) 0 =
          ((r - (l : ℕ) : ℕ) : ℝ) * submoduleInProof_46 y := by
        have hs := RadialMetricAction.valuationIdentity_3 (((r - (l : ℕ) : ℕ) : ℝ≥0)) (y.Y fun ω => zMod_91 σ r q (X ω) l)
        rw [NNReal.coe_natCast] at hs
        rw [submoduleIdentity_5 y _ (hU.1 l)]
        exact hs
      rw [e1]
      have hc0 : (0 : ℝ) ≤ ((r - (l : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcrImpl : ((r - (l : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
      have hn2 : 0 ≤ submoduleInProof_46 y ^ 2 := sq_nonneg _
      have : ((r - (l : ℕ) : ℕ) : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) ≤ (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hcrImpl hc0
      nlinarith
    have hsum : ∑ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l) 0 ^ 2 ≤
        (r : ℝ) ^ 3 * submoduleInProof_46 y ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => htermImpl l).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sumEqAdd_15]
      have hC := addIdentity_925 r
      have hn2 : 0 ≤ submoduleInProof_46 y ^ 2 := sq_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have key : (r : ℝ) * (((r + 1).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
          have e : (r : ℝ) * ((((r + 1).choose 2 : ℕ) : ℝ) * 2) = (r : ℝ) * ((r : ℝ) * (r + 1)) := by rw [hC]
          have hp : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
      exact mul_le_mul_of_nonneg_right key hn2
    have hr3Impl : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc radius (boxSum Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l)
        ≤ |dist (boxSum Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => zMod_91 σ r q (X ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt ((r : ℝ) ^ 3 * submoduleInProof_46 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((r : ℝ) ^ 3) * submoduleInProof_46 y := by rw [Real.sqrt_mul hr3Impl, Real.sqrt_sq hy0]
  · have h0 : submoduleInProof_46 (famBox_5 r y) = 0 := by
      unfold submoduleInProof_46
      simp [hex]
    rw [h0]
    positivity

end ArtinLSeries.RampProfiles.SumRangeIdChooseTwoRightTheory
