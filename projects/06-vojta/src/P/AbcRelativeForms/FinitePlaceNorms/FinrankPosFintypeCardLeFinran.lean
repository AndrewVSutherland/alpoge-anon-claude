import P.AbcRelativeForms.FinitePlaceNorms.BelowFinitePlace

noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

namespace ArithmeticVariantsCondition_7

theorem belowInProof_18 {A B : Type} (below : A → B) (hSLeUniv : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := hSLeUniv v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem logBound_300 {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (logInProof : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (logInProof (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (logInProof (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have hminImpl : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (hminImpl a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (hminImpl a).ne', Real.log_exp]

theorem logBound_450 {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (hz0Impl : ∀ a, z a ≠ 0) (hz1Impl : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have hminImpl : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (hz0Impl a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (hz1Impl a).symm))
  have hprodImpl : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => hminImpl a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (hminImpl a).ne', ← Real.log_mul hc hprodImpl.ne']
  exact Real.log_le_log hy h

theorem logIdentity_61 (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have hpowImpl : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) hpowImpl, Real.log_pow]
  push_cast
  ring

end ArithmeticVariantsCondition_7

theorem finrankPosFintypeCardLeFinran : ArithmeticVariantsCondition_7 := by
  intro hx'UInProof_2 hFieldIdentity lamInProof_84 onePointData hclosedInProof_5 wittVector_117 belowInProof_64 iSupConstZero_3 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 hlinImpl hHeightOneSpectrumAsIdeal hsym
  have hyp : FinrankLinearIndependentCondition_2 k d s e x₀ v x V := ⟨hd, hx0, hx1, hlinImpl, hHeightOneSpectrumAsIdeal, hsym⟩
  have lmulCharpoly_4 : ∀ b, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := hHeightOneSpectrumAsIdeal (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have hsdImpl : s ≤ d := by simpa using hlinImpl.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := hx'UInProof_2 k F d s x₀ v hd hlinImpl lmulCharpoly_4
  have hValueNonneg_31 : ∀ C : Matrix (Fin s) (Fin s) k,
      matrixValuationIdentity x₀ ψ (C * v) = algebraMap k L C.det * matrixValuationIdentity x₀ ψ v := hC
  obtain ⟨S, logInProof, hS, hsum, hLogInProof_8⟩ := lamInProof_84 k F d x₀ hd hx0 hx1
  have mulLeAdd : FinitePlaceLmulCharpolyCondition k d x₀ logInProof := hLogInProof_8
  choose below m hbmImpl hSLeUniv using fun a : Fin s => (hFieldIdentity F L (ψ a).toRingHom).1
  have hBelowIdentity : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := hbmImpl
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (logInProof (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => ArithmeticVariantsCondition_7.belowInProof_18 (below a)
      (fun w => (hSLeUniv a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨hIsRatBound, h0⟩, h1⟩ := h
    rw [hS _ hIsRatBound, h0, h1, min_self, Real.log_one]
    simp
  refine wittVector_117 k L (Fin s) ι x V (matrixValuationIdentity x₀ ψ v) β β' _ hM hfin (fun C hMatrixIdentity_23 => ?_) ?_
  · have hNeInProof : algebraMap k L C.det * matrixValuationIdentity x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hMatrixIdentity_23) hM
    refine ⟨fun w W hW submoduleSpanInProof_52 => ?_, fun W submoduleSpanInProof_52 => ?_⟩
    · have h := onePointData k F L ι d s e x₀ v x V ψ logInProof W w (fun a => below a W) (fun a => m a W) C hyp mulLeAdd hW
        (fun a z => (hBelowIdentity a W).2 z) submoduleSpanInProof_52
      rw [hValueNonneg_31] at h
      rw [hβ]
      exact neg_le_neg (ArithmeticVariantsCondition_7.logBound_300 x₀ hx0 hx1 logInProof _ _ (FinitePlace.pos_iff.2 hNeInProof) h)
    · have h := hclosedInProof_5 k F L ι d s e x₀ v x V ψ W C hyp submoduleSpanInProof_52
      rw [hValueNonneg_31] at h
      have h' := ArithmeticVariantsCondition_7.logBound_450 W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 hNeInProof) h
      rw [hβ']
      linarith
  · have coeffInProof_52 := belowInProof_64 k F L s x₀ ψ logInProof S _ below m hx0 hx1 hS hsum hBelowIdentity hSLeUniv
    have hfsImpl : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (logInProof (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have hmult : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hmult]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (logarithmicRadical x₀ + cfInProof F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        logarithmicRadical x₀ + cfInProof F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := iSupConstZero_3 d s hsdImpl
    have key : (s * integralIdentityCoeffIdentity x₀ - factorialInProof_3 d : ℝ) ≤
        -(s * (logarithmicRadical x₀ + cfInProof F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [ArithmeticVariantsCondition_7.logIdentity_61, integralIdentityCoeffIdentity]
      nlinarith
    rw [hB] at coeffInProof_52
    rw [hfsImpl, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end Arithmetic.RelativeForm
