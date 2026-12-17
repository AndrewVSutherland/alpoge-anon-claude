import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.ResidueMaps.CardIdentity
set_option autoImplicit false
noncomputable section
namespace UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.C
open IntermediateField Set
open UniformBounds (subringInProof_4 BoundedByJacobianPower subalgebraInProof_8 KillKillData IooCarrierCondition ht oneBound_2 heightBound valuePos_14)
open UniformPoints.C (submoduleInProof_30 AddSubgroupEncardCondition submoduleInProof_2 submoduleInProof_8)
open UniformBoundedness.ReductionModP.J (evalInProof)
open Fintype (card)
open scoped Classical

theorem coeffIdentity_23 (selImpl : UniformPoints.C.ValuationSubringTranscendental) (inlEqElim : UniformPoints.C.CharZeroMulIdentityCondition) (ext : UniformPoints.C.PtsMatrixCondition) (mvPolynomialEqT : UniformPoints.C.CardAlgOfSizeCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformPoints.C.CardConditionCardCondition := by
  intro d B hp k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity _ Θ b w finsuppStrictBound algebraMapIdentity_5 cs hValueNeZero_37 kl tb
  obtain ⟨μ, valueNeZero_2, μ1, μ2, hAbsLeIdentity_4⟩ : ∃ μ : ValuationSubring K → ℕ, (∀ O, (∀ o, b o ∈ O) → 0 < μ O ∧ μ O ≤ w) ∧ (∀ O, ¬ (∀ o, b o ∈ O) → μ O = 0) ∧
      (∀ O, (∀ o, b o ∈ O) → BoundedByJacobianPower D O 1 Θ 1 → μ O = 1) ∧ ∀ O, (∀ o, b o ∈ O) → ¬ BoundedByJacobianPower D O 1 Θ 1 → μ O = w :=
    ⟨fun O => if ∀ o, b o ∈ O then if BoundedByJacobianPower D O 1 Θ 1 then 1 else w else 0, fun O q => by simp only [if_pos q]; split_ifs <;> omega, fun O q => if_neg q,
      fun O q q' => (if_pos q).trans (if_pos q'), fun O q q' => (if_pos q).trans (if_neg q')⟩
  have singleMembership : AddSubgroupEncardCondition k μ := ⟨insert Θ (Finset.univ.image b ∪ Finset.univ.image z), fun O _ h => μ2 O (fun o => h _ (by simp)) ⟨z, fun i => h _ (by simp), by
    rw [valuationLeOne_11 isHomogeneousIdentity, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))⟩⟩
  have gb : ∀ o, b o * Θ ^ w ∈ submoduleInProof_30 D μ w := fun o => (((uniformPoints_9 k K fg σ z D isHomogeneousIdentity).1 μ w).1 _).2 fun O comapInProof π un => by
    by_cases q : ∀ o, b o ∈ O
    · by_cases q' : BoundedByJacobianPower D O 1 Θ 1
      · have := (q'.pow w).smul (g' := b o) (γ' := 1) (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (q o))
        rw [mul_one] at this
        exact relativeInequalityAt_9 un (r := 0) (by rwa [pow_zero, mul_one]) (Nat.zero_le _)
      · rw [hAbsLeIdentity_4 O q q']
        exact kl o O comapInProof π un
    · rw [μ1 O q, ceilDiv_zero]
      exact relativeInequalityAt_9 un (kl o O comapInProof π un) (Nat.sub_le _ _)
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have b0Impl : b none ≠ 0 := (div_ne_zero_iff.1 (tb.1.ne_zero i₀)).2
  choose T T1 T2Impl using surjectiveEqTop σ uniformBounds fg
  obtain ⟨O, u, i, A, m, t₀, m0, hSmallIdentity_4, nb, subalgebraExpSym, hμ, hMoveSmoothHypersurfaces, wittVector_6⟩ := selImpl k K fg σ z D isHomogeneousIdentity (Option σ) b μ w w (card σ + 1) T singleMembership (fun O => by
      by_cases q : ∀ o, b o ∈ O
      · rw [if_pos q]; exact valueNeZero_2 O q
      · rw [if_neg q]; exact μ1 O q) ⟨finsuppStrictBound, _, b none * Θ ^ w, tb, mul_ne_zero b0Impl (pow_ne_zero _ hValueNeZero_37), by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [mul_one]; exact gb none
      · rw [mul_right_comm, mul_div_cancel₀ _ b0Impl]; exact gb (some i)⟩ (by_contra fun q => tb.1.transcendental i₀ (mem_algebraicClosure_iff.1 (div_mem
        (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨some i₀, x⟩)) (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨none, x⟩))))) T1
  have ⟨natDegreeBound, un, ⟨powMemMem, E, submoduleZMod, _⟩, IdealMvPolynomialCondition_12, _⟩ := nb
  obtain ⟨J0Impl, ch⟩ := differentiableAtEqToP vEqZero isHomogeneousIdentity submoduleZMod
  obtain ⟨comapInProof, valuationSubringInProof_7, -, -, -, q⟩ := uniformBounds k K fg σ O u i natDegreeBound
  obtain ⟨S, _, _, φ, sj, lo, coeffEqSupport, top⟩ := T2Impl O u i natDegreeBound
  obtain ⟨dualInProof_2, mvPowerSeries_4⟩ := q S φ (fun j => φ ⟨u j, valuationSubringInProof_7 j⟩) sj lo coeffEqSupport fun j => ⟨valuationSubringInProof_7 j, rfl⟩
  obtain ⟨Δ, hHasFiniteSupportIdentity, -⟩ := (vEqZero k S dualInProof_2 _ _ mvPowerSeries_4).1
  obtain ⟨t, gt, v1⟩ : ∃ t, subalgebraInProof_8 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ (card σ + 1)) t ∧ O.valuation (u i ^ m * t) = 1 :=
    ⟨t₀ / evalInProof D u ^ m, fun U d π p => by rw [div_mul_eq_mul_div]; exact (ch U _ _ _).1 (hMoveSmoothHypersurfaces U d π p), by
      rw [← mul_div_assoc, mul_comm, map_div₀, wittVector_6, map_pow, div_self (pow_pos (valuationPos J0Impl) m).ne']⟩
  have i1Impl : ∀ U, (ht (Subtype.val : A → K) U)⁻¹ ≤ 1 := fun U => inv_le_one_of_one_le₀ (oneBound_2 _ U)
  have ga : ∀ o : Option A, subalgebraInProof_8 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    rw [mul_assoc]
    refine (gt U d π p).smul ((mul_le_mul' (show _ ≤ ht (Subtype.val : A → K) U from ?_) (pow_le_pow_right_of_le_one' (i1Impl U) (show 2 ≤ card σ + 1 by omega))).trans_eq ?_)
    · cases o with
      | none => exact (map_one U.valuation).trans_le (oneBound_2 _ U)
      | some a => exact heightBound (Subtype.val : A → K) U a
    · rw [pow_two, mul_inv_cancel_left₀ (valuePos_14 _ U).ne']
  choose r1 r2 addBound using fun o => inlEqElim k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo coeffEqSupport submoduleZMod natDegreeBound un (fun j => ⟨valuationSubringInProof_7 j, rfl⟩) hHasFiniteSupportIdentity A μ _ m m0 nb singleMembership hμ (ga o)
  obtain ⟨ν, hValuePos_28, hNeInProof_2, hLeAddLeftIdentity⟩ : ∃ ν : ValuationSubring K → ℕ, ν O = 0 ∧ (∀ U, μ U = 1 → ν U = 1) ∧ ∀ U ≠ O, μ U ≠ 1 → ν U = m + 1 :=
    ⟨fun U => if μ U = 1 then 1 else if U = O then 0 else m + 1, (if_neg (by omega)).trans (if_pos rfl), fun U q => if_pos q, fun U q q' => (if_neg q').trans (if_neg q)⟩
  have hElimIdentity_37 : ∀ U ≠ O, 0 < ν U := fun U q => (em (μ U = 1)).elim (fun x => (hNeInProof_2 U x).ge) fun x => (hLeAddLeftIdentity U q x).symm ▸ m.succ_pos
  have rr := fun m g => (((uniformPoints_9 k K fg σ u E submoduleZMod).1 ν m).1 g)
  obtain ⟨c1, c2, c3Impl, -⟩ := cardIdentity_14 m0
  obtain ⟨ofNatCond, -, ofNatCond_2, -⟩ := cardIdentity_14 m.succ_pos
  have genIdentity : ∀ o : Option A, subalgebraInProof_8 E ν m (fun _ => 1) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    have := (ga o U d π p).mono (i1Impl U)
    by_cases x : μ U = 1
    · rwa [hNeInProof_2 U x, ← x]
    · rcases eq_or_ne U O with rfl | y
      · rwa [hValuePos_28, ← hSmallIdentity_4]
      · rw [hLeAddLeftIdentity U y x, c2, ← c3Impl]
        exact (r1 o U y d).1 π p
  have g1 : subalgebraInProof_8 E ν (m + 1) (fun _ => 1) (t * (u i)⁻¹) := fun U d π p => by
    rcases eq_or_ne U O with rfl | y
    · refine ⟨u, valuationSubringInProof_7, ?_⟩
      rw [hValuePos_28, ceilDiv_zero, Nat.sub_zero, valuationLeOne_11 submoduleZMod, map_one, one_pow, mul_one, map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (un.2.2 π p.2.1) _)).trans_eq (Eq.trans ?_ v1)
      rw [← map_pow, ← map_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ un.1, mul_comm]
    have l : m - m ⌈/⌉ μ U ≤ m + 1 - (m + 1) ⌈/⌉ ν U ∧ m - m ⌈/⌉ ν U ≤ m + 1 - (m + 1) ⌈/⌉ ν U := by
      by_cases x : μ U = 1
      · rw [hNeInProof_2 U x, x, c1, Nat.sub_self]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [hLeAddLeftIdentity U y x, ofNatCond_2]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    by_cases x : ∀ a ∈ A, a ∈ U
    · have := (genIdentity none U d π p).mul ((r1 none U y d).2 x)
      rw [mul_one, mul_right_comm, Option.elim_none, one_mul] at this
      exact relativeInequalityAt_9 p this l.2
    · exact relativeInequalityAt_9 p (rangeEqD vEqZero valuationIff uniformBounds submoduleZMod powMemMem i d p x (gt U d π p)) l.1
  obtain ⟨β, eβ⟩ : ∃ β : Option A → S, ∀ o, β o = φ ⟨_, r2 o⟩ := ⟨_, fun _ => rfl⟩
  have hValuePos_27 : β none ≠ 0 := (eβ none).trans_ne ((valuationIff_44 lo _).2 ((congrArg (fun x => O.valuation (u i ^ m * x)) (one_mul t)).trans v1))
  have hAevalEqDFunLike : ∀ o, β o ∈ submoduleInProof_2 φ (u i) E ν m := fun o => ⟨_, ⟨_, (rr _ _).2 (genIdentity o), rfl⟩, (eβ o).symm⟩
  have hCardEqPolynomialIdentity : β none ∈ submoduleInProof_2 φ (u i) E ν (m + 1) := ⟨_, ⟨_, (rr _ _).2 g1, by
    have := un.1
    change u i ^ (m + 1) * (t * (u i)⁻¹) = u i ^ m * (1 * t)
    field_simp
    ring⟩, (eβ none).symm⟩
  have hCardEqPolynomialIdentity_2 : ∀ o, UniformBounds.SubalgebraDerivationCondition Δ m (β o) := fun o => (eβ o).symm ▸ addBound o
  have gen : ∀ X : Set S, range β ⊆ X → adjoin k {a | ∃ g ∈ X, ∃ g' ∈ X, a = g / g'} = ⊤ := fun X h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, h ⟨some ⟨a, subalgebraExpSym ha⟩, rfl⟩, _, h ⟨none, rfl⟩, eq_div_of_mul_eq hValuePos_27 ?_⟩
    rw [eβ, eβ, ← map_mul]
    exact congrArg φ (Subtype.ext (show a.1 * (u i ^ m * (1 * t)) = u i ^ m * (a.1 * t) by ring)))))
  obtain ⟨k1Impl, k2Impl, -⟩ := uniformPoints_9 k S dualInProof_2 _ _ Δ hHasFiniteSupportIdentity
  obtain ⟨f1, f2⟩ := k2Impl _ β m m0
  obtain ⟨n, powBoundInProof_14, n0, y, g, ty, g0Impl, hg⟩ := hp k S dualInProof_2 _ _ Δ hHasFiniteSupportIdentity (submoduleInProof_8 Δ m β) m algebraMapIdentity_5 False.elim (cardEqD cs i) (fun U => Nat.one_pos.trans_le (le_max_left 1 _)) f1
    ((k1Impl _ m).2.2.2 m0 ((Submodule.ne_bot_iff _).2 ⟨_, f2 hCardEqPolynomialIdentity_2 none, hValuePos_27⟩)
      ⟨fun a => isAlgebraic_algebraMap (⟨a, (gen (submoduleInProof_30 Δ (submoduleInProof_8 Δ m β) m) (range_subset_iff.2 (f2 hCardEqPolynomialIdentity_2))).ge mem_top⟩ : adjoin k _)⟩)
  obtain ⟨c, c0, a, hc⟩ := ext k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo coeffEqSupport submoduleZMod natDegreeBound un (fun j => ⟨valuationSubringInProof_7 j, rfl⟩) hHasFiniteSupportIdentity ν _ _ β (fun o : Option {j // j ≠ i} => g * o.elim 1 y) m m0 n n0 algebraMapIdentity_5 hValuePos_28
    (fun e => hValuePos_27 (congrFun e none)) (fun o => ⟨hAevalEqDFunLike o, hCardEqPolynomialIdentity_2 o⟩) (gen _ subset_rfl) ⟨_, hValuePos_27, hCardEqPolynomialIdentity⟩ fun o => hg _ (by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨j, rfl⟩)
  obtain ⟨h, h0, hh⟩ := mvPolynomialEqT k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo coeffEqSupport submoduleZMod natDegreeBound un (fun j => ⟨valuationSubringInProof_7 j, rfl⟩) hHasFiniteSupportIdentity ν y g c a m n n0 algebraMapIdentity_5 hValuePos_28 hElimIdentity_37 ty g0Impl c0
    (fun j l => ⟨_, hValuePos_27, (Nat.le_one_iff_eq_zero_or_eq_one.1 l).elim (fun e => e ▸ hAevalEqDFunLike none) fun e => e ▸ hCardEqPolynomialIdentity⟩) fun J p q => hc J _ (powMemUniformBounds g y J p q)
  rw [cardEqD cs i] at hh
  obtain ⟨N, matrixInProof_52⟩ : ∃ N, (d + 3) * n + 1 = N := ⟨_, rfl⟩
  rw [matrixInProof_52] at hh
  have inlInr_2 : 0 < N := matrixInProof_52 ▸ Nat.succ_pos _
  have : ∀ j, ∃ (G : K) (x : O), subalgebraInProof_8 E ν N (fun _ => 1) G ∧ u i ^ N * G = x ∧ φ x = h * if q : j = i then 1 else y ⟨j, q⟩ := fun j => by
    obtain ⟨x, ⟨G, a1, a2⟩, a3⟩ := hh (if q : j = i then 1 else y ⟨j, q⟩) (by
      split_ifs with q
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    exact ⟨G, x, (rr _ _).1 a1, a2, a3⟩
  choose G x submonoidInProof G2 MvPolynomialIdealCondition using this
  have x1 : φ (x i) = h := by rw [MvPolynomialIdealCondition, dif_pos rfl, mul_one]
  have x2Impl := (valuationIff_44 lo _).1 (x1.trans_ne h0)
  have valueNeZero_6 : (u i * (Θ / evalInProof D u)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero un.1 (div_ne_zero hValueNeZero_37 J0Impl))
  have fa : ∀ j U, KillKillData k U → ∀ π, IooCarrierCondition U π → BoundedByJacobianPower D U N (x j / (u i * (Θ / evalInProof D u)) ^ N * Θ ^ N * π ^ (N - N ⌈/⌉ ν U)) 1 := fun j U d π p => (ch U _ _ _).2 (by
    convert submonoidInProof j U d π p using 1
    have := un.1
    rw [← G2, mul_pow, div_pow]
    field_simp)
  refine ⟨N, inlInr_2, by rw [← matrixInProof_52]; nlinarith, fun j => x j / (u i * (Θ / evalInProof D u)) ^ N, isTranscendenceBasisInProof_21 isHomogeneousIdentity.tb lo coeffEqSupport (i := i) ?_ ty.1 fun j => ?_, fun U d j l => ⟨fun π p => ?_, fun q => ?_⟩⟩
  · obtain ⟨o, q⟩ := not_forall.1 fun q => (valueNeZero_2 O q).1.ne' hSmallIdentity_4
    have := ((uniformBounds_2 k K fg σ u E submoduleZMod O comapInProof).2.1 u i _ _ _ natDegreeBound un).1 ((ch O _ _ _).1 (idealMemAdjoin un ((cardIdentity_14 finsuppStrictBound).2.2.2 w finsuppStrictBound) (kl o O comapInProof _ un) (not_le.1 ((O.valuation_le_one_iff _).not.2 q)).le))
    rw [valuationLeOne_11 submoduleZMod, map_one, pow_one, pow_one, mul_one] at this
    rw [map_div₀, x2Impl, one_lt_div₀ (valuationPos valueNeZero_6), map_pow, map_mul]
    exact pow_lt_one₀ zero_le ((mul_le_of_le_one_right' this).trans_lt un.2.1) inlInr_2.ne'
  · have n1 : (x i : K) ≠ 0 := fun e => by simp [e] at x2Impl
    have e : x j / (u i * (Θ / evalInProof D u)) ^ N / (x i / (u i * (Θ / evalInProof D u)) ^ N) = x j / x i := div_div_div_cancel_right₀ valueNeZero_6 _ _
    have q : (x j / x i : K) ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀, x2Impl, div_one]; exact O.valuation_le_one _)
    refine ⟨e.symm ▸ q, mul_left_cancel₀ h0 ?_⟩
    have := MvPolynomialIdealCondition j
    rw [dif_neg j.2] at this
    rw [← this, ← x1, ← map_mul]
    exact congrArg φ (Subtype.ext ((congrArg (x i * · : K → K) e).trans (mul_div_cancel₀ _ n1)))
  · exact relativeInequalityAt_9 p (fa j U d π p) (by rw [Pi.zero_apply, ceilDiv_zero]; exact Nat.sub_le _ _)
  · obtain ⟨π, p⟩ := valuationIdentity_2 d.1
    have := fa j U d π p
    rwa [hNeInProof_2 U (μ2 U q (idealMemAdjoin p ((cardIdentity_14 inlInr_2).2.2.2 _ (hElimIdentity_37 U fun e => (valueNeZero_2 U q).1.ne' (e ▸ hSmallIdentity_4))) this l)), (cardIdentity_14 inlInr_2).1, Nat.sub_self, pow_zero, mul_one] at this
end UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.C
