import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (depInProof_3 eNNRealIdentity)
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace RangeInclusionDepDepData

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem rangeInclusionLePow {l : ι} (hτ : τ l ≤ 1) : rangeInclusion K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem oneLeRangeInclusion {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ rangeInclusion K τ l ∧ rangeInclusion K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInclusion K τ l ∧
      rangeInclusion K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, rangeInclusionLePow hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem rangeInclusionEqAdd (l : ι) : ∃ c, rangeInclusion K τ l = c + 1 := ⟨_, rfl⟩

theorem depEqInl_2 (β : FamElimInrDepNilData dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem topSubmatrixIdentity {β β' : FamElimInrDepNilData dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    zModGtSub K dep β i = zModGtSub K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [zModGtSub, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [zModGtSub] at h
  | _ + 1, 0, _, _, h => by simp [zModGtSub] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi), depEqInl_2 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem depNeInr (β β' : FamElimInrDepNilData dep) : ∀ i, zModGtSub K dep β i ≠ .inr (β', true)
  | 0 => by simp [zModGtSub]
  | _ + 1 => by simp [zModGtSub]

theorem depEqAdd_2 (β : FamElimInrDepNilData dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → logHeightLeFinrank_2 K dep (zModGtSub K dep β i) = K.realInProof_5 + i * K.L
  | 0, _ => by simp [zModGtSub, logHeightLeFinrank_2]
  | i + 1, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem depIdentity_40 (hτ : ∀ l, τ l ≤ 1) (β : FamElimInrDepNilData dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) → depInProof_5 K dep τ (zModGtSub K dep β i, j) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ (hi.trans (rangeInclusionLePow (hτ _))))]
    exact if_pos hi

theorem depIdentity_44 (hτ : ∀ l, τ l ≤ 1) (β : FamElimInrDepNilData dep) (j : Fin n) :
    aevalEqCoeff K dep τ (algebraMapIdentity K dep τ (β, false), j) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j := by
  obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.FamElimInrDepNilData.submatrixIdentity β)
  have hBoundedDegreeIdentity_3 : c ≤ K.Q ^ 13 := by
    have := rangeInclusionLePow (K := K) (hτ (G.FamElimInrDepNilData.submatrixIdentity β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show aevalEqCoeff K dep τ (zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)), j) = _
  rw [hc, depEqInl_2 β hBoundedDegreeIdentity_3]
  exact if_pos hc.ge

theorem depInProof_47 {o : ℕ} (ho : o < n) (i : ℕ) : (depInProof_3 (n := n) o i : Fin n → ℝ≥0) = infInProof ⟨o, ho⟩ i := by
  funext j
  unfold depInProof_3 infInProof
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem depInProof_60 (hS : DepTauCardDepData K dep τ) (β : FamElimInrDepNilData dep) (i : ℕ) :
    SubMembershipCondition (depInProof_3 (n := n) (G.FamElimInrDepNilData.matrixDep β) (i + 1)) (depInProof_3 (G.FamElimInrDepNilData.matrixDep β) i) := by
  have ho : G.FamElimInrDepNilData.matrixDep β < n := lt_of_lt_of_le β.2 (hS.hDepPos (G.FamElimInrDepNilData.submatrixIdentity β)).2
  rw [depInProof_47 ho, depInProof_47 ho]
  exact leSelfAddLtOrGe _ i

theorem injectiveDep_2 (hτ : ∀ l, τ l ≤ 1) : Function.Injective (algebraMapIdentity K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) = zModGtSub K dep β' (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β')) at h
    rw [(topSubmatrixIdentity (rangeInclusionLePow (hτ _)) (rangeInclusionLePow (hτ _)) h).1]
  · exact absurd h (depNeInr (K := K) β β' (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)))
  · exact absurd h.symm (depNeInr (K := K) β' β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β')))
  · change (Sum.inr (β, true) : toLexInProof K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem depEqZero_8 (ω : ι → ℝ≥0) :
    (∀ α j, depInProof_19 K dep τ ω (algebraMapIdentity K dep τ α, j) = polynomialMvPolynomial K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (algebraMapIdentity K dep τ) → depInProof_19 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.FamElimInrDepNilData.submatrixIdentity β)
      show depInProof_19 K dep τ ω (zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)), j) = polynomialMvPolynomial K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := algebraMapIdentity K dep τ) (β, true))).elim

theorem cardBound_58 (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) :
    Fintype.card (toLexInProof K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (matrixInProof_2 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.powBoundInProof_13 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (FamElimInrDepNilData dep) * 2 ≤ Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 1) + Fintype.card (FamElimInrDepNilData dep) * 2 =
      Fintype.card (FamElimInrDepNilData dep) * (K.Q ^ 13 + 3) := by ring
  simp only [toLexInProof, DepMatrixCarrier, matrixInProof_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem depLeAdd_2 (o i : ℕ) (j : Fin n) : (depInProof_3 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold depInProof_3
  split_ifs <;> simp

theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (depInProof_3 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (depInProof_3 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => depLeAdd_2 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem depLePow_4 (hN : K.LamLowDepData) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (depInProof_3 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := depLeAdd (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.addBoundPowPosLe
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.relLe (i := 1) (j := 13) (by norm_num)
  have h5 := hN.oneLeLam 13
  linarith

theorem sumLeCard_5 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem depLePow_6 (hN : K.LamLowDepData) (y : DepMatrixCarrier K dep) : ∑ j, (rangeInclusionDep K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity y.1)
  · simp only [rangeInclusionDep, if_pos hc]
    exact depLePow_4 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [rangeInclusionDep, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem depLePow_3 (hN : K.LamLowDepData) : ∀ x : toLexInProof K dep, ∑ j, (depInProof_5 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => depLePow_6 hN y
  | .inr (β, false) => depLePow_4 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem depLePow_5 (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : matrixInProof_2 dep, ∑ j, (polynomialMvPolynomial K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)
    · simp only [polynomialMvPolynomial, if_pos hc]
      exact depLePow_4 hN (rangeInclusionLePow (hτ _))
    · simp only [polynomialMvPolynomial, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem cardLeOne (hN : K.LamLowDepData) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem depInProof_59 (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) : RangeInclusionDepDepData K dep τ where
  ringHomMembership_2 _ := oneLeRangeInclusion (hS.tau _)
  inlInjEqEq _ _ _ _ hi hi' h := topSubmatrixIdentity hi hi' h
  hDepNeInr β β' i := depNeInr β β' i
  hDepEqInl x := depEqInl_2 x.1 (Nat.le_of_lt_succ x.2.2)
  hDepEqAdd β i hi := depEqAdd_2 β i hi
  hDepIdentity_2 β i j hi := depIdentity_40 hS.tau β i j hi
  hDepEqTop β j := depIdentity_44 hS.tau β j
  lamBound_6 β i := depInProof_60 hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change IntMetricSpaceMulActionDepClass.int (zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β))) = false
      cases rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) <;> rfl
    | (_, true) => rfl⟩
  injectiveInProof_2 := injectiveDep_2 hS.tau
  hDepIdentity ω := depEqZero_8 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := cardBound_58 hN hS
    have depInProof_131 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.hLe_4])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans depInProof_131, h2.trans depInProof_131, h3.trans depInProof_131⟩
  size x := by
    have hzs := hN.logDetEqMax
    have hJImpl : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.valuePos_3.le (hN.powStrictBound_2 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.logDetEqMax.2.2.2.2.2) (Nat.cast_nonneg _)
    have hW : K.realInProof_2 ≤ K.realInProof_5 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.realInProof_2 ≤ K.realInProof_5 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.valuePos_8.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.realInProof_5 = K.realInProof_5 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hMatrixBound_9⟩ := cardBound_58 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sumLeCard_5 _ _ (depLePow_6 hN)).trans (cardLeOne hN hY)
    · exact (sumLeCard_5 _ _ (depLePow_3 hN)).trans (cardLeOne hN hI)
    · exact (sumLeCard_5 _ _ (depLePow_5 hN hS.tau ω)).trans (cardLeOne hN hMatrixBound_9)

end RangeInclusionDepDepData

theorem depInProof_33 : DepConditionHeightTransferCondition_3 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact RangeInclusionDepDepData.depInProof_59 hN hS

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
