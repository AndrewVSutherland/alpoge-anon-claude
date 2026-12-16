import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace bneInProof

structure Loc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (t : F) : Prop where
  t0 : t ≠ 0
  lt : v t < 1
  D1 : ∀ g, v (D g) ≤ v g * (v t)⁻¹
  D0Impl : ∀ g, v g ≤ 1 → v (D g) ≤ 1
  δle : ∀ g, v (δ g) ≤ v g
  coeffEqSupport : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1

end bneInProof

namespace bneInProof

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def mk (p : ℝ × ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem multiplicativeEqR (p : ℝ × ℤ) : logLeNatAbs (mk p) = p.1 := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (p : ℝ × ℤ) : primrecSucc (mk p) = -p.2 := by
  simp [primrecSucc, mk]

theorem valueNeZero_152 (p : ℝ × ℤ) : mk p ≠ 0 := WithZero.coe_ne_zero

theorem mulEqAdd_5 (p q : ℝ × ℤ) : mk p * mk q = mk (p + q) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem invEqOfMulEqOneRightEq (p : ℝ × ℤ) : (mk p)⁻¹ = mk (-p) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem oneIdentity_85 : mk 0 = 1 := by
  unfold mk; rfl

theorem multiplicativeIdentity {a : Γ} (ha : a ≠ 0) : a = mk (logLeNatAbs a, -primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [mk, logLeNatAbs, primrecSucc]

theorem toLexIff (p q : ℝ × ℤ) : mk p < mk q ↔ toLex p < toLex q := by
  unfold mk
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.ofAdd_lt

theorem primrecSuccEqZero : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

theorem valueEqZero_57 : logLeNatAbs (0 : Γ) = 0 := by simp [logLeNatAbs]

theorem primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  rw [multiplicativeIdentity ha, multiplicativeIdentity hb, mulEqAdd_5]
  simp only [primrecSuccIdentity_3, Prod.snd_add]; ring

theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  rw [multiplicativeIdentity ha, multiplicativeIdentity hb, mulEqAdd_5]
  simp only [multiplicativeEqR, Prod.fst_add]

theorem primrecSuccIdentity_4 (a : Γ) : primrecSucc a⁻¹ = -primrecSucc a := by
  by_cases ha : a = 0
  · simp [ha, primrecSuccEqZero]
  · rw [multiplicativeIdentity ha, invEqOfMulEqOneRightEq]
    simp only [primrecSuccIdentity_3, Prod.snd_neg]

theorem logInvEq (a : Γ) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  by_cases ha : a = 0
  · simp [ha, valueEqZero_57]
  · rw [multiplicativeIdentity ha, invEqOfMulEqOneRightEq]
    simp only [multiplicativeEqR, Prod.fst_neg]

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  rw [← oneIdentity_85, primrecSuccIdentity_3]; simp

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← oneIdentity_85, multiplicativeEqR]; simp

theorem primrecSuccIdentity_2 (a : Γ) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, primrecSuccEqZero]
    · rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem subEqCard_2 (a : Γ) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha, valueEqZero_57]
    · rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem primrecSuccIdentity_10 (a : Γ) (n : ℤ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, primrecSuccIdentity_2]
  | negSucc k => rw [zpow_negSucc, primrecSuccIdentity_4, primrecSuccIdentity_2, Int.negSucc_eq]; push_cast; ring

theorem powEqMul_6 (a : Γ) (n : ℤ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, subEqCard_2]; push_cast; ring
  | negSucc k => rw [zpow_negSucc, logInvEq, subEqCard_2, Int.negSucc_eq]; push_cast; ring

theorem primrecSuccIdentity_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  rw [div_eq_mul_inv, primrecSuccIdentity ha (inv_ne_zero hb), primrecSuccIdentity_4]; ring

theorem aEqB_161 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b) (ho : primrecSucc a = primrecSucc b) :
    a = b := by
  rw [multiplicativeIdentity ha, multiplicativeIdentity hb, hl, ho]

theorem valuationIffMaximalIdeal {a : Γ} (ha : a ≠ 0) : a < 1 ↔ logLeNatAbs a < 0 ∨ (logLeNatAbs a = 0 ∧ 0 < primrecSucc a) := by
  conv_lhs => rw [multiplicativeIdentity ha, ← oneIdentity_85, toLexIff, Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem xLtOne {a : Γ} (ha : a ≠ 0) (h : logLeNatAbs a < 0) : a < 1 :=
  (valuationIffMaximalIdeal ha).mpr (Or.inl h)

theorem valueNeg_2 {a : Γ} (ha : a ≠ 0) (h1 : a < 1) (h0 : primrecSucc a = 0) : logLeNatAbs a < 0 := by
  rcases (valuationIffMaximalIdeal ha).mp h1 with h | ⟨_, h2⟩
  · exact h
  · omega

theorem tDistinct_5 {v : Valuation F Γ} (hP : ∀ g, logLeNatAbs (v g) = 0) {t : F} (ht : primrecSucc (v t) = 1) :
    t ≠ 0 ∧ v t < 1 := by
  have t0 : t ≠ 0 := by
    rintro rfl; rw [map_zero, primrecSuccEqZero] at ht; exact absurd ht (by norm_num)
  refine ⟨t0, (valuationIffMaximalIdeal ((Valuation.ne_zero_iff v).mpr t0)).mpr (Or.inr ⟨hP t, by omega⟩)⟩

theorem primrecSuccIdentity_194 {v : Valuation F Γ} (hP : ∀ g, logLeNatAbs (v g) = 0) {t : F} (ht : primrecSucc (v t) = 1)
    {g : F} (hg : g ≠ 0) : v g = v t ^ primrecSucc (v g) := by
  have t0 := (tDistinct_5 hP ht).1
  refine aEqB_161 ((Valuation.ne_zero_iff v).mpr hg)
    (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr t0)) ?_ ?_
  · rw [powEqMul_6, hP, hP]; ring
  · rw [primrecSuccIdentity_10, ht]; ring

theorem powIffPrimrecSucc {v : Valuation F Γ} (hP : ∀ g, logLeNatAbs (v g) = 0) {t : F} (ht : primrecSucc (v t) = 1)
    {g : F} (hg : g ≠ 0) (n : ℤ) : v g ≤ v t ^ n ↔ n ≤ primrecSucc (v g) := by
  obtain ⟨t0, tendstoGtCoeff⟩ := tDistinct_5 hP ht
  have evalEqSuccAbove : 0 < v t := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr t0)
  conv_lhs => rw [primrecSuccIdentity_194 hP ht hg]
  exact zpow_le_zpow_iff_right_of_lt_one₀ evalEqSuccAbove tendstoGtCoeff

theorem locInProof_21 {D : Derivation K F F} {v : Valuation F Γ} {δ : F → F} {t : F}
    (hP : PlaceImpl K v) (ht : primrecSucc (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧
      -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) : Loc D v δ t := by
  obtain ⟨t0, tendstoGtCoeff⟩ := tDistinct_5 hP.1 ht
  have matrixInProof_26 : v t ≠ 0 := (Valuation.ne_zero_iff v).mpr t0
  refine ⟨t0, tendstoGtCoeff, fun g => ?_, fun g hg => ?_, hδ, fun c hc => ?_⟩
  · by_cases hCastSuccIdentity : D g = 0
    · rw [hCastSuccIdentity, map_zero]; exact zero_le'
    have hg : g ≠ 0 := by rintro rfl; exact hCastSuccIdentity (map_zero D)
    have h1 := (hD g hCastSuccIdentity).2
    have e : v g * (v t)⁻¹ = v t ^ (primrecSucc (v g) - 1) := by
      conv_lhs => rw [primrecSuccIdentity_194 hP.1 ht hg]
      rw [zpow_sub₀ matrixInProof_26, zpow_one, div_eq_mul_inv]
    rw [e, powIffPrimrecSucc hP.1 ht hCastSuccIdentity]; omega
  · by_cases hCastSuccIdentity : D g = 0
    · rw [hCastSuccIdentity, map_zero]; exact zero_le'
    have hg0 : g ≠ 0 := by rintro rfl; exact hCastSuccIdentity (map_zero D)
    have h0 : 0 ≤ primrecSucc (v g) := by
      rw [← powIffPrimrecSucc hP.1 ht hg0 0, zpow_zero]; exact hg
    have := (hD g hCastSuccIdentity).1 h0
    rw [← zpow_zero (v t), powIffPrimrecSucc hP.1 ht hCastSuccIdentity]; exact this
  · have hc' : algebraMap K F c ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hc
    rw [primrecSuccIdentity_194 hP.1 ht hc', hP.2 c, zpow_zero]

def subringInProof_7 (w v : Valuation F Γ) (g : F) : Prop := primrecSucc (w g) = primrecSucc (v g)

theorem subringInProof_7.mul {w v : Valuation F Γ} {g h : F} (h1 : subringInProof_7 w v g) (h2 : subringInProof_7 w v h) :
    subringInProof_7 w v (g * h) := by
  unfold subringInProof_7 at *
  by_cases hg : g = 0
  · simp [hg]
  by_cases hh : h = 0
  · simp [hh]
  rw [map_mul, map_mul, primrecSuccIdentity ((Valuation.ne_zero_iff w).mpr hg)
    ((Valuation.ne_zero_iff w).mpr hh),
    primrecSuccIdentity ((Valuation.ne_zero_iff v).mpr hg) ((Valuation.ne_zero_iff v).mpr hh), h1, h2]

theorem subringInProof_7.fderivIdentity {w v : Valuation F Γ} {g : F} (h1 : subringInProof_7 w v g) : subringInProof_7 w v g⁻¹ := by
  unfold subringInProof_7 at *
  rw [map_inv₀, map_inv₀, primrecSuccIdentity_4, primrecSuccIdentity_4, h1]

theorem subringInProof_7.evalLePow {w v : Valuation F Γ} {g h : F} (h1 : subringInProof_7 w v g) (h2 : subringInProof_7 w v h) :
    subringInProof_7 w v (g / h) := by
  rw [div_eq_mul_inv]; exact h1.mul h2.fderivIdentity

theorem subringInProof_7.pow {w v : Valuation F Γ} {g : F} (h1 : subringInProof_7 w v g) (n : ℕ) : subringInProof_7 w v (g ^ n) := by
  unfold subringInProof_7 at *
  rw [map_pow, map_pow, primrecSuccIdentity_2, primrecSuccIdentity_2, h1]

theorem subringInProof_7.existsCharZeroIsAlgClosed {w v : Valuation F Γ} {g : F} (h1 : subringInProof_7 w v g) : subringInProof_7 w v (-g) := by
  unfold subringInProof_7 at *
  rw [Valuation.map_neg, Valuation.map_neg]; exact h1

theorem subringInProof_7.ackMembership {w v : Valuation F Γ} : subringInProof_7 w v (1 : F) := by
  unfold subringInProof_7; rw [map_one, map_one]

theorem subringInProof_7.coeffEqSupport {w v : Valuation F Γ} (hw : ∀ c : K, primrecSucc (w (algebraMap K F c)) = 0)
    (hvImpl : ∀ c : K, primrecSucc (v (algebraMap K F c)) = 0) (c : K) : subringInProof_7 w v (algebraMap K F c) := by
  unfold subringInProof_7; rw [hw c, hvImpl c]

theorem subringInProof_7.contDiffAtEqFderiv_2 {w v : Valuation F Γ} (hw : ∀ c : K, primrecSucc (w (algebraMap K F c)) = 0)
    (hvImpl : ∀ c : K, primrecSucc (v (algebraMap K F c)) = 0) (n : ℕ) : subringInProof_7 w v (n : F) := by
  rw [← map_natCast (algebraMap K F) n]; exact subringInProof_7.coeffEqSupport hw hvImpl _

theorem subringInProof_7.ofNatGt {w v : Valuation F Γ} (hw : ∀ c : K, primrecSucc (w (algebraMap K F c)) = 0)
    (hvImpl : ∀ c : K, primrecSucc (v (algebraMap K F c)) = 0) (n : ℕ) [n.AtLeastTwo] :
    subringInProof_7 w v (OfNat.ofNat n : F) := by
  rw [← map_ofNat (algebraMap K F) n]; exact subringInProof_7.coeffEqSupport hw hvImpl _

theorem xMemUnivImage {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (hN : 1 ≤ N) :
    x ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases h : j = i <;> simp [h] <;> omega
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem getMemUnivImage {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) : x / y ∈ univImage N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ => 0, fun _ => by simp, by simpa using hy0⟩
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, fun k => ?_, ?_⟩
  · have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, Ne.symm hij] <;> omega
  · rw [Fintype.prod_eq_mul i j hij]
    · simp [Ne.symm hij, div_eq_mul_inv]
    · intro k hk; simp [hk.1, hk.2]

def AnalyticOnNhdMapsToCondition_4 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) : List F :=
  LevelSeven.rangeEqTop D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
    mvPolynomialInProof_56 D δ (u ∘ σ) :: nonnegativeMaxNonnegative D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c =>
      [adjoinEqA D (u ∘ σ) c, pointSubmodule_2 D δ (u ∘ σ) c]

theorem univImageIdentity_3 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) :
    univImageUniv_2 D δ u = univImage 100 (AnalyticOnNhdMapsToCondition_4 D δ u) := rfl

variable {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F}

theorem gMembership_24 {g : F} (hg : g ∈ AnalyticOnNhdMapsToCondition_4 D δ u) : g ∈ univImageUniv_2 D δ u := by
  rw [univImageIdentity_3]; exact xMemUnivImage hg (by norm_num)

theorem bneMem {x y : F} (hx : x ∈ AnalyticOnNhdMapsToCondition_4 D δ u) (hy : y ∈ AnalyticOnNhdMapsToCondition_4 D δ u) (hy0 : y ≠ 0) :
    x / y ∈ univImageUniv_2 D δ u := by
  rw [univImageIdentity_3]; exact getMemUnivImage hx hy hy0 (by norm_num)

theorem memAppendLeftMemConsOfMemMem (i : Fin 4) : u i ∈ AnalyticOnNhdMapsToCondition_4 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))

theorem addMembership_50 (i j : Fin 4) : u i + u j ∈ AnalyticOnNhdMapsToCondition_4 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem subringIdentityMembership_7 (i j : Fin 4) : subringIdentity D (u i / u j) ∈ AnalyticOnNhdMapsToCondition_4 D δ u := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _
        (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))

theorem gMembership_36 (σ : Perm (Fin 4)) {g : F}
    (hg : g ∈ mvPolynomialInProof_56 D δ (u ∘ σ) :: nonnegativeMaxNonnegative D δ (u ∘ σ) :: ([0, 1, 1 / 7, 1 / 8] : List F).flatMap
      fun c => [adjoinEqA D (u ∘ σ) c, pointSubmodule_2 D δ (u ∘ σ) c]) : g ∈ AnalyticOnNhdMapsToCondition_4 D δ u := by
  unfold AnalyticOnNhdMapsToCondition_4
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⇑σ, ?_, hg⟩)
  simp

theorem mvPolynomialMembership_57 (σ : Perm (Fin 4)) : mvPolynomialInProof_56 D δ (u ∘ σ) ∈ AnalyticOnNhdMapsToCondition_4 D δ u := gMembership_36 σ (by simp)

theorem gMembershipMem (σ : Perm (Fin 4)) : nonnegativeMaxNonnegative D δ (u ∘ σ) ∈ AnalyticOnNhdMapsToCondition_4 D δ u := gMembership_36 σ (by simp)

theorem gMembershipMem_2 (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    adjoinEqA D (u ∘ σ) c ∈ AnalyticOnNhdMapsToCondition_4 D δ u :=
  gMembership_36 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

theorem pointSubmoduleMembership (σ : Perm (Fin 4)) {c : F} (hc : c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) :
    pointSubmodule_2 D δ (u ∘ σ) c ∈ AnalyticOnNhdMapsToCondition_4 D δ u :=
  gMembership_36 σ (by rcases hc with rfl | rfl | rfl | rfl <;> simp)

end

end bneInProof


namespace bneInProof

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ : F → F} {t : F}

theorem valuePos_265 (H : Loc D v δ t) : 0 < v t ∧ 1 ≤ (v t)⁻¹ := by
  have h0 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 H.t0
  have hp : 0 < v t := lt_of_le_of_ne zero_le (Ne.symm h0)
  exact ⟨hp, (one_le_inv₀ hp).2 H.lt.le⟩

theorem mulLeAdd_23 {x y : F} {a b : Γ} (hx : v x ≤ a) (hy : v y ≤ b) : v (x * y) ≤ a * b := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem mapDivDivOneEq {x y : F} (hy : v y = 1) : v (x / y) = v x := by
  rw [map_div₀, hy, div_one]

theorem mapDivDivEqMulInvLe {x : F} (hx : v x ≤ 1) : v (x / t) ≤ (v t)⁻¹ := by
  rw [map_div₀, div_eq_mul_inv]; exact mul_le_of_le_one_left' hx

theorem oneIdentity_394 (H : Loc D v δ t) {n : ℕ} (hn : (n : F) ≠ 0) : v (n : F) = 1 := by
  have e : (n : F) = algebraMap K F (n : K) := (map_natCast (algebraMap K F) n).symm
  rw [e]
  exact H.coeffEqSupport _ (fun h => hn (by rw [e, h, map_zero]))

theorem oneIdentity_362 [CharZero F] (H : Loc D v δ t) : v (2 : F) = 1 := by
  have h := oneIdentity_394 H (n := 2) (by norm_num)
  simpa using h

theorem subringIdentityBound_2 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (subringIdentity D g) ≤ (v t)⁻¹ := by
  have hvImpl : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  unfold subringIdentity
  rw [map_div₀, div_eq_mul_inv]
  calc v (D g) * (v g)⁻¹ ≤ v g * (v t)⁻¹ * (v g)⁻¹ := mul_le_mul' (H.D1 g) le_rfl
    _ = (v t)⁻¹ := by rw [mul_right_comm, mul_inv_cancel₀ hvImpl, one_mul]

theorem subringIdentityLeOne_3 (H : Loc D v δ t) {g : F} (hg : v g = 1) : v (subringIdentity D g) ≤ 1 := by
  unfold subringIdentity; rw [map_div₀, hg, div_one]; exact H.D0Impl g hg.le

theorem oneBound_242 (H : Loc D v δ t) {g : F} (hg : g ≠ 0) : v (δ g / g) ≤ 1 := by
  have hvImpl : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  rw [map_div₀, div_eq_mul_inv]
  calc v (δ g) * (v g)⁻¹ ≤ v g * (v g)⁻¹ := mul_le_mul' (H.δle g) le_rfl
    _ = 1 := mul_inv_cancel₀ hvImpl

theorem symbolEqSubringIdentity_2 {g G : F} (hg : g ≠ 0) (hG : G ≠ 0) :
    symbol D δ g G = δ g / g * subringIdentity D G - δ G / G * subringIdentity D g := by
  unfold symbol subringIdentity; field_simp

theorem mvPolynomialLeB_4 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (hB : 1 ≤ B) (hom : v (subringIdentity D (b 0 / b 1)) ≤ B) :
    v (mvPolynomialInProof_56 D δ b) ≤ B := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  unfold mvPolynomialInProof_56 jjImpl
  rw [mapDivDivOneEq hl, mapDivDivOneEq (oneIdentity_362 H), symbolEqSubringIdentity_2 hg hG]
  apply Valuation.map_sub_le
  · calc _ ≤ 1 * 1 := mulLeAdd_23 (oneBound_242 H hg) (show v (subringIdentity D (b 1 / b 3)) ≤ 1 from le_of_eq hl)
      _ ≤ B := by rw [one_mul]; exact hB
  · calc _ ≤ 1 * B := mulLeAdd_23 (oneBound_242 H hG) hom
      _ = B := one_mul B

theorem mulBoundInProof_482 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (tA D b) ≤ (v t)⁻¹) (c : F) (hc : v c ≤ 1) :
    v (adjoinEqA D b c) ≤ (v t)⁻¹ * (v t)⁻¹ := by
  have hP := (valuePos_265 H).2
  unfold adjoinEqA
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · calc v (tA D b) ≤ (v t)⁻¹ * 1 := by rw [mul_one]; exact htA
      _ ≤ _ := mul_le_mul' le_rfl hP
  · rw [mapDivDivOneEq hl]
    calc v (D (tA D b)) ≤ v (tA D b) * (v t)⁻¹ := H.D1 _
      _ ≤ _ := mul_le_mul' htA le_rfl
  · calc _ ≤ 1 * ((v t)⁻¹ * (v t)⁻¹) :=
        mulLeAdd_23 hc (by rw [map_pow, sq]; exact mul_le_mul' htA htA)
      _ = _ := one_mul _

theorem oneBound_460 (H : Loc D v δ t) (b : Fin 4 → F) (hl : v (lam D b) = 1)
    (htA : v (tA D b) ≤ 1) (c : F) (hc : v c ≤ 1) : v (adjoinEqA D b c) ≤ 1 := by
  unfold adjoinEqA
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · exact htA
  · rw [mapDivDivOneEq hl]; exact H.D0Impl _ htA
  · rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' htA 2)

theorem pointSubmoduleEqMul_3 [CharZero F] (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (c : F) :
    pointSubmodule_2 D δ b c = δ (tA D b) - δ (b 1 / b 3) / (b 1 / b 3) * (adjoinEqA D b c - tA D b) +
      c * tA D b * (δ (b 0 / b 1) / (b 0 / b 1)) := by
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hb0Impl := hb 0
  have hb1 := hb 1
  have coeffInProof_53 := hb 3
  have e1 : subringIdentity D (b 1 / b 3) = lam D b := rfl
  have e2 : subringIdentity D (b 0 / b 1) = tA D b * lam D b := by
    show subringIdentity D (b 0 / b 1) = subringIdentity D (b 0 / b 1) / lam D b * lam D b
    field_simp
  unfold pointSubmodule_2 adjoinEqA mvPolynomialInProof_56 jjImpl
  rw [symbolEqSubringIdentity_2 hg hG, e1, e2]
  generalize δ (tA D b) = injectiveNeSubmatrix
  generalize D (tA D b) = logLeSubmodule
  generalize tA D b = T
  field_simp
  ring

theorem pointSubmoduleLeMax_7 [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (hl : v (lam D b) = 1) (B : Γ) (_hB : 1 ≤ B) (htA : v (tA D b) ≤ B) (c : F)
    (hc : v c ≤ 1) : v (pointSubmodule_2 D δ b c) ≤ max (v (adjoinEqA D b c)) B := by
  have hAlgebraMapNeZero : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hG : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  rw [pointSubmoduleEqMul_3 b hb hAlgebraMapNeZero c]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · exact ((H.δle _).trans htA).trans (le_max_right _ _)
  · calc _ ≤ 1 * max (v (adjoinEqA D b c)) B :=
        mulLeAdd_23 (oneBound_242 H hG) (Valuation.map_sub_le v (le_max_left _ _) (htA.trans (le_max_right _ _)))
      _ = _ := one_mul _
  · calc _ ≤ 1 * B * 1 := mulLeAdd_23 (mulLeAdd_23 hc htA) (oneBound_242 H hg)
      _ ≤ _ := by rw [one_mul, mul_one]; exact le_max_right _ _

theorem valuePosDivNeZeroLe [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm0 : 0 < m) (hm : v (b 0 / b 1) = v t ^ m) (hl : v (lam D b) = 1) :
    v (adjoinEqA D b ((m : F)⁻¹)) ≤ (v t)⁻¹ := by
  obtain ⟨hp, hP⟩ := valuePos_265 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have ht0Impl := H.t0
  have isHomogeneousGt : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hAlgebraMapNeZero : lam D b ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hl]; exact one_ne_zero)
  obtain ⟨h, hh⟩ : ∃ h, h = b 0 / b 1 / t ^ m := ⟨_, rfl⟩
  have hDegIdentity_2 : v h = 1 := by
    rw [hh, map_div₀, hm, map_pow, div_self (pow_ne_zero _ hp.ne')]
  have h0 : h ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hDegIdentity_2]; exact one_ne_zero)
  have hPowIdentity_944 : b 0 / b 1 = t ^ m * h := by
    rw [hh]; field_simp
  obtain ⟨β, hβ⟩ : ∃ β, β = D h / h := ⟨_, rfl⟩
  have hO : subringIdentity D (b 0 / b 1) = m * D t / t + β := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hβ]
    unfold subringIdentity
    rw [hPowIdentity_944, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hMem_2 : D (subringIdentity D (b 0 / b 1)) = m * D (D t) / t - m * D t ^ 2 / t ^ 2 + D β := by
    rw [hO, map_add D, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have hzcImpl : adjoinEqA D b ((m : F)⁻¹) = (m * D t / t + β) / lam D b -
      (m * D t / t + β) * D (lam D b) / lam D b ^ 3 +
      (m * D (D t) / t + 2 * D t * β / t + D β + β ^ 2 / m) / lam D b ^ 2 := by
    have htA : tA D b = subringIdentity D (b 0 / b 1) / lam D b := rfl
    unfold adjoinEqA
    rw [htA, Derivation.leibniz_div, hMem_2, hO]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hzcImpl]
  have hDt : v (D t) ≤ 1 := H.D0Impl t H.lt.le
  have hBne_5 : v (D (D t)) ≤ 1 := H.D0Impl _ hDt
  have hAddBound_15 : v β ≤ 1 := by rw [hβ, map_div₀, hDegIdentity_2, div_one]; exact H.D0Impl h hDegIdentity_2.le
  have hMulIdentity_35 : v (D β) ≤ 1 := H.D0Impl _ hAddBound_15
  have hvm : v (m : F) = 1 := oneIdentity_394 H isHomogeneousGt
  have hO1 : v (m * D t / t + β) ≤ (v t)⁻¹ := by rw [← hO]; exact subringIdentityBound_2 H hg
  have hDl : v (D (lam D b)) ≤ 1 := H.D0Impl _ hl.le
  have realInProof_36 : v (lam D b ^ 3) = 1 := by rw [map_pow, hl, one_pow]
  have hl2Impl : v (lam D b ^ 2) = 1 := by rw [map_pow, hl, one_pow]
  apply Valuation.map_add_le
  apply Valuation.map_sub_le
  · rw [mapDivDivOneEq hl]; exact hO1
  · rw [mapDivDivOneEq realInProof_36]
    calc _ ≤ (v t)⁻¹ * 1 := mulLeAdd_23 hO1 hDl
      _ = _ := mul_one _
  · rw [mapDivDivOneEq hl2Impl]
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · apply mapDivDivEqMulInvLe
      calc _ ≤ 1 * 1 := mulLeAdd_23 hvm.le hBne_5
        _ = 1 := one_mul 1
    · apply mapDivDivEqMulInvLe
      calc _ ≤ 1 * 1 * 1 := mulLeAdd_23 (mulLeAdd_23 (oneIdentity_362 H).le hDt) hAddBound_15
        _ = 1 := by rw [one_mul, one_mul]
    · exact hMulIdentity_35.trans hP
    · rw [map_div₀, hvm, div_one, map_pow]; exact (pow_le_one' hAddBound_15 2).trans hP

theorem mvPolynomialPointSubmodule [CharZero F] (H : Loc D v δ t) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (m : ℕ)
    (hm : v (b 0 / b 1) = v t ^ m) (principalizationGeometryHypotheses_2 : v (b 1 / b 3) = 1) (hl : v (lam D b) = 1) :
    v (tA D b) ≤ (v t)⁻¹ ∧ v (mvPolynomialInProof_56 D δ b) ≤ (v t)⁻¹ ∧
    (∀ c : F, v c ≤ 1 → v (adjoinEqA D b c) ≤ (v t ^ 2)⁻¹) ∧
    (∀ c : F, v c ≤ 1 → v (pointSubmodule_2 D δ b c) ≤ max (v (adjoinEqA D b c)) (v t)⁻¹) ∧
    (m = 0 → v (tA D b) ≤ 1 ∧ v (mvPolynomialInProof_56 D δ b) ≤ 1 ∧
      ∀ c : F, v c ≤ 1 → v (adjoinEqA D b c) ≤ 1 ∧ v (pointSubmodule_2 D δ b c) ≤ 1) ∧
    (0 < m → v (adjoinEqA D b ((m : F)⁻¹)) ≤ (v t)⁻¹) := by
  obtain ⟨hp, hP⟩ := valuePos_265 H
  have hg : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have htA : v (tA D b) ≤ (v t)⁻¹ := by
    show v (subringIdentity D (b 0 / b 1) / lam D b) ≤ _
    rw [mapDivDivOneEq hl]; exact subringIdentityBound_2 H hg
  refine ⟨htA, mvPolynomialLeB_4 H b hb hl _ hP (subringIdentityBound_2 H hg), fun c hc => ?_,
    fun c hc => pointSubmoduleLeMax_7 H b hb hl _ hP htA c hc, fun h0 => ?_,
    fun hm0 => valuePosDivNeZeroLe H b hb m hm0 hm hl⟩
  · rw [← inv_pow, sq]; exact mulBoundInProof_482 H b hl htA c hc
  · have hm1 : v (b 0 / b 1) = 1 := by rw [hm, h0, pow_zero]
    have hom : v (subringIdentity D (b 0 / b 1)) ≤ 1 := subringIdentityLeOne_3 H hm1
    have hLeOfLtIdentity : v (tA D b) ≤ 1 := by
      show v (subringIdentity D (b 0 / b 1) / lam D b) ≤ _
      rw [mapDivDivOneEq hl]; exact hom
    refine ⟨hLeOfLtIdentity, mvPolynomialLeB_4 H b hb hl 1 le_rfl hom, fun c hc => ⟨oneBound_460 H b hl hLeOfLtIdentity c hc, ?_⟩⟩
    exact (pointSubmoduleLeMax_7 H b hb hl 1 le_rfl hLeOfLtIdentity c hc).trans (max_le (oneBound_460 H b hl hLeOfLtIdentity c hc) le_rfl)

end

end bneInProof

namespace bneInProof

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aIdentity {a : Γ} (h : a ≠ 0) : 0 < a := lt_of_le_of_ne zero_le' (Ne.symm h)

theorem mulEqAdd_21 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    primrecSucc (v (x * y)) = primrecSucc (v x) + primrecSucc (v y) := by
  rw [map_mul]; exact primrecSuccIdentity ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem subIdentity_171 (v : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    primrecSucc (v (x / y)) = primrecSucc (v x) - primrecSucc (v y) := by
  rw [map_div₀]; exact primrecSuccIdentity_5 ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy)

theorem powEqS (v : Valuation F Γ) (x : F) (n : ℕ) : primrecSucc (v (x ^ n)) = n * primrecSucc (v x) := by
  rw [map_pow]; exact primrecSuccIdentity_2 _ n


def isAdicCompleteIdeal_2 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem equivIdentity_13 (f : Fin 4 → F) : existsFrameFlat f = f ∘ isAdicCompleteIdeal_2 := by
  funext i; fin_cases i <;> rfl

theorem aIdentity_28 (f : Fin 4 → F) : existsFrameFlat (existsFrameFlat f) = f := by
  funext i; fin_cases i <;> rfl

theorem mulIdentity_1034 (u : Fin 4 → F) (τ : Perm (Fin 4)) : existsFrameFlat (u ∘ τ) = u ∘ ⇑(τ * isAdicCompleteIdeal_2) := by
  rw [equivIdentity_13, Perm.coe_mul]; rfl

theorem unfoldLeSupLe (w : Valuation F Γ) (f : Fin 4 → F) (i : Fin 4) : w (f i) ≤ maxCoordinateValuation w f :=
  Finset.le_sup (f := fun j => w (f j)) (Finset.mem_univ i)

theorem existsExistsMemEqSupUniv_10 (w : Valuation F Γ) (f : Fin 4 → F) : ∃ i, maxCoordinateValuation w f = w (f i) := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j => w (f j))
  exact ⟨i, h⟩

theorem leAntisymmUnfoldEq_2 (w : Valuation F Γ) (f : Fin 4 → F) (τ : Perm (Fin 4)) :
    maxCoordinateValuation w (f ∘ τ) = maxCoordinateValuation w f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => unfoldLeSupLe w f (τ i)
  · refine Finset.sup_le fun i _ => ?_
    have := unfoldLeSupLe w (f ∘ τ) (τ.symm i)
    simpa using this

theorem inlLeAntisymmEq {w : Valuation F Γ} {b : Fin 4 → F} (h01Impl : w (b 0) ≤ w (b 1))
    (h23 : w (b 2) ≤ w (b 3)) : maxCoordinateValuation w b = w (b 1) ∨ maxCoordinateValuation w b = w (b 3) := by
  obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv_10 w b
  match i, hi with
  | 0, hi => exact Or.inl (le_antisymm (hi.trans_le h01Impl) (unfoldLeSupLe w b 1))
  | 1, hi => exact Or.inl hi
  | 2, hi => exact Or.inr (le_antisymm (hi.trans_le h23) (unfoldLeSupLe w b 3))
  | 3, hi => exact Or.inr hi

theorem subringIdentityIdentity_32 {g : F} (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

structure mvPolynomialMatrix (D : Derivation K F F) (w v : Valuation F Γ) (δ : F → F) (t : F)
    (u : Fin 4 → F) : Prop where
  loc : Loc D v δ t
  submoduleZMod_9 : ∀ g, logLeNatAbs (v g) = 0
  wittVector_6 : primrecSucc (v t) = 1
  tr : ∀ g ∈ univImageUniv_2 D δ u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)
  analyticAtEqDet : ∀ c : K, primrecSucc (w (algebraMap K F c)) = 0
  comapIffValuation_3 : ∀ c : K, primrecSucc (v (algebraMap K F c)) = 0
  valuationMapAddEqOfLtLeftEq : w 7 = 1
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  polynomialInProof : ∀ i, primrecSucc (v (u i)) - primrecSucc (maxCoordinateValuation v u) = 0 ∨ 7 ≤ primrecSucc (v (u i)) - primrecSucc (maxCoordinateValuation v u)

section
variable [CharZero F] {w v : Valuation F Γ} {δ : F → F} {t : F} {u : Fin 4 → F}

theorem mvPolynomialMatrix.subringInProof_394 (E : mvPolynomialMatrix D w v δ t u) {g : F} (hg : g ∈ AnalyticOnNhdMapsToCondition_4 D δ u) : subringInProof_7 w v g :=
  (E.tr g (gMembership_24 hg)).1

theorem mvPolynomialMatrix.injectivePolynomial (E : mvPolynomialMatrix D w v δ t u) (n : ℕ) : subringInProof_7 w v (n : F) := by
  have := subringInProof_7.coeffEqSupport E.analyticAtEqDet E.comapIffValuation_3 (n : K); simpa using this

theorem mvPolynomialMatrix.comapIffValuation_5 (E : mvPolynomialMatrix D w v δ t u) {x : F} (n : ℤ) :
    v x ≤ v t ^ n ↔ (x ≠ 0 → n ≤ primrecSucc (v x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [powIffPrimrecSucc E.submoduleZMod_9 E.wittVector_6 hx]; exact ⟨fun h _ => h, fun h => h hx⟩

theorem mvPolynomialMatrix.primrecSuccNonneg_69 (E : mvPolynomialMatrix D w v δ t u) {x : F} (h : v x ≤ 1) (hx : x ≠ 0) : 0 ≤ primrecSucc (v x) :=
  (E.comapIffValuation_5 0).1 (by rwa [zpow_zero]) hx

theorem mvPolynomialMatrix.primrecSuccBound_22 (E : mvPolynomialMatrix D w v δ t u) {x : F} (h : v x ≤ (v t)⁻¹) (hx : x ≠ 0) :
    -1 ≤ primrecSucc (v x) :=
  (E.comapIffValuation_5 (-1)).1 (by rwa [zpow_neg_one]) hx

theorem mvPolynomialMatrix.primrecSuccBound_24 (E : mvPolynomialMatrix D w v δ t u) {x : F} (h : v x ≤ (v t ^ 2)⁻¹) (hx : x ≠ 0) :
    -2 ≤ primrecSucc (v x) :=
  (E.comapIffValuation_5 (-2)).1 (by simpa [zpow_neg] using h) hx

theorem mvPolynomialMatrix.valuationLeOne (E : mvPolynomialMatrix D w v δ t u) {n : ℕ} (hn : n ≠ 0) : v (n : F) = 1 := by
  have ho : primrecSucc (v (n : F)) = 0 := by have := E.comapIffValuation_3 (n : K); simpa using this
  rw [primrecSuccIdentity_194 E.submoduleZMod_9 E.wittVector_6 (Nat.cast_ne_zero.2 hn), ho, zpow_zero]

theorem mvPolynomialMatrix.finitePlaceEqFinrank (E : mvPolynomialMatrix D w v δ t u) {x y : F} (hx : x ∈ AnalyticOnNhdMapsToCondition_4 D δ u) (hy : y ∈ AnalyticOnNhdMapsToCondition_4 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : primrecSucc (v y) < primrecSucc (v x)) : w x < w y := by
  by_contra hc
  simp only [not_lt] at hc
  have h1 : w (y / x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (aIdentity ((Valuation.ne_zero_iff w).2 hx0))]; exact hc
  have h2 := (E.tr _ (bneMem hy hx hx0)).2 h1
  have h3 := E.primrecSuccNonneg_69 h2 (div_ne_zero hy0 hx0)
  rw [subIdentity_171 v hy0 hx0] at h3
  omega

theorem mvPolynomialMatrix.primrecSuccBound_2 (E : mvPolynomialMatrix D w v δ t u) {x y : F} (hx : x ∈ AnalyticOnNhdMapsToCondition_4 D δ u) (hy : y ∈ AnalyticOnNhdMapsToCondition_4 D δ u)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : w x ≤ w y) : primrecSucc (v y) ≤ primrecSucc (v x) := by
  by_contra hc; simp only [not_le] at hc
  exact absurd h (not_le.2 (E.finitePlaceEqFinrank hy hx hy0 hx0 hc))

theorem mvPolynomialMatrix.primrecSuccNonneg_5 (E : mvPolynomialMatrix D w v δ t u) {x : F} (hx : subringInProof_7 w v x)
    (h : x ≠ 0 → 0 ≤ primrecSucc (v x)) : 0 ≤ primrecSucc (w x) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero, primrecSuccEqZero]
  · rw [show primrecSucc (w x) = primrecSucc (v x) from hx]; exact h h0

theorem mvPolynomialMatrix.isSchemeTheoreticallyDominantSpec (E : mvPolynomialMatrix D w v δ t u) {a c : F} (ha : subringInProof_7 w v a) (hc : subringInProof_7 w v c)
    (hac : subringInProof_7 w v (a + c)) (hlt : v a < v c) : w (a + c) = w c := by
  have ha' : primrecSucc (w a) = primrecSucc (v a) := ha
  have hc' : primrecSucc (w c) = primrecSucc (v c) := hc
  have hAddLeA : primrecSucc (w (a + c)) = primrecSucc (v (a + c)) := hac
  by_cases ha0 : a = 0
  · rw [ha0, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hlt; exact not_lt_zero hlt
  have hAddEqValuation_9 : v (a + c) = v c := Valuation.map_add_eq_of_lt_right v hlt
  have subgroupZMod_3 : primrecSucc (v a) ≠ primrecSucc (v c) := by
    intro h
    exact hlt.ne (aEqB_161 ((Valuation.ne_zero_iff v).2 ha0) ((Valuation.ne_zero_iff v).2 hc0)
      (by rw [E.submoduleZMod_9, E.submoduleZMod_9]) h)
  rcases lt_trichotomy (w a) (w c) with h | h | h
  · exact Valuation.map_add_eq_of_lt_right w h
  · exact absurd (by rw [← ha', ← hc', h]) subgroupZMod_3
  · exfalso
    have h1 : w (a + c) = w a := Valuation.map_add_eq_of_lt_left w h
    apply subgroupZMod_3
    rw [← ha', ← h1, hAddLeA, hAddEqValuation_9]

theorem mvPolynomialMatrix.completionIdentityLeToReal (E : mvPolynomialMatrix D w v δ t u) (i : Fin 4) : primrecSucc (maxCoordinateValuation v u) ≤ primrecSucc (v (u i)) := by
  rcases E.polynomialInProof i with h | h <;> omega

theorem mvPolynomialMatrix.primrecSuccIdentity_13 (E : mvPolynomialMatrix D w v δ t u) : ∃ j, primrecSucc (maxCoordinateValuation v u) = primrecSucc (v (u j)) := by
  obtain ⟨j, hj⟩ := existsExistsMemEqSupUniv_10 v u; exact ⟨j, by rw [hj]⟩

theorem matrixMemPre {δ : F → F} {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ) (i : Fin 4) :
    b i ∈ AnalyticOnNhdMapsToCondition_4 D δ u := by
  rw [hb]; exact memAppendLeftMemConsOfMemMem (τ i)

theorem mvPolynomialMatrix.rangeLeStar (E : mvPolynomialMatrix D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    (i : Fin 4) : b i ≠ 0 ∧ primrecSucc (maxCoordinateValuation v u) ≤ primrecSucc (v (b i)) ∧
      (primrecSucc (v (b i)) - primrecSucc (maxCoordinateValuation v u) = 0 ∨ 7 ≤ primrecSucc (v (b i)) - primrecSucc (maxCoordinateValuation v u)) := by
  subst hb; exact ⟨E.ne _, E.completionIdentityLeToReal (τ i), E.polynomialInProof (τ i)⟩

theorem mvPolynomialMatrix.primrecSuccIdentity_31 (E : mvPolynomialMatrix D w v δ t u) {b : Fin 4 → F} {τ : Perm (Fin 4)} (hb : b = u ∘ τ)
    {j : Fin 4} (hj : ∀ i, w (b i) ≤ w (b j)) : primrecSucc (v (b j)) = primrecSucc (maxCoordinateValuation v u) := by
  obtain ⟨k, hk⟩ := E.primrecSuccIdentity_13
  have h1 : primrecSucc (v (b j)) ≤ primrecSucc (v (b (τ.symm k))) :=
    E.primrecSuccBound_2 (matrixMemPre hb _) (matrixMemPre hb _) (E.rangeLeStar hb _).1 (E.rangeLeStar hb _).1 (hj _)
  have h2 : b (τ.symm k) = u k := by rw [hb]; simp
  rw [h2] at h1
  have := (E.rangeLeStar hb j).2.1
  omega

theorem valuationNeZeroIffLe {v : Valuation F Γ} {δ : F → F} {t : F} (H : Loc D v δ t) (h2 : v (2 : F) = 1)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v (jjImpl D δ g h) ≤ (v t)⁻¹ := by
  have hValuationIdentity_4 := (Valuation.ne_zero_iff v).2 hg
  have hDegIdentity_2 := (Valuation.ne_zero_iff v).2 hh
  have hnum : v (δ g * D h - δ h * D g) ≤ v g * v h * (v t)⁻¹ := by
    apply Valuation.map_sub_le
    · rw [map_mul]
      calc v (δ g) * v (D h) ≤ v g * (v h * (v t)⁻¹) := mul_le_mul' (H.δle g) (H.D1 h)
        _ = v g * v h * (v t)⁻¹ := (mul_assoc _ _ _).symm
    · rw [map_mul]
      calc v (δ h) * v (D g) ≤ v h * (v g * (v t)⁻¹) := mul_le_mul' (H.δle h) (H.D1 g)
        _ = v g * v h * (v t)⁻¹ := by rw [← mul_assoc, mul_comm (v h)]
  have hgh : v g * v h ≠ 0 := mul_ne_zero hValuationIdentity_4 hDegIdentity_2
  simp only [jjImpl, symbol, map_div₀, map_mul, h2, div_one]
  calc v (δ g * D h - δ h * D g) / (v g * v h) ≤ v g * v h * (v t)⁻¹ / (v g * v h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hnum le_rfl
    _ = (v t)⁻¹ := by rw [mul_comm (v g * v h), mul_div_assoc, div_self hgh, mul_one]

theorem mvPolynomialMatrix.primrecSuccIdentity_215 (E : mvPolynomialMatrix D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (h01Impl : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = maxCoordinateValuation w b) (hH : SubDegLowFlagData D w δ b Θ)
    (hΘ : Θ ≠ 0) (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0) (hL : w (lam D b) = L) (hIcoMembership_2 : primrecSucc L = 0) (hL0Impl : L ≠ 0) :
    primrecSucc (v (b 1)) = primrecSucc (v (b 3)) := by
  have mvPolynomialBound_3 : ∀ i, b i ∈ AnalyticOnNhdMapsToCondition_4 D δ u := matrixMemPre hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.rangeLeStar hb i).1
  have singleEqProdIdentity : ∀ i, subringInProof_7 w v (b i) := fun i => E.subringInProof_394 (mvPolynomialBound_3 i)
  have valuationIdentity_252 : primrecSucc (v (b 3)) = primrecSucc (maxCoordinateValuation v u) := E.primrecSuccIdentity_31 hb (j := 3) (fun i => h3 ▸ unfoldLeSupLe w b i)
  have h13 : primrecSucc (v (b 3)) ≤ primrecSucc (v (b 1)) :=
    E.primrecSuccBound_2 (mvPolynomialBound_3 1) (mvPolynomialBound_3 3) (bne 1) (bne 3) (h3 ▸ unfoldLeSupLe w b 1)
  have h10Impl : primrecSucc (v (b 1)) ≤ primrecSucc (v (b 0)) := E.primrecSuccBound_2 (mvPolynomialBound_3 0) (mvPolynomialBound_3 1) (bne 0) (bne 1) h01Impl
  have hk := (E.rangeLeStar hb 1).2.2
  have hMaxEqBy_5 : primrecSucc (w (b 1 / b 3)) = primrecSucc (v (b 1 / b 3)) := (singleEqProdIdentity 1).evalLePow (singleEqProdIdentity 3)
  have tendstoGtCoeff : primrecSucc (w (lam D b)) = primrecSucc (v (lam D b)) := by
    have : subringInProof_7 w v (lam D b) := by rw [hb]; exact E.subringInProof_394 (subringIdentityMembership_7 (τ 1) (τ 3))
    exact this
  have hAlgebraMapNeZero : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact hL0Impl hL.symm
  have hlo : primrecSucc (v (lam D b)) = 0 := by rw [← tendstoGtCoeff, hL, hIcoMembership_2]
  have hValuationDistinct_21 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (bne 1) (bne 3))
  have hlast := (hH h3).2.2.2.2
  split_ifs at hlast with hA
  · have hClosedBallMembership : b 1 * nonnegativeMaxNonnegative D δ b / lam D b ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow two_ne_zero] at hlast
      exact mul_ne_zero hΘ hValuationDistinct_21 hlast.symm
    have tX : primrecSucc (w (b 1 * nonnegativeMaxNonnegative D δ b / lam D b)) = primrecSucc (v (b 1 * nonnegativeMaxNonnegative D δ b / lam D b)) := by
      have : subringInProof_7 w v (nonnegativeMaxNonnegative D δ b) := by rw [hb]; exact E.subringInProof_394 (gMembershipMem τ)
      have : subringInProof_7 w v (lam D b) := tendstoGtCoeff
      exact ((singleEqProdIdentity 1).mul ‹subringInProof_7 w v (nonnegativeMaxNonnegative D δ b)›).evalLePow this
    have he := congrArg primrecSucc hlast
    rw [primrecSuccIdentity_2, primrecSuccIdentity hΘ hValuationDistinct_21, hPrimrecSuccEqZero_11, hMaxEqBy_5, tX, subIdentity_171 v (bne 1) (bne 3)] at he
    have hs0 : b 0 + b 1 ≠ 0 := by rw [hb]; exact E.off _ _ (by simp)
    have hG0Impl : b 1 / b 3 ≠ 0 := div_ne_zero (bne 1) (bne 3)
    have hH0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 (bne 3)
    have hXe : b 1 * nonnegativeMaxNonnegative D δ b / lam D b =
        (b 0 + b 1) * jjImpl D δ (b 1 / b 3) ((b 0 + b 1) / b 3) / (b 3 * lam D b) := by
      have := bne 1; have := bne 3
      simp only [nonnegativeMaxNonnegative]; field_simp
    have hj0 : jjImpl D δ (b 1 / b 3) ((b 0 + b 1) / b 3) ≠ 0 := by
      intro h0; apply hClosedBallMembership; rw [hXe, h0]; ring
    have hjb := E.primrecSuccBound_22 (valuationNeZeroIffLe E.loc (by simpa using E.valuationLeOne (n := 2) (by norm_num)) hG0Impl hH0) hj0
    have hsbImpl : primrecSucc (v (b 1)) ≤ primrecSucc (v (b 0 + b 1)) := by
      refine (E.comapIffValuation_5 _).1 ?_ hs0
      apply Valuation.map_add_le
      · exact (E.comapIffValuation_5 _).2 (fun _ => h10Impl)
      · exact (E.comapIffValuation_5 _).2 (fun _ => le_refl _)
    rw [hXe, subIdentity_171 v (mul_ne_zero hs0 hj0) (mul_ne_zero (bne 3) hAlgebraMapNeZero), mulEqAdd_21 v hs0 hj0,
      mulEqAdd_21 v (bne 3) hAlgebraMapNeZero, hlo] at he
    omega
  · have he := congrArg primrecSucc hlast
    rw [hMaxEqBy_5, hPrimrecSuccEqZero_11, subIdentity_171 v (bne 1) (bne 3)] at he
    omega

theorem mvPolynomialMatrix.primrecSuccEqMax (E : mvPolynomialMatrix D w v δ t u) (τ : Perm (Fin 4)) {b : Fin 4 → F} (hb : b = u ∘ τ)
    {L Θ : Γ} (h01Impl : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (hS : w (b 0 + b 1) < maxCoordinateValuation w b) (hsum : w (b 2 + b 3) = w (b 0 + b 1))
    (hH : SubDegLowFlagData D w δ b Θ) (hHImpl : SubDegLowFlagData D w δ (existsFrameFlat b) Θ) (hΘ : Θ ≠ 0) (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0)
    (hL : w (lam D b) = L) (hL' : w (lam D (existsFrameFlat b)) = L) (hL0Impl : L ≠ 0) (hIcoMembership_2 : primrecSucc L = 0) :
    primrecSucc (w (b 1 / b 3)) = 0 ∧ 0 ≤ primrecSucc (maxInProof D w δ b) ∧
    (8 ∣ primrecSucc (w (b 0 / b 1)) → 0 ≤ primrecSucc (w (b 0 / b 1 * tA D b ^ 8)) ∧
      0 ≤ primrecSucc (w (b 0 / b 1 * mvPolynomialInProof_56 D δ b ^ 8))) ∧
    (w (b 0) < w (b 1) → w (b 2) = w (b 3)) ∧
    (w (b 2) = w (b 3) → 0 ≤ primrecSucc (finCasesExacts D w b)) ∧
    (primrecSucc (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (maxInProof D w δ b ≠ 0 → primrecSucc (maxInProof D w δ b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        maxInProof D w δ b = w (b 0 * b 1 * (tA D b * mvPolynomialInProof_56 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        finCasesExacts D w b = w (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (finCasesExacts D w b ≠ 0 → primrecSucc (finCasesExacts D w b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        finCasesExacts D w b = w (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2))) := by
  have mvPolynomialBound_3 : ∀ i, b i ∈ AnalyticOnNhdMapsToCondition_4 D δ u := matrixMemPre hb
  have bne : ∀ i, b i ≠ 0 := fun i => (E.rangeLeStar hb i).1
  have singleEqProdIdentity : ∀ i, subringInProof_7 w v (b i) := fun i => E.subringInProof_394 (mvPolynomialBound_3 i)
  have hA : primrecSucc (v (b 1)) = primrecSucc (v (b 3)) := by
    rcases inlLeAntisymmEq h01Impl h23 with h | h
    · have hb' : existsFrameFlat b = u ∘ ⇑(τ * isAdicCompleteIdeal_2) := by rw [hb, mulIdentity_1034]
      have hn : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by rw [equivIdentity_13, leAntisymmUnfoldEq_2]
      have h' := E.primrecSuccIdentity_215 (τ * isAdicCompleteIdeal_2) hb' (L := L)  (Θ := Θ) h23 (by rw [hn]; exact h.symm) hHImpl hΘ
        hPrimrecSuccEqZero_11 hL' hIcoMembership_2 hL0Impl
      exact h'.symm
    · exact E.primrecSuccIdentity_215 τ hb h01Impl h.symm hH hΘ hPrimrecSuccEqZero_11 hL hIcoMembership_2 hL0Impl
  have hH1NeZero : primrecSucc (v (b 1)) = primrecSucc (maxCoordinateValuation v u) := by
    rcases inlLeAntisymmEq h01Impl h23 with h | h
    · exact E.primrecSuccIdentity_31 hb (j := 1) (fun i => h ▸ unfoldLeSupLe w b i)
    · rw [hA]; exact E.primrecSuccIdentity_31 hb (j := 3) (fun i => h ▸ unfoldLeSupLe w b i)
  have valuationIdentity_252 : primrecSucc (v (b 3)) = primrecSucc (maxCoordinateValuation v u) := by rw [← hA]; exact hH1NeZero
  have h10Impl : primrecSucc (v (b 1)) ≤ primrecSucc (v (b 0)) := E.primrecSuccBound_2 (mvPolynomialBound_3 0) (mvPolynomialBound_3 1) (bne 0) (bne 1) h01Impl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = primrecSucc (v (b 0)) - primrecSucc (maxCoordinateValuation v u) :=
    ⟨(primrecSucc (v (b 0)) - primrecSucc (maxCoordinateValuation v u)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hPowEqPowLtPowLeft : m = 0 ∨ 7 ≤ m := by have := (E.rangeLeStar hb 0).2.2; omega
  have hom : primrecSucc (v (b 0 / b 1)) = m := by rw [subIdentity_171 v (bne 0) (bne 1), hH1NeZero, hm]
  have hwmImpl : primrecSucc (w (b 0 / b 1)) = m := by
    have : primrecSucc (w (b 0 / b 1)) = primrecSucc (v (b 0 / b 1)) := (singleEqProdIdentity 0).evalLePow (singleEqProdIdentity 1)
    rw [this, hom]
  have hvm : v (b 0 / b 1) = v t ^ m := by
    rw [primrecSuccIdentity_194 E.submoduleZMod_9 E.wittVector_6 (div_ne_zero (bne 0) (bne 1)), hom, zpow_natCast]
  have hBne : v (b 1 / b 3) = 1 := by
    rw [primrecSuccIdentity_194 E.submoduleZMod_9 E.wittVector_6 (div_ne_zero (bne 1) (bne 3)), subIdentity_171 v (bne 1) (bne 3), hA, sub_self,
      zpow_zero]
  have periodPair_4 : subringInProof_7 w v (lam D b) := by rw [hb]; exact E.subringInProof_394 (subringIdentityMembership_7 (τ 1) (τ 3))
  have hAlgebraMapNeZero : lam D b ≠ 0 := by intro h0; rw [h0, map_zero] at hL; exact hL0Impl hL.symm
  have hvl : v (lam D b) = 1 := by
    rw [primrecSuccIdentity_194 E.submoduleZMod_9 E.wittVector_6 hAlgebraMapNeZero, ← show primrecSucc (w (lam D b)) = primrecSucc (v (lam D b)) from periodPair_4, hL, hIcoMembership_2,
      zpow_zero]
  obtain ⟨hMatrixLoc_4, hMatrixLoc, hMatrixLoc_2, hMatrixLoc_3, A0Impl, matrixInProof_19⟩ := mvPolynomialPointSubmodule E.loc b bne m hvm hBne hvl
  have hSubringEqBy_23 : subringInProof_7 w v (tA D b) := by
    rw [hb]; exact (E.subringInProof_394 (subringIdentityMembership_7 (τ 0) (τ 1))).evalLePow (E.subringInProof_394 (subringIdentityMembership_7 (τ 1) (τ 3)))
  have hSubringIdentity_54 : subringInProof_7 w v (mvPolynomialInProof_56 D δ b) := by rw [hb]; exact E.subringInProof_394 (mvPolynomialMembership_57 τ)
  have hSubringEqBy_8 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → subringInProof_7 w v (adjoinEqA D b c) := by
    intro c hc; rw [hb]; exact E.subringInProof_394 (gMembershipMem_2 τ hc)
  have hSubringEqBy_12 : ∀ c : F, (c = 0 ∨ c = 1 ∨ c = 1 / 7 ∨ c = 1 / 8) → subringInProof_7 w v (pointSubmodule_2 D δ b c) := by
    intro c hc; rw [hb]; exact E.subringInProof_394 (pointSubmoduleMembership τ hc)
  have hMvPolynomialIdentity_29 : v (1 / 7 : F) = 1 := by
    rw [map_div₀, map_one, show (7 : F) = ((7 : ℕ) : F) by norm_num, E.valuationLeOne (by norm_num), div_one]
  have hv1 : v (1 : F) ≤ 1 := le_of_eq (map_one v)
  have hv0Impl : v (0 : F) ≤ 1 := by rw [map_zero]; exact zero_le'
  have hlt : 0 < m → w (b 0) < w (b 1) := fun h =>
    E.finitePlaceEqFinrank (mvPolynomialBound_3 0) (mvPolynomialBound_3 1) (bne 0) (bne 1) (by omega)
  have hByIdentity_356 : m = 7 → v (adjoinEqA D b (1 / 7)) ≤ (v t)⁻¹ := by
    intro h7; have := matrixInProof_19 (by omega); subst h7; simpa [one_div] using this
  have hByIdentity_722 : m = 8 → v (adjoinEqA D b (1 / 8)) ≤ (v t)⁻¹ := by
    intro h8Impl; have := matrixInProof_19 (by omega); subst h8Impl; simpa [one_div] using this
  have hValuationDistinct_41 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 E.loc.t0
  have hπ : (v t)⁻¹ ≤ (v t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (aIdentity hValuationDistinct_41) (aIdentity (pow_ne_zero 2 hValuationDistinct_41))]
    calc v t ^ 2 = v t * v t := sq _
      _ ≤ v t * 1 := mul_le_mul' le_rfl E.loc.lt.le
      _ = v t := mul_one _
  have hWithZeroIdentity_3 : v t ^ (-1 : ℤ) < v t ^ (-2 : ℤ) :=
    zpow_lt_zpow_right_of_lt_one₀ (aIdentity hValuationDistinct_41) E.loc.lt (by norm_num)
  have hPowEqOneLePow_6 : v (1 / 8 : F) = 1 := by
    rw [map_div₀, map_one, show (8 : F) = ((8 : ℕ) : F) by norm_num, E.valuationLeOne (by norm_num), div_one]
  have hValuationDistinct_23 : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (bne i)
  have hSubringEqInjectivePolynomial : subringInProof_7 w v (56 : F) := by simpa using E.injectivePolynomial 56
  have hSubringEqInjectivePolynomial_2 : subringInProof_7 w v (28 : F) := by simpa using E.injectivePolynomial 28
  have hPrimrecSuccIdentity_44 : primrecSucc (v (56 : F)) = 0 := by
    rw [show (56 : F) = ((56 : ℕ) : F) by norm_num, E.valuationLeOne (by norm_num), normRightCongrRight]
  have hPowEqPowLePowRight_77 : primrecSucc (v (28 : F)) = 0 := by
    rw [show (28 : F) = ((28 : ℕ) : F) by norm_num, E.valuationLeOne (by norm_num), normRightCongrRight]
  have Ha : primrecSucc (w (b 1 / b 3)) = 0 := by
    rw [show primrecSucc (w (b 1 / b 3)) = primrecSucc (v (b 1 / b 3)) from (singleEqProdIdentity 1).evalLePow (singleEqProdIdentity 3),
      subIdentity_171 v (bne 1) (bne 3), hA, sub_self]
  have hBne_7 : w (b 0) < w (b 1) → maxCoordinateValuation w b = w (b 3) ∧ w (b 2) = w (b 3) := by
    intro h
    have e1 : w (b 0 + b 1) = w (b 1) := Valuation.map_add_eq_of_lt_right w h
    have hn : maxCoordinateValuation w b = w (b 3) := by
      rcases inlLeAntisymmEq h01Impl h23 with h' | h'
      · rw [e1, h'] at hS; exact absurd hS (lt_irrefl _)
      · exact h'
    refine ⟨hn, ?_⟩
    by_contra hNeInProof
    have h2 : w (b 2) < w (b 3) := lt_of_le_of_ne h23 hNeInProof
    have e2 : w (b 2 + b 3) = w (b 3) := Valuation.map_add_eq_of_lt_right w h2
    rw [e2, e1] at hsum
    rw [e1, hn, hsum] at hS
    exact lt_irrefl _ hS
  have hPrimrecSuccEqBy_8 : 0 ≤ primrecSucc (maxInProof D w δ b) := by
    obtain ⟨j, hj, hVAddEqBy_3⟩ : ∃ j, maxCoordinateValuation w b = w (b j) ∧ primrecSucc (v (b j)) = primrecSucc (maxCoordinateValuation v u) := by
      rcases inlLeAntisymmEq h01Impl h23 with h | h
      · exact ⟨1, h, hH1NeZero⟩
      · exact ⟨3, h, valuationIdentity_252⟩
    have key : ∀ c : F, (c = 0 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ primrecSucc (w (b 0 * b 1 * pointSubmodule_2 D δ b c ^ 4) / maxCoordinateValuation w b ^ 2) := by
      intro c hc hcmImpl
      rw [hj, ← map_pow, ← map_div₀]
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv0Impl; exact hMvPolynomialIdentity_29.le
      have inrInl : subringInProof_7 w v (pointSubmodule_2 D δ b c) := hSubringEqBy_12 c (by rcases hc with rfl | rfl <;> simp)
      apply E.primrecSuccNonneg_5 ((((singleEqProdIdentity 0).mul (singleEqProdIdentity 1)).mul (inrInl.pow 4)).evalLePow ((singleEqProdIdentity j).pow 2))
      intro hx
      have hy0 : pointSubmodule_2 D δ b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [subIdentity_171 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0))
        (pow_ne_zero _ (bne j)), mulEqAdd_21 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hy0),
        mulEqAdd_21 v (bne 0) (bne 1), powEqS, powEqS, hVAddEqBy_3, hH1NeZero]
      rcases hPowEqPowLtPowLeft with h0 | h7
      · have := E.primrecSuccNonneg_69 ((A0Impl h0).2.2 c hvc).2 hy0
        push_cast; omega
      · by_cases hMIdentity_4 : m = 7
        · have hc7 := hcmImpl (by omega); subst hc7
          have h2 : v (pointSubmodule_2 D δ b (1 / 7)) ≤ (v t)⁻¹ :=
            (hMatrixLoc_3 (1 / 7) hMvPolynomialIdentity_29.le).trans (max_le (hByIdentity_356 hMIdentity_4) le_rfl)
          have := E.primrecSuccBound_22 h2 hy0
          push_cast; omega
        · have h2 : v (pointSubmodule_2 D δ b c) ≤ (v t ^ 2)⁻¹ := (hMatrixLoc_3 c hvc).trans (max_le (hMatrixLoc_2 c hvc) hπ)
          have := E.primrecSuccBound_24 h2 hy0
          push_cast; omega
    unfold maxInProof
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have Hc : 8 ∣ primrecSucc (w (b 0 / b 1)) → 0 ≤ primrecSucc (w (b 0 / b 1 * tA D b ^ 8)) ∧
      0 ≤ primrecSucc (w (b 0 / b 1 * mvPolynomialInProof_56 D δ b ^ 8)) := by
    intro h8Impl
    rw [hwmImpl] at h8Impl
    have hMaxEqPowLePowLeft : m = 0 ∨ 8 ≤ m := by omega
    constructor
    · apply E.primrecSuccNonneg_5 (((singleEqProdIdentity 0).evalLePow (singleEqProdIdentity 1)).mul (hSubringEqBy_23.pow 8))
      intro hx
      have h0 : tA D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [mulEqAdd_21 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), powEqS, hom]
      rcases hMaxEqPowLePowLeft with h | h
      · have := E.primrecSuccNonneg_69 (A0Impl h).1 h0; push_cast; omega
      · have := E.primrecSuccBound_22 hMatrixLoc_4 h0; push_cast; omega
    · apply E.primrecSuccNonneg_5 (((singleEqProdIdentity 0).evalLePow (singleEqProdIdentity 1)).mul (hSubringIdentity_54.pow 8))
      intro hx
      have h0 : mvPolynomialInProof_56 D δ b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      rw [mulEqAdd_21 v (div_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ h0), powEqS, hom]
      rcases hMaxEqPowLePowLeft with h | h
      · have := E.primrecSuccNonneg_69 (A0Impl h).2.1 h0; push_cast; omega
      · have := E.primrecSuccBound_22 hMatrixLoc h0; push_cast; omega
  have PowLePowRightOneLeTwoCondition : w (b 2) = w (b 3) → 0 ≤ primrecSucc (finCasesExacts D w b) := by
    intro hAddEqLinearCombination_3
    have h2n : primrecSucc (v (b 2)) = primrecSucc (maxCoordinateValuation v u) := by
      have := congrArg primrecSucc hAddEqLinearCombination_3
      rw [show primrecSucc (w (b 2)) = primrecSucc (v (b 2)) from singleEqProdIdentity 2,
        show primrecSucc (w (b 3)) = primrecSucc (v (b 3)) from singleEqProdIdentity 3] at this
      omega
    have key : ∀ c : F, (c = 1 ∨ c = 1 / 7) → (0 < m → c = 1 / 7) →
        0 ≤ primrecSucc (w (b 0 * b 1 * b 3 * adjoinEqA D b c ^ 4 / b 2 ^ 3)) := by
      intro c hc hcmImpl
      have hvc : v c ≤ 1 := by rcases hc with rfl | rfl; exact hv1; exact hMvPolynomialIdentity_29.le
      have inrInl : subringInProof_7 w v (adjoinEqA D b c) := hSubringEqBy_8 c (by rcases hc with rfl | rfl <;> simp)
      apply E.primrecSuccNonneg_5 (((((singleEqProdIdentity 0).mul (singleEqProdIdentity 1)).mul (singleEqProdIdentity 3)).mul (inrInl.pow 4)).evalLePow ((singleEqProdIdentity 2).pow 3))
      intro hx
      have hz0Impl : adjoinEqA D b c ≠ 0 := by intro h0; apply hx; rw [h0]; ring
      have hP0NeP1 := mul_ne_zero (bne 0) (bne 1)
      have hMulNeZeroIdentity := mul_ne_zero hP0NeP1 (bne 3)
      rw [subIdentity_171 v (mul_ne_zero hMulNeZeroIdentity (pow_ne_zero _ hz0Impl)) (pow_ne_zero _ (bne 2)),
        mulEqAdd_21 v hMulNeZeroIdentity (pow_ne_zero _ hz0Impl), mulEqAdd_21 v hP0NeP1 (bne 3), mulEqAdd_21 v (bne 0) (bne 1),
        powEqS, powEqS, hH1NeZero, valuationIdentity_252, h2n]
      rcases hPowEqPowLtPowLeft with h0 | h7
      · have := E.primrecSuccNonneg_69 ((A0Impl h0).2.2 c hvc).1 hz0Impl
        push_cast; omega
      · by_cases hMIdentity_4 : m = 7
        · have hc7 := hcmImpl (by omega); subst hc7
          have := E.primrecSuccBound_22 (hByIdentity_356 hMIdentity_4) hz0Impl
          push_cast; omega
        · have := E.primrecSuccBound_24 (hMatrixLoc_2 c hvc) hz0Impl
          push_cast; omega
    unfold finCasesExacts
    split_ifs with hc
    · exact key _ (Or.inr rfl) (fun _ => rfl)
    · exact key _ (Or.inl rfl) (fun h => absurd (hlt h) hc)
  have HdImpl : primrecSucc (w (b 0 / b 1)) ≠ 0 → w (b 0) < w (b 1) ∧
      (maxInProof D w δ b ≠ 0 → primrecSucc (maxInProof D w δ b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        maxInProof D w δ b = w (b 0 * b 1 * (tA D b * mvPolynomialInProof_56 D δ b / 4) ^ 4 / b 3 ^ 2) ∧
        finCasesExacts D w b = w (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
      (finCasesExacts D w b ≠ 0 → primrecSucc (finCasesExacts D w b) = 0 → primrecSucc (w (b 0 / b 1)) = 8 ∧
        finCasesExacts D w b = w (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) := by
    intro hne0
    rw [hwmImpl] at hne0 ⊢
    have mpos : 0 < m := by omega
    have hMposIdentity := hlt mpos
    obtain ⟨hn3, hAddEqLinearCombination_3⟩ := hBne_7 hMposIdentity
    have h2n : primrecSucc (v (b 2)) = primrecSucc (maxCoordinateValuation v u) := by
      have := congrArg primrecSucc hAddEqLinearCombination_3
      rw [show primrecSucc (w (b 2)) = primrecSucc (v (b 2)) from singleEqProdIdentity 2,
        show primrecSucc (w (b 3)) = primrecSucc (v (b 3)) from singleEqProdIdentity 3] at this
      omega
    have eyImpl : maxInProof D w δ b = w (b 0 * b 1 * pointSubmodule_2 D δ b (1 / 7) ^ 4 / b 3 ^ 2) := by
      unfold maxInProof; rw [if_pos hMposIdentity, hn3, ← map_pow, ← map_div₀]
    have ez : finCasesExacts D w b = w (b 0 * b 1 * b 3 * adjoinEqA D b (1 / 7) ^ 4 / b 2 ^ 3) := by
      unfold finCasesExacts; rw [if_pos hMposIdentity]
    have hUnfoldIdentity_29 : adjoinEqA D b (1 / 7) = adjoinEqA D b (1 / 8) + tA D b ^ 2 / 56 := by unfold adjoinEqA; ring
    have hPointSubmoduleIdentity_4 : pointSubmodule_2 D δ b (1 / 7) = pointSubmodule_2 D δ b (1 / 8) + tA D b * mvPolynomialInProof_56 D δ b / 28 := by
      unfold pointSubmodule_2; ring
    have hBne_4 := hSubringEqBy_8 (1 / 7) (by simp)
    have hBne_2 := hSubringEqBy_8 (1 / 8) (by simp)
    have hBne_6 := hSubringEqBy_12 (1 / 7) (by simp)
    have hBne_3 := hSubringEqBy_12 (1 / 8) (by simp)
    have hSubringIdentity_51 : subringInProof_7 w v (tA D b ^ 2 / 56) := (hSubringEqBy_23.pow 2).evalLePow hSubringEqInjectivePolynomial
    have hSubringIdentity_44 : subringInProof_7 w v (tA D b * mvPolynomialInProof_56 D δ b / 28) := (hSubringEqBy_23.mul hSubringIdentity_54).evalLePow hSubringEqInjectivePolynomial_2
    have dom : ∀ x : F, v x ≤ (v t)⁻¹ → ∀ y : F, y ≠ 0 → primrecSucc (v y) = -2 → v x < v y := by
      intro x hx y hy hyo
      rw [primrecSuccIdentity_194 E.submoduleZMod_9 E.wittVector_6 hy, hyo]
      exact lt_of_le_of_lt (by rwa [zpow_neg_one]) hWithZeroIdentity_3
    have hPrimrecSuccIdentity_64 : m = 8 → tA D b ≠ 0 → primrecSucc (v (tA D b)) = -1 →
        finCasesExacts D w b = w (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2) := by
      intro h8Impl ht0Impl hto
      have hy : tA D b ^ 2 / 56 ≠ 0 := div_ne_zero (pow_ne_zero _ ht0Impl) (by norm_num)
      have hyo : primrecSucc (v (tA D b ^ 2 / 56)) = -2 := by
        rw [subIdentity_171 v (pow_ne_zero _ ht0Impl) (by norm_num), powEqS, hto, hPrimrecSuccIdentity_44]; norm_num
      have hW : w (adjoinEqA D b (1 / 7)) = w (tA D b ^ 2 / 56) := by
        rw [hUnfoldIdentity_29]
        exact E.isSchemeTheoreticallyDominantSpec hBne_2 hSubringIdentity_51 (by rw [← hUnfoldIdentity_29]; exact hBne_4) (dom _ (hByIdentity_722 h8Impl) _ hy hyo)
      have e1 : b 0 * b 1 * b 3 * adjoinEqA D b (1 / 7) ^ 4 / b 2 ^ 3 =
          b 0 * b 1 / b 3 ^ 2 * (b 3 / b 2) ^ 3 * adjoinEqA D b (1 / 7) ^ 4 := by
        have := bne 2; have := bne 3; field_simp
      have e2 : b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (tA D b ^ 2 / 56 * 7) ^ 4 := by ring
      have h32 : w (b 3 / b 2) = 1 := by rw [map_div₀, hAddEqLinearCombination_3, div_self (hValuationDistinct_23 3)]
      rw [ez, e1, e2]
      simp only [map_mul, map_pow]
      rw [hW, h32, E.valuationMapAddEqOfLtLeftEq]
      simp only [one_pow, mul_one]
    refine ⟨hMposIdentity, ?_, ?_⟩
    · intro hy0 hyo
      have hPointSubmoduleDistinct : pointSubmodule_2 D δ b (1 / 7) ≠ 0 := by intro h0; apply hy0; rw [eyImpl, h0]; simp
      have hDerivEqMul : (m : ℤ) + 4 * primrecSucc (v (pointSubmodule_2 D δ b (1 / 7))) = 0 := by
        rw [eyImpl, show primrecSucc (w (b 0 * b 1 * pointSubmodule_2 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) =
          primrecSucc (v (b 0 * b 1 * pointSubmodule_2 D δ b (1 / 7) ^ 4 / b 3 ^ 2)) from
          (((singleEqProdIdentity 0).mul (singleEqProdIdentity 1)).mul (hBne_6.pow 4)).evalLePow ((singleEqProdIdentity 3).pow 2)] at hyo
        rw [subIdentity_171 v (mul_ne_zero (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hPointSubmoduleDistinct))
          (pow_ne_zero _ (bne 3)), mulEqAdd_21 v (mul_ne_zero (bne 0) (bne 1)) (pow_ne_zero _ hPointSubmoduleDistinct),
          mulEqAdd_21 v (bne 0) (bne 1), powEqS, powEqS, hH1NeZero, valuationIdentity_252] at hyo
        push_cast at hyo; omega
      have hy2 := E.primrecSuccBound_24 ((hMatrixLoc_3 _ hMvPolynomialIdentity_29.le).trans (max_le (hMatrixLoc_2 _ hMvPolynomialIdentity_29.le) hπ)) hPointSubmoduleDistinct
      have hPowEqOneLePow_15 : m = 7 → -1 ≤ primrecSucc (v (pointSubmodule_2 D δ b (1 / 7))) := fun h7 =>
        E.primrecSuccBound_22 ((hMatrixLoc_3 _ hMvPolynomialIdentity_29.le).trans (max_le (hByIdentity_356 h7) le_rfl)) hPointSubmoduleDistinct
      have hMaxEqPowLePowLeft : m = 8 := by
        by_cases h7 : m = 7
        · have := hPowEqOneLePow_15 h7; omega
        · omega
      have hPrimrecSuccIdentity_60 : primrecSucc (v (pointSubmodule_2 D δ b (1 / 7))) = -2 := by omega
      have hAlgebraMapEqMapPow : v (pointSubmodule_2 D δ b (1 / 8)) ≤ (v t)⁻¹ :=
        (hMatrixLoc_3 _ hPowEqOneLePow_6.le).trans (max_le (hByIdentity_722 hMaxEqPowLePowLeft) le_rfl)
      have hPointSubmoduleEqPow : v (pointSubmodule_2 D δ b (1 / 7)) = v t ^ (-2 : ℤ) := by
        rw [primrecSuccIdentity_194 E.submoduleZMod_9 E.wittVector_6 hPointSubmoduleDistinct, hPrimrecSuccIdentity_60]
      have hValuationIdentity_22 : v (pointSubmodule_2 D δ b (1 / 8)) < v (pointSubmodule_2 D δ b (1 / 7)) := by
        rw [hPointSubmoduleEqPow]; exact lt_of_le_of_lt (by rwa [zpow_neg_one]) hWithZeroIdentity_3
      have htjImpl : v (tA D b * mvPolynomialInProof_56 D δ b / 28) = v (pointSubmodule_2 D δ b (1 / 7)) := by
        have : tA D b * mvPolynomialInProof_56 D δ b / 28 = pointSubmodule_2 D δ b (1 / 7) - pointSubmodule_2 D δ b (1 / 8) := by
          rw [hPointSubmoduleIdentity_4]; ring
        rw [this, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right v hValuationIdentity_22]
      have htj0 : tA D b * mvPolynomialInProof_56 D δ b / 28 ≠ 0 := by
        intro h0; rw [h0, map_zero] at htjImpl; exact hPointSubmoduleDistinct ((Valuation.zero_iff v).1 htjImpl.symm)
      have ht0Impl : tA D b ≠ 0 := by intro h0; apply htj0; rw [h0]; ring
      have hj0 : mvPolynomialInProof_56 D δ b ≠ 0 := by intro h0; apply htj0; rw [h0]; ring
      have hPrimrecSuccIdentity_48 : primrecSucc (v (tA D b)) + primrecSucc (v (mvPolynomialInProof_56 D δ b)) = -2 := by
        have := congrArg primrecSucc htjImpl
        rw [subIdentity_171 v (mul_ne_zero ht0Impl hj0) (by norm_num), mulEqAdd_21 v ht0Impl hj0, hPowEqPowLePowRight_77, hPrimrecSuccIdentity_60] at this
        omega
      have hto := E.primrecSuccBound_22 hMatrixLoc_4 ht0Impl
      have hVAddEqBy_3 := E.primrecSuccBound_22 hMatrixLoc hj0
      have hW : w (pointSubmodule_2 D δ b (1 / 7)) = w (tA D b * mvPolynomialInProof_56 D δ b / 28) := by
        rw [hPointSubmoduleIdentity_4]
        exact E.isSchemeTheoreticallyDominantSpec hBne_3 hSubringIdentity_44 (by rw [← hPointSubmoduleIdentity_4]; exact hBne_6) (by rw [htjImpl]; exact hValuationIdentity_22)
      refine ⟨by omega, ?_, hPrimrecSuccIdentity_64 hMaxEqPowLePowLeft ht0Impl (by omega)⟩
      have e3Impl : b 0 * b 1 * pointSubmodule_2 D δ b (1 / 7) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * pointSubmodule_2 D δ b (1 / 7) ^ 4 := by ring
      have e4 : b 0 * b 1 * (tA D b * mvPolynomialInProof_56 D δ b / 4) ^ 4 / b 3 ^ 2 =
          b 0 * b 1 / b 3 ^ 2 * (tA D b * mvPolynomialInProof_56 D δ b / 28 * 7) ^ 4 := by ring
      rw [eyImpl, e3Impl, e4]
      simp only [map_mul, map_pow]
      rw [hW, E.valuationMapAddEqOfLtLeftEq]
      simp only [mul_one]
    · intro hz0Impl hzo
      have hLogIdentity_96 : adjoinEqA D b (1 / 7) ≠ 0 := by intro h0; apply hz0Impl; rw [ez, h0]; simp
      have hP0NeP1 := mul_ne_zero (bne 0) (bne 1)
      have hMulNeZeroIdentity := mul_ne_zero hP0NeP1 (bne 3)
      have hDerivEqMul : (m : ℤ) + 4 * primrecSucc (v (adjoinEqA D b (1 / 7))) = 0 := by
        rw [ez, show primrecSucc (w (b 0 * b 1 * b 3 * adjoinEqA D b (1 / 7) ^ 4 / b 2 ^ 3)) =
          primrecSucc (v (b 0 * b 1 * b 3 * adjoinEqA D b (1 / 7) ^ 4 / b 2 ^ 3)) from
          ((((singleEqProdIdentity 0).mul (singleEqProdIdentity 1)).mul (singleEqProdIdentity 3)).mul (hBne_4.pow 4)).evalLePow ((singleEqProdIdentity 2).pow 3)] at hzo
        rw [subIdentity_171 v (mul_ne_zero hMulNeZeroIdentity (pow_ne_zero _ hLogIdentity_96)) (pow_ne_zero _ (bne 2)),
          mulEqAdd_21 v hMulNeZeroIdentity (pow_ne_zero _ hLogIdentity_96), mulEqAdd_21 v hP0NeP1 (bne 3), mulEqAdd_21 v (bne 0) (bne 1),
          powEqS, powEqS, hH1NeZero, valuationIdentity_252, h2n] at hzo
        push_cast at hzo; omega
      have hz2 := E.primrecSuccBound_24 (hMatrixLoc_2 _ hMvPolynomialIdentity_29.le) hLogIdentity_96
      have hKeyIdentity_5 : m = 7 → -1 ≤ primrecSucc (v (adjoinEqA D b (1 / 7))) := fun h7 => E.primrecSuccBound_22 (hByIdentity_356 h7) hLogIdentity_96
      have hMaxEqPowLePowLeft : m = 8 := by
        by_cases h7 : m = 7
        · have := hKeyIdentity_5 h7; omega
        · omega
      have hPrimrecSuccIdentity_31 : primrecSucc (v (adjoinEqA D b (1 / 7))) = -2 := by omega
      have htA : tA D b ≠ 0 ∧ primrecSucc (v (tA D b)) = -1 := by
        by_contra hc
        have hle : v (tA D b ^ 2 / 56) ≤ v t ^ (-1 : ℤ) := by
          rw [E.comapIffValuation_5]
          intro hx
          have ht0Impl : tA D b ≠ 0 := by intro h0; apply hx; rw [h0]; ring
          have := E.primrecSuccBound_22 hMatrixLoc_4 ht0Impl
          have h' : primrecSucc (v (tA D b)) ≠ -1 := fun h => hc ⟨ht0Impl, h⟩
          rw [subIdentity_171 v (pow_ne_zero _ ht0Impl) (by norm_num), powEqS, hPrimrecSuccIdentity_44]
          push_cast; omega
        have hz : v (adjoinEqA D b (1 / 7)) ≤ v t ^ (-1 : ℤ) := by
          rw [hUnfoldIdentity_29]; exact Valuation.map_add_le v (by rw [zpow_neg_one]; exact hByIdentity_722 hMaxEqPowLePowLeft) hle
        have := (E.comapIffValuation_5 _).1 hz hLogIdentity_96
        omega
      exact ⟨by omega, hPrimrecSuccIdentity_64 hMaxEqPowLePowLeft htA.1 htA.2⟩
  exact ⟨Ha, hPrimrecSuccEqBy_8, Hc, fun h => (hBne_7 h).2, PowLePowRightOneLeTwoCondition, HdImpl⟩

end

theorem unfoldLt_9 (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u 0 = if w (u 1) < w (u 0) then u 1 else u 0 := by
  unfold sumIdentityUnfoldEq; split_ifs <;> rfl

theorem unfoldLt_10 (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u 1 = if w (u 1) < w (u 0) then u 0 else u 1 := by
  unfold sumIdentityUnfoldEq; split_ifs <;> rfl

theorem unfoldLt_6 (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u 2 = if w (u 3) < w (u 2) then u 3 else u 2 := by
  unfold sumIdentityUnfoldEq; split_ifs <;> rfl

theorem unfoldLt_8 (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w u 3 = if w (u 3) < w (u 2) then u 2 else u 3 := by
  unfold sumIdentityUnfoldEq; split_ifs <;> rfl

theorem addIdentity_1158 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ τ : Perm (Fin 4),
    sumIdentityUnfoldEq w u = u ∘ ⇑τ ∧ w (sumIdentityUnfoldEq w u 0) ≤ w (sumIdentityUnfoldEq w u 1) ∧ w (sumIdentityUnfoldEq w u 2) ≤ w (sumIdentityUnfoldEq w u 3) ∧
    sumIdentityUnfoldEq w u 0 + sumIdentityUnfoldEq w u 1 = u 0 + u 1 ∧ sumIdentityUnfoldEq w u 2 + sumIdentityUnfoldEq w u 3 = u 2 + u 3 ∧
    (w (sumIdentityUnfoldEq w u 2) = w (sumIdentityUnfoldEq w u 3) ↔ w (u 2) = w (u 3)) := by
  refine ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1), by unfold sumIdentityUnfoldEq; rw [Perm.coe_mul], ?_⟩
  rw [unfoldLt_9, unfoldLt_10, unfoldLt_6, unfoldLt_8]
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    simp only [h1, h2, ↓reduceIte]
  · exact ⟨h1.le, h2.le, add_comm _ _, add_comm _ _, eq_comm⟩
  · exact ⟨h1.le, not_lt.1 h2, add_comm _ _, trivial, trivial⟩
  · exact ⟨not_lt.1 h1, h2.le, trivial, add_comm _ _, eq_comm⟩
  · exact ⟨not_lt.1 h1, not_lt.1 h2, trivial, trivial, trivial⟩

theorem rangeEqIdeal : PrimrecSuccMaxCondition := by
  unfold PrimrecSuccMaxCondition Arithmetic.FourTermFunctionFields.LieRingLieAlgebraCondition submonoidEnd_2
  intro K F _ _ _ _ _ D u hu S L Θ hN isIntegralInProof_181 d q hE
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hL0Impl, hIcoMembership_2, hFrameIdentity_4, hPrimrecSuccEqZero_11, -, -, hOne⟩ := hN
  obtain ⟨hlam, hS, hH, hHImpl⟩ := hOne d
  obtain ⟨v, mvPolynomialInProof_37, ⟨t, ht⟩, rationalInProof_3, hPowEqMapPow_4, hvT⟩ := hE
  have valuationMapAddEqOfLtLeftEq : S.w d 7 = 1 := by
    have hAlgebraMapIdentity_154 : (7 : F) = algebraMap K F 7 := (map_ofNat (algebraMap K F) 7).symm
    have hPowEqLeTrans_26 : (7 : F) ≠ 0 := by norm_num
    have hw0 : S.finsuppStrictBound 7 = 1 := by
      have h2 : S.finsuppStrictBound 2 < 1 := S.small
      have h8Impl : S.finsuppStrictBound 8 < 1 := by
        rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
        exact pow_lt_one₀ zero_le' h2 (by norm_num)
      rw [show (7 : F) = 8 - 1 by norm_num,
        Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
    apply aEqB_161 ((Valuation.ne_zero_iff _).2 hPowEqLeTrans_26) one_ne_zero
    · rw [S.size, hw0, valueEqZero_15]
    · rw [hAlgebraMapIdentity_154, S.const d, normRightCongrRight]
  have E : mvPolynomialMatrix D (S.w d) v (S.δ d) t u :=
    { loc := locInProof_21 mvPolynomialInProof_37 ht rationalInProof_3 (fun g => (hPowEqMapPow_4 g).1)
      submoduleZMod_9 := mvPolynomialInProof_37.1
      wittVector_6 := ht
      tr := hvT
      analyticAtEqDet := S.const d
      comapIffValuation_3 := mvPolynomialInProof_37.2
      valuationMapAddEqOfLtLeftEq := valuationMapAddEqOfLtLeftEq
      ne := hu.ne
      off := hu.off
      polynomialInProof := fun i => by have := isIntegralInProof_181 v mvPolynomialInProof_37 ⟨t, ht⟩ i; exact this }
  obtain ⟨τ, hB, h01Impl, h23, hSubNeSubNeZero, hAddEqValuation_3, -⟩ := addIdentity_1158 (S.w d) u
  have hPowIdentity_10 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hnB : maxCoordinateValuation (S.w d) (sumIdentityUnfoldEq (S.w d) u) = maxCoordinateValuation (S.w d) u := by rw [hB, leAntisymmUnfoldEq_2]
  have hnA : maxCoordinateValuation (S.w d) (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) = maxCoordinateValuation (S.w d) u := by
    rw [equivIdentity_13, leAntisymmUnfoldEq_2, hnB]
  have hsB : S.w d (sumIdentityUnfoldEq (S.w d) u 2 + sumIdentityUnfoldEq (S.w d) u 3) =
      S.w d (sumIdentityUnfoldEq (S.w d) u 0 + sumIdentityUnfoldEq (S.w d) u 1) := by
    rw [hSubNeSubNeZero, hAddEqValuation_3, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hPowIdentity_10, Valuation.map_neg]
  have hSB : S.w d (sumIdentityUnfoldEq (S.w d) u 0 + sumIdentityUnfoldEq (S.w d) u 1) < maxCoordinateValuation (S.w d) (sumIdentityUnfoldEq (S.w d) u) := by
    rw [hSubNeSubNeZero, hnB]; exact hS
  have hlAImpl : S.w d (lam D (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u))) = L := by
    have hNeInProof : sumIdentityUnfoldEq (S.w d) u 1 / sumIdentityUnfoldEq (S.w d) u 3 ≠ 0 := by
      rw [hB]; exact div_ne_zero (hu.ne _) (hu.ne _)
    have : lam D (existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)) = -lam D (sumIdentityUnfoldEq (S.w d) u) := by
      show subringIdentity D (sumIdentityUnfoldEq (S.w d) u 3 / sumIdentityUnfoldEq (S.w d) u 1) = -subringIdentity D (sumIdentityUnfoldEq (S.w d) u 1 / sumIdentityUnfoldEq (S.w d) u 3)
      rw [← inv_div, subringIdentityIdentity_32 hNeInProof]
    rw [this, Valuation.map_neg, hlam]
  have hA' : existsFrameFlat (sumIdentityUnfoldEq (S.w d) u) = u ∘ ⇑(τ * isAdicCompleteIdeal_2) := by rw [hB, mulIdentity_1034]
  have BaseVarArithmeticActionCondition := E.primrecSuccEqMax τ hB h01Impl h23 hSB hsB hH hHImpl hFrameIdentity_4 hPrimrecSuccEqZero_11 hlam hlAImpl hL0Impl hIcoMembership_2
  have StarCastGtCondition := E.primrecSuccEqMax (τ * isAdicCompleteIdeal_2) hA' h23 h01Impl
    (by rw [hnA]; exact hsB.trans_lt (by rw [hSubNeSubNeZero]; exact hS))
    hsB.symm hHImpl (by rw [aIdentity_28]; exact hH) hFrameIdentity_4 hPrimrecSuccEqZero_11 hlAImpl
    (by rw [aIdentity_28]; exact hlam) hL0Impl hIcoMembership_2
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · obtain ⟨IsAlgebraicCondition_2, SingleSubAddCancelCondition, unpairPair, -, -, mvPowerSeries⟩ := BaseVarArithmeticActionCondition
    exact ⟨IsAlgebraicCondition_2, SingleSubAddCancelCondition, unpairPair, fun hm h1 h2 => ⟨((mvPowerSeries hm).2.1 h1 h2).1, ((mvPowerSeries hm).2.1 h1 h2).2.1⟩⟩
  · obtain ⟨IsAlgebraicCondition_2, SingleSubAddCancelCondition, unpairPair, -, -, mvPowerSeries⟩ := StarCastGtCondition
    exact ⟨IsAlgebraicCondition_2, SingleSubAddCancelCondition, unpairPair, fun hm h1 h2 => ⟨((mvPowerSeries hm).2.1 h1 h2).1, ((mvPowerSeries hm).2.1 h1 h2).2.1⟩⟩

end bneInProof

theorem bneInProof : PrimrecSuccMaxCondition := by
  exact bneInProof.rangeEqIdeal

end Arithmetic.FourTermFunctionFields
