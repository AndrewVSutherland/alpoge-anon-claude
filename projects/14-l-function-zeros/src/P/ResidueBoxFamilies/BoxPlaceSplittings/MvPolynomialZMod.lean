module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ZModIdentity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

section Char
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem mulDvdAdd_2 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (wi : ℤ)
    (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    ((a : ℤ) * q (e.up π)) ∣ (a : ℤ) * (((e.ex a wi X' (e.up π)).val : ℤ) + wi * ((e.ex a wi X' (e.lo π)).val : ℤ)) +
      ((e.ex a wi X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ) := by
  have hX : (e.ex a wi X' (e.lo π)).val = e.boxInProof_2 a X' π := by
    rw [mulEqComap, ZMod.val_natCast_of_lt (zModValLtLt e ha X' π)]
  have hY : ((e.ex a wi X' (e.up π)).val : ZMod (q (e.up π))) = ((e.boxInProof_8 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
    rw [expIdentity_8, ZMod.natCast_val, ZMod.cast_id]
  have hY' : (q (e.up π) : ℤ) ∣ ((e.ex a wi X' (e.up π)).val : ℤ) - e.boxInProof_8 a wi X' π := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hY.symm
  obtain ⟨k, hk⟩ := hY'
  refine ⟨k, ?_⟩
  rw [hX]
  have hL := Nat.div_add_mod (X' (e.up π)).val a
  unfold InjectiveElimCondition.boxInProof_8 at hk
  unfold InjectiveElimCondition.boxInProof_2 at hk ⊢
  generalize (X' (e.up π)).val / a = u at hk hL
  generalize (X' (e.up π)).val % a = r at hk hL ⊢
  rw [← hL]
  push_cast at hk ⊢
  linear_combination (a : ℤ) * hk

end Char

section valAdd
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem yIdentity_62 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (wi : ℤ)
    (x : Box (e.matrixInProof_10 a q)) (y : Box q)
    (hupImpl : ∀ π, x (e.up π) = (((a : ℤ) * (((y (e.up π)).val : ℤ) + wi * ((y (e.lo π)).val : ℤ)) +
      ((y (e.lo π)).val : ℤ) : ℤ) : ZMod (e.matrixInProof_10 a q (e.up π))))
    (hlo : ∀ π, (x (e.lo π)).val = (y (e.lo π)).val / a)
    (hidImpl : ∀ j, (x (e (Sum.inr j))).val = (y (e (Sum.inr j))).val) : e.ex a wi x = y := by
  obtain ⟨x₀, rfl⟩ := (bijectiveInProof_2 e ha wi).2 y
  congr 1
  have ha1Impl : 0 < a := ha.1
  have hvalImpl : ∀ α, (x α).val = (x₀ α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, j⟩ | j
    · fin_cases j
      · show (x (e.up π)).val = (x₀ (e.up π)).val
        congr 1
        rw [hupImpl π]
        obtain ⟨k, hk⟩ := mulDvdAdd_2 e ha wi x₀ π
        have hN : ((e.matrixInProof_10 a q (e.up π) : ℕ) : ℤ) = (a : ℤ) * q (e.up π) := by rw [matrixEqMul_19]; push_cast; ring
        rw [← ZMod.natCast_zmod_val (x₀ (e.up π)),
          show (((x₀ (e.up π)).val : ℕ) : ZMod (e.matrixInProof_10 a q (e.up π))) =
            ((((x₀ (e.up π)).val : ℕ) : ℤ) : ZMod (e.matrixInProof_10 a q (e.up π))) by simp,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
        exact ⟨-k, by linarith⟩
      · show (x (e.lo π)).val = (x₀ (e.lo π)).val
        rw [hlo π, mulEqComap, ZMod.val_natCast_of_lt (zModValLtLt e ha x₀ π)]
        unfold InjectiveElimCondition.boxInProof_2
        rw [Nat.mul_add_div ha1Impl, Nat.div_eq_of_lt (Nat.mod_lt _ ha1Impl), add_zero]
    · show (x (e (Sum.inr j))).val = (x₀ (e (Sum.inr j))).val
      rw [hidImpl j, inrIdentity_23]
      exact ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_eq (matrixEqInr_2 e a q j))
  funext α
  exact ZMod.val_injective _ (hvalImpl α)

end valAdd

section Sum
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem mulEqAdd_138 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (wi : ℤ)
    (c : Box (e.matrixInProof_10 a q)) (π : Pl) :
    (a : ℤ) * q (e.up π) * e.boxInProof_9 a wi c π = (a : ℤ) * (((e.ex a wi c (e.up π)).val : ℤ) +
      wi * ((e.ex a wi c (e.lo π)).val : ℤ)) + ((e.ex a wi c (e.lo π)).val : ℤ) - ((c (e.up π)).val : ℤ) := by
  unfold InjectiveElimCondition.boxInProof_9
  rw [mul_comm]
  exact Int.ediv_mul_cancel (mulDvdAdd_2 e ha wi c π)

theorem mvPolynomialZMod_4 {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)]
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (hqQ : ∀ α, q α ≤ Q α) (wi : ℤ)
    (b : Box (e.matrixInProof_10 a Q)) (c : Box (e.matrixInProof_10 a q)) (hno : ∀ π, e.boxInProof_2 a b π + e.boxInProof_2 a c π < Q (e.lo π)) :
    e.ex (q := Q) a wi (mvPolynomialInProof_92 e 0 (fun π => (a : ℤ) * q (e.up π) * e.boxInProof_9 a wi c π)
      (mvPolynomialInProof_92 e 1 (artinLSeries_34 e a b c) (zMod_2 b c))) = zMod_2 (e.ex a wi b) (e.ex a wi c) := by
  have ha1Impl : 0 < a := ha.1
  have eqnsInProof_3 : ∀ π, (e.ex (q := Q) a wi b (e.lo π)).val = e.boxInProof_2 a b π := fun π => by
    rw [mulEqComap, ZMod.val_natCast_of_lt (zModValLtLt e fixInProof_2 b π)]
  have hXc : ∀ π, (e.ex (q := q) a wi c (e.lo π)).val = e.boxInProof_2 a c π := fun π => by
    rw [mulEqComap, ZMod.val_natCast_of_lt (zModValLtLt e ha c π)]
  have hZModIdentity_50 : ∀ π, (zMod_2 (e.ex (q := Q) a wi b) (e.ex (q := q) a wi c) (e.lo π)).val =
      e.boxInProof_2 a b π + e.boxInProof_2 a c π := fun π => by
    unfold zMod_2
    rw [ZMod.val_add, ZMod.val_natCast, eqnsInProof_3, hXc, Nat.mod_eq_of_lt ((zModValLtLt e ha c π).trans_le (hqQ _)),
      Nat.mod_eq_of_lt (hno π)]
  apply yIdentity_62 e fixInProof_2 wi
  · intro π
    set N := e.matrixInProof_10 a Q (e.up π) with hXIdentity_2
    have hN : (N : ℤ) = (a : ℤ) * Q (e.up π) := by rw [hXIdentity_2, matrixEqMul_19]; push_cast; ring
    rw [mvPolynomialEqZMod, mvPolynomialEqZMod, if_pos rfl, if_neg (by decide), hZModIdentity_50 π]
    unfold zMod_2
    have hvc : ((c (e.up π)).val : ZMod N) = ((((c (e.up π)).val : ℕ) : ℤ) : ZMod N) := by simp
    rw [← ZMod.natCast_zmod_val (b (e.up π)), hvc,
      show (((b (e.up π)).val : ℕ) : ZMod N) = ((((b (e.up π)).val : ℕ) : ℤ) : ZMod N) by simp,
      ← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt
      ((ZMod.val_lt (e.ex (q := q) a wi c (e.up π))).trans_le (hqQ _))]
    have hc2Impl := mulEqAdd_138 e ha wi c π
    obtain ⟨k₁, hk₁⟩ := mulDvdAdd_2 e fixInProof_2 wi b π
    rw [eqnsInProof_3] at hk₁
    rw [hXc] at hc2Impl
    rw [hc2Impl]
    set SubalgebraMatrixCondition_3 := Q (e.up π)
    set integerInProof_38 := (e.ex (q := Q) a wi b (e.up π)).val
    set valAdd_2 := (e.ex (q := q) a wi c (e.up π)).val
    have hm : (((integerInProof_38 + valAdd_2) % SubalgebraMatrixCondition_3 : ℕ) : ℤ) = (integerInProof_38 : ℤ) + valAdd_2 - SubalgebraMatrixCondition_3 * (((integerInProof_38 + valAdd_2) / SubalgebraMatrixCondition_3 : ℕ) : ℤ) := by
      have := Nat.mod_add_div (integerInProof_38 + valAdd_2) SubalgebraMatrixCondition_3
      push_cast
      linarith [show ((integerInProof_38 + valAdd_2 : ℕ) : ℤ) = ((integerInProof_38 + valAdd_2) % SubalgebraMatrixCondition_3 : ℕ) + SubalgebraMatrixCondition_3 * (((integerInProof_38 + valAdd_2) / SubalgebraMatrixCondition_3 : ℕ) : ℤ) by
        exact_mod_cast this.symm]
    rw [hm]
    refine ⟨k₁ - (((integerInProof_38 + valAdd_2) / SubalgebraMatrixCondition_3 : ℕ) : ℤ), ?_⟩
    push_cast at hk₁ ⊢
    linear_combination hk₁
  · intro π
    have h1 := hno π
    unfold InjectiveElimCondition.boxInProof_2 at h1
    rw [hZModIdentity_50 π, mvPolynomialEqZMod_2, mvPolynomialEqZMod_2, if_neg (by decide), if_pos rfl]
    unfold zMod_2 artinLSeries_34 InjectiveElimCondition.boxInProof_2
    set M := e.matrixInProof_10 a Q (e.lo π) with hMdefImpl
    have hM : Q (e.lo π) = a * M := by
      obtain ⟨m, hm⟩ := fixInProof_2.2 π
      rw [hMdefImpl, matrixIdentity_190, hm, Nat.mul_div_cancel_left _ ha1Impl]
    have hMStrictBound : e.matrixInProof_10 a q (e.lo π) ≤ M := by
      rw [hMdefImpl, matrixIdentity_190, matrixIdentity_190]
      exact Nat.div_le_div_right (hqQ _)
    set powBoundInProof_77 := (b (e.lo π)).val
    set elimInr_13 := (c (e.lo π)).val
    set arithmeticConstantTuple := (b (e.up π)).val % a
    set matrixZModIdentity := (c (e.up π)).val % a
    have hElimInrEqZMod : elimInr_13 < M := (ZMod.val_lt _).trans_le hMStrictBound
    have hsum := Nat.div_add_mod (arithmeticConstantTuple + matrixZModIdentity) a
    have hlt : powBoundInProof_77 + elimInr_13 + (arithmeticConstantTuple + matrixZModIdentity) / a < M := by
      rw [hM] at h1
      by_contra hcon
      push_neg at hcon
      have h2 : a * M ≤ a * (powBoundInProof_77 + elimInr_13 + (arithmeticConstantTuple + matrixZModIdentity) / a) := Nat.mul_le_mul_left _ hcon
      have e1 : a * (powBoundInProof_77 + elimInr_13 + (arithmeticConstantTuple + matrixZModIdentity) / a) + (arithmeticConstantTuple + matrixZModIdentity) % a = a * powBoundInProof_77 + arithmeticConstantTuple + (a * elimInr_13 + matrixZModIdentity) := by
        rw [Nat.mul_add, Nat.mul_add, add_assoc, hsum]
        ring
      omega
    rw [Int.cast_natCast]
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hElimInrEqZMod,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
      Nat.mod_eq_of_lt hlt]
    have hr : a * powBoundInProof_77 + arithmeticConstantTuple + (a * elimInr_13 + matrixZModIdentity) = a * (powBoundInProof_77 + elimInr_13 + (arithmeticConstantTuple + matrixZModIdentity) / a) + (arithmeticConstantTuple + matrixZModIdentity) % a := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hr, Nat.mul_add_div ha1Impl, Nat.div_eq_of_lt (Nat.mod_lt _ ha1Impl), add_zero]
  · intro j
    rw [mvPolynomialEqInr_2, mvPolynomialEqInr_2]
    unfold zMod_2
    rw [inrIdentity_23, inrIdentity_23, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
      ZMod.val_natCast]
    have hb := (ZMod.val_lt (b (e (Sum.inr j)))).trans_eq (matrixEqInr_2 e a Q j)
    have hc := (ZMod.val_lt (c (e (Sum.inr j)))).trans_eq (matrixEqInr_2 e a q j)
    generalize (b (e (Sum.inr j))).val = vb at hb ⊢
    generalize (c (e (Sum.inr j))).val = comapIffValuation_3 at hc ⊢
    rw [matrixEqInr_2 e a Q j, Nat.mod_eq_of_lt (hc.trans_le (hqQ _)), Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (hc.trans_le (hqQ _))]

end Sum

end ArtinLSeries.BoxShearEstimates.BoxStTheory
