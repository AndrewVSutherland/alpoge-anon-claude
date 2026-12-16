import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Isomorphic

namespace ThetaCharacteristics.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace SpanBoundArithmeticActionCondition

theorem addEqMul (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem oneIdentity : ex 0 = 1 := by simp [ex]

theorem valueNeZero (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem mulEqPow (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem mulOneMulRightCancelEq {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, addEqMul, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, mulEqPow, _root_.zpow_mul]
  simp

theorem isAlgebraicInProof_12 (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem symIdentity_8 : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem symIdentity_7 : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem symIdentity (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem symIdentity_3 (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem symIdentity_10 : sym (-a) b = -sym a b := by simp [sym]; ring
theorem symIdentity_4 : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem symEqZero_2 : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem symEqSub : sym (weierstrassPIdentity l) (weierstrassPIdentity l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, weierstrassPIdentity, dotProduct]

omit [Fintype n] in
theorem addIdentity_8 : weierstrassPIdentity (l + l') = weierstrassPIdentity l + weierstrassPIdentity l' := by ext <;> simp [weierstrassPIdentity]

omit [Fintype n] in
theorem symEq (k : ℤ) : weierstrassPIdentity (k • l) = (k : ℝ) • weierstrassPIdentity l := by ext <;> simp [weierstrassPIdentity]

omit [Fintype n] in
theorem valueEqZero_40 : weierstrassPIdentity (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [weierstrassPIdentity]

theorem depEqAlgHom (F : V n → ℂ) : algebraicIndependentEqZero 1 0 F = F := by funext a; simp [algebraicIndependentEqZero, sym, ex]

theorem symEq_3 (z : ℂ) (F : V n → ℂ) : algebraicIndependentEqZero 1 a (z • F) = z • algebraicIndependentEqZero 1 a F := by
  funext a; simp [algebraicIndependentEqZero]; ring

theorem sumIdentity_44 {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    algebraicIndependentEqZero 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, algebraicIndependentEqZero 1 a (F i) := by
  funext a; simp [algebraicIndependentEqZero, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem isRatInProof_2 (l : (n → ℤ) × (n → ℤ)) : IsRat (weierstrassPIdentity l) := ⟨1, l, one_ne_zero, by simp⟩

theorem isRatInProof_9 (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [addIdentity_8, symEq, symEq, ← h₂, ← h₄]
  push_cast
  module

theorem rationalPointSmul (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [symEq, ← h₂, smul_comm]⟩

def up (b : toLexInProof n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem wittVectorIdentity (b : toLexInProof n m) : mvPolynomialEqAeval b = (m : ℝ)⁻¹ • weierstrassPIdentity (up b) := by
  ext <;> simp [mvPolynomialEqAeval, weierstrassPIdentity, up, div_eq_inv_mul]

theorem existsSmulInvSmulCastNeZero (b : toLexInProof n m) : ∃ l, (m : ℝ) • mvPolynomialEqAeval b = weierstrassPIdentity l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, valueEqZero_40]⟩
  · exact ⟨up b, by rw [wittVectorIdentity, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem finiteDimensionalNeIsIntegral_2 (b : toLexInProof n m) : IsRat (mvPolynomialEqAeval b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [wittVectorIdentity]; simp [h, valueEqZero_40]⟩
  · exact (existsSmulInvSmulCastNeZero b).elim fun l hl => ⟨m, l, h, hl⟩

theorem polynomialIdentity [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : toLexInProof n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem infinitePlaceIdentity [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : toLexInProof n m, φ (up c + l) = ∑ c : toLexInProof n m, φ (up c) := by
  obtain ⟨r, hr⟩ := polynomialIdentity (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : toLexInProof n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem isAlgebraicSym {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := symEqSub l l'
  rw [← h₂, ← h₄, symIdentity, symIdentity_3] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have j0Impl : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert isAlgebraicInProof_12 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem supportIdentity [NeZero m] {c : toLexInProof n m} (hc : c ≠ 0) :
    ∑ b : toLexInProof n m, ex (-2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (weierstrassPIdentity l) (weierstrassPIdentity (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [symEqSub]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [symEqSub]; simp [up]⟩
  have k := infinitePlaceIdentity (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • weierstrassPIdentity l) (weierstrassPIdentity (up c))))
    (fun l l' => mulOneMulRightCancelEq (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [addIdentity_8, symEq, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, symIdentity_8, symEqSub]
      push_cast
      ring)) l
  simp only [addIdentity_8, smul_add, symIdentity_8, ofReal_add, mul_add, addEqMul, ← Finset.sum_mul,
    ← wittVectorIdentity] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [symIdentity, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • algebraicIndependentEqZero 1 (weierstrassPIdentity l) F

theorem addIdentity_329 (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    algebraicIndependentEqZero 1 (weierstrassPIdentity l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, symEq_3, symIdentity_6, smul_smul, smul_smul, ← addEqMul, ← addEqMul, addIdentity_8, add_comm (weierstrassPIdentity l),
    symEqSub]
  congr 1
  refine mulOneMulRightCancelEq (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem addIdentity_413 (hm : Even m) (hl : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', symIdentity_6, smul_smul, ← addEqMul]
  rw [S, addIdentity_8, symEq, Int.cast_natCast, symIdentity, symEqSub]
  congr 1
  refine mulOneMulRightCancelEq (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : toLexInProof n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : toLexInProof n m, ex (-2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity (up c))) • S (up c) F

theorem sumEqCard_2 [NeZero m] : ∑ b : toLexInProof n m, P b F = (Fintype.card (toLexInProof n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, supportIdentity hc, zero_smul]) (by simp)]
  have : up (0 : toLexInProof n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, valueEqZero_40, depEqAlgHom, sym, oneIdentity]

theorem intermediateFieldIdentity_5 [NeZero m] (h : subringMvPolynomial Ω) (hm : Even m) (hF : OpensDifferentiableAtToMulData Ω 1 F)
    (hl : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F = F) (b : toLexInProof n m) :
    ∃ c : ℂ, P b F = c • algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) := by
  have h₁ : OpensDifferentiableAtToMulData Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => OpensDifferentiableAtToMulData.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.algebraicIndependentEqZero h _).smul _).smul _
  obtain ⟨u, hu⟩ := existsSmulInvSmulCastNeZero b
  have h₂ : ∀ l, algebraicIndependentEqZero 1 (weierstrassPIdentity l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity l)) • P b F := by
    intro l
    rw [P, sumIdentity_44, ← infinitePlaceIdentity (fun c => ex (-2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity c)) • S c F) (fun c c' => by
      rw [addIdentity_413 hm hl]
      congr 1
      refine mulOneMulRightCancelEq (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [addIdentity_8, symEq, symIdentity_7, symIdentity_3, ← symIdentity, Int.cast_natCast, hu,
        symEqSub]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [symEq_3, addIdentity_329, smul_comm, smul_smul (ex (2 * _)), ← addEqMul, addIdentity_8, symIdentity_7]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.isomorphicImpl (h₁.algebraicIndependentEqZero h (-mvPolynomialEqAeval b)) fun l => by
    have e := congrArg (algebraicIndependentEqZero 1 (-mvPolynomialEqAeval b)) (h₂ l)
    rw [symIdentity_6, symEq_3, symEq_3, mulEqPow, smul_comm, ← inv_smul_eq_iff₀ (valueNeZero _)] at e
    rw [← e, symIdentity_6, add_comm, smul_smul, symIdentity_4 (weierstrassPIdentity l), symIdentity_10]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (valueNeZero _), ← addEqMul]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← symEq_3, ← hc, symIdentity_6, symIdentity_10, symEqZero_2, add_neg_cancel, depEqAlgHom]
  simp [oneIdentity]

section
variable (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
  (hM : ∀ a, mapsToIdentity Ω' (T a) = M *ᵥ mapsToIdentity Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)

include h h' hM hs in
theorem intermediateFieldGt_6 : OpensDifferentiableAtToMulData Ω 1 fun a => intermediateFieldInProof Ω' (T a) := by
  simpa using OpensDifferentiableAtToMulData.inlMemInr h (α := Unit) (k := 1) (l := fun _ => 1) (fun _ => h') (fun _ => h'.differentiableAtGtTop)
    (fun _ => T) (fun _ => M) (fun _ => hM) (by simpa using hs)

include h' hs in
theorem castIdentity_16 : (fun a => intermediateFieldInProof Ω' (T a)) ≠ 0 := fun e => h'.intermediateFieldNeZero_2 (funext fun y => by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 this y
  exact congrFun e a)

include h' hs in
theorem traceIdentity_8 {u : V n} {l l' : (n → ℤ) × (n → ℤ)} (e : T u = weierstrassPIdentity l + (2 : ℝ) • weierstrassPIdentity l') :
    (algebraicIndependentEqZero 1 u fun a => intermediateFieldInProof Ω' (T a)) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • fun a => intermediateFieldInProof Ω' (T a) := by
  funext a
  have k := congrFun (h'.intermediateFieldIdentity_2 (l + (2 : ℤ) • l')) (T a)
  rw [addIdentity_8, symEq, Int.cast_ofNat, ← e, algebraicIndependentEqZero, hs, ← map_add, ← mulEqPow,
    mulOneMulRightCancelEq (s := ((l + (2 : ℤ) • l').1 ⬝ᵥ _ : ℤ)) (t := (l.1 ⬝ᵥ l.2 : ℤ))
      (l.1 ⬝ᵥ l'.2 + l'.1 ⬝ᵥ l.2 + 2 * (l'.1 ⬝ᵥ l'.2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
        Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring), mulEqPow] at k
  exact k

end

end SpanBoundArithmeticActionCondition

open SpanBoundArithmeticActionCondition

theorem subringMvPolynomial.isUnitGtElim (h : subringMvPolynomial Ω) (hm : Even m) (h0 : m ≠ 0) (hF : OpensDifferentiableAtToMulData Ω 1 F)
    (hl : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F = F) :
    ∃ c : toLexInProof n m → ℂ, F = ∑ b, c b • algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) := by
  have := NeZero.mk h0
  choose c hc using intermediateFieldIdentity_5 h hm hF hl
  have k : (Fintype.card (toLexInProof n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (toLexInProof n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sumEqCard_2, inv_smul_smul₀ k]

theorem subringMvPolynomial.intermediateFieldInProof_118 (h : subringMvPolynomial Ω) (h0 : m ≠ 0) (hF : OpensDifferentiableAtToMulData Ω 1 F) (hn : F ≠ 0)
    (hl : ∀ l, algebraicIndependentEqZero 1 ((m : ℝ) • weierstrassPIdentity l) F = F) (ha : IsRatIsAlgebraicCondition F) : IsRatIsAlgebraicCondition (intermediateFieldInProof Ω) := by
  have := NeZero.mk (mul_ne_zero two_ne_zero h0)
  have k : (Fintype.card (toLexInProof n (2 * m)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sumEqCard_2 (m := 2 * m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c, hc⟩ := intermediateFieldIdentity_5 h (even_two_mul m) hF (fun l => by
    convert hl ((2 : ℤ) • l) using 2
    rw [symEq, smul_smul, mul_comm]
    simp) b
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  obtain ⟨d, hd⟩ := ha
  refine ⟨d / c, fun a r => ?_⟩
  have r₁ : IsRat (a - mvPolynomialEqAeval b) := by
    simpa [sub_eq_add_neg] using isRatInProof_9 r (rationalPointSmul (finiteDimensionalNeIsIntegral_2 b) (-1))
  choose x x₁ x₂ using fun l : toLexInProof n (2 * m) => hd _ (isRatInProof_9 r₁ (isRatInProof_2 (up l)))
  have e := congrFun hc (a - mvPolynomialEqAeval b)
  simp only [P, S, algebraicIndependentEqZero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₂, sub_add_cancel] at e
  refine ⟨(∑ l : toLexInProof n (2 * m), ex (-2 * sym (mvPolynomialEqAeval b) (weierstrassPIdentity (up l))) * (ex ((up l).1 ⬝ᵥ (up l).2 : ℤ) *
    (ex ((1 : ℝ) * sym (weierstrassPIdentity (up l)) (a - mvPolynomialEqAeval b)) * x l))) / ex ((1 : ℝ) * sym (mvPolynomialEqAeval b) (a - mvPolynomialEqAeval b)), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine IsAlgebraic.mul (Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      fun l _ => IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (x₁ l)))) (IsAlgebraic.inv ?_)
    · simpa using isAlgebraicSym (finiteDimensionalNeIsIntegral_2 b) (isRatInProof_2 _) (-2)
    · simpa only [Rat.cast_intCast] using isAlgebraicInProof_12 ((up l).1 ⬝ᵥ (up l).2 : ℤ)
    · simpa using isAlgebraicSym (isRatInProof_2 _) r₁ 1
    · simpa using isAlgebraicSym (finiteDimensionalNeIsIntegral_2 b) r₁ 1
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c0 (valueNeZero _)), mul_comm, mul_assoc, ← e,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem subringMvPolynomial.intermediateFieldInProof_130 (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, mapsToIdentity Ω' (T a) = M *ᵥ mapsToIdentity Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ a, IsRat a → IsRat (T a)) (ha : IsRatIsAlgebraicCondition (intermediateFieldInProof Ω')) : IsRatIsAlgebraicCondition (intermediateFieldInProof Ω) := by
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := ℤ) (M := (n → ℤ) × (n → ℤ))
  choose D u D₀ hD using fun l => hT _ (isRatInProof_2 l)
  have key : ∀ l, ∃ l', ((∏ i ∈ s, D i : ℕ) : ℝ) • T (weierstrassPIdentity l) = weierstrassPIdentity l' := fun l => by
    have : l ∈ Submodule.span ℤ (s : Set _) := hs' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hx
      exact ⟨(k : ℤ) • u x, by rw [hk, symEq, ← hD, smul_smul, mul_comm]; simp⟩
    | zero => exact ⟨0, by simp [valueEqZero_40]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [addIdentity_8, addIdentity_8, map_add, smul_add, hx, hy]⟩
    | smul k x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨k • x', by rw [symEq, symEq, map_smul, smul_comm, hx]⟩
  refine h.intermediateFieldInProof_118 (m := 2 * ∏ i ∈ s, D i)
    (mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D₀ i)) (intermediateFieldGt_6 h h' T M hM hs)
    (castIdentity_16 h' T hs) (fun l => ?_) (ha.imp fun c hc a r => hc _ (hT a r))
  obtain ⟨l', e⟩ := key l
  rw [traceIdentity_8 h' T hs (l := 0) (l' := l') (by
    rw [valueEqZero_40, zero_add, ← e, map_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat])]
  simp

theorem subringMvPolynomial.cNePow (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, mapsToIdentity Ω' (T a) = M *ᵥ mapsToIdentity Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ l, ∃ l', T (weierstrassPIdentity l) = weierstrassPIdentity l + (2 : ℝ) • weierstrassPIdentity l') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ a, intermediateFieldInProof Ω' (T a) = c * intermediateFieldInProof Ω a) ∧ ∀ m : ℕ,
      (∀ l, ∃ l', T (weierstrassPIdentity l) = weierstrassPIdentity l + (2 * m ^ 2 : ℝ) • weierstrassPIdentity l') →
        ∀ a, inlIdentity m Ω' (T a) = c • inlIdentity m Ω a := by
  obtain ⟨c, hc⟩ := h.isomorphicImpl (intermediateFieldGt_6 h h' T M hM hs) fun l => (hT l).elim fun _ => traceIdentity_8 h' T hs
  have k : ∀ a, intermediateFieldInProof Ω' (T a) = c * intermediateFieldInProof Ω a := congrFun hc
  refine ⟨c, fun e => castIdentity_16 h' T hs (by rw [hc, e, zero_smul]), k, fun m hm a => funext fun b => ?_⟩
  obtain ⟨l, hl⟩ := hm (up b)
  obtain ⟨u, hu⟩ := existsSmulInvSmulCastNeZero b
  have e₁ : T (mvPolynomialEqAeval b) = mvPolynomialEqAeval b + (2 * m : ℝ) • weierstrassPIdentity l := by
    rw [wittVectorIdentity, map_smul, hl, smul_add, smul_smul]
    congr 2
    by_cases h : (m : ℝ) = 0
    · simp [h]
    · field_simp
  have e₂ := congrFun (h'.intermediateFieldIdentity_2 ((2 * m : ℤ) • l)) (T ((m : ℝ) • a) + mvPolynomialEqAeval b)
  rw [← mulEqPow, mulOneMulRightCancelEq (t := 0) (2 * m ^ 2 * (l.1 ⬝ᵥ l.2)) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring), oneIdentity, one_smul, symEq, algebraicIndependentEqZero] at e₂
  push_cast at e₂
  have e₃ := k ((m : ℝ) • a + mvPolynomialEqAeval b)
  have e₄ := hs (mvPolynomialEqAeval b) ((m : ℝ) • a)
  rw [map_add, e₁, ← add_assoc] at e₃
  rw [e₁, symIdentity_8] at e₄
  rw [Pi.smul_apply, inlIdentity, inlIdentity, algebraicIndependentEqZero, algebraicIndependentEqZero, smul_eq_mul, ← map_smul, ← e₂, e₃, ← mul_assoc, ← addEqMul,
    mul_left_comm]
  congr 2
  refine mulOneMulRightCancelEq (l.1 ⬝ᵥ u.2 - l.2 ⬝ᵥ u.1) ?_
  rw [← e₄, symIdentity_7, symIdentity _ (mvPolynomialEqAeval b), mul_assoc 2, ← symIdentity_3, hu, symEqSub]
  push_cast
  ring

omit [DecidableEq n] in
theorem IsRatIsAlgebraicCondition.inlIdentity (ha : IsRatIsAlgebraicCondition (intermediateFieldInProof Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ inlIdentity m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using rationalPointSmul r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (isRatInProof_9 r₁ (finiteDimensionalNeIsIntegral_2 b))
  refine ⟨_, (isAlgebraicSym (finiteDimensionalNeIsIntegral_2 b) r₁ 1).mul x₁, ?_⟩
  rw [K.inlIdentity, algebraicIndependentEqZero, x₂, mul_left_comm]
  simp

theorem subringMvPolynomial.inlIdentityIffIntermediateField (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω') (h0 : m ≠ 0) (c : ℂ) : inlIdentity m Ω 0 = c • inlIdentity m Ω' 0 ↔
    ∀ l, intermediateFieldInProof Ω ((m : ℝ)⁻¹ • weierstrassPIdentity l) = c * intermediateFieldInProof Ω' ((m : ℝ)⁻¹ • weierstrassPIdentity l) := by
  have := NeZero.mk h0
  have e : ∀ W b, inlIdentity m W 0 b = intermediateFieldInProof W (mvPolynomialEqAeval (n := n) b) := fun W b => by simp [inlIdentity, algebraicIndependentEqZero, sym, oneIdentity]
  refine ⟨fun k l => ?_, fun k => funext fun b => by rw [Pi.smul_apply, e, e, wittVectorIdentity, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := polynomialIdentity (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show up (0 : toLexInProof n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.intermediateFieldIdentity_2 l') (mvPolynomialEqAeval r)
  have k₃ := congrFun (h'.intermediateFieldIdentity_2 l') (mvPolynomialEqAeval r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, addIdentity_8, symEq, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← wittVectorIdentity]
  simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (valueNeZero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end ThetaCharacteristics.K
