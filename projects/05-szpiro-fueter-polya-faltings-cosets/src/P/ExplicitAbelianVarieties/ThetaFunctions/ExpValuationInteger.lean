import P.ExplicitAbelianVarieties.ThetaFunctions.ZeroDotProductFunSum

namespace ExplicitBounds.ThetaFunctions

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : FinInProof n → ℂ} {m : ℕ}

section

theorem expEqPow (k : ℤ) : expInProof_3 k = (-1) ^ k := by
  rw [expInProof_3, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem expIdentity_9 {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : expInProof_3 s = expInProof_3 t := by
  rw [h, expIdentity_4, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, expEqPow, _root_.zpow_mul]
  simp

theorem isAlgebraicExp (r : ℚ) : IsAlgebraic ℚ (expInProof_3 r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [expInProof_3, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : FinInProof n) (l l' : (n → ℤ) × (n → ℤ))

theorem explicitBoundsIdentity_3 :
    explicitBounds (a + b) c = explicitBounds a c + explicitBounds b c := by
      simp [explicitBounds]; ring

theorem explicitBoundsIdentity_5 :
    explicitBounds a (b + c) = explicitBounds a b + explicitBounds a c := by
      simp [explicitBounds]; ring

theorem explicitBoundsIdentity (t : ℝ) : explicitBounds (t • a) b = t * explicitBounds a b := by
  simp [explicitBounds]; ring

theorem explicitBoundsIdentity_2 (t : ℝ) : explicitBounds a (t • b) = t * explicitBounds a b := by
  simp [explicitBounds]; ring

theorem explicitBoundsIdentity_8 : explicitBounds (-a) b = -explicitBounds a b := by
  simp [explicitBounds]; ring

theorem dotProductCommEq : explicitBounds a b = -explicitBounds b a := by
  simp [explicitBounds, dotProduct_comm]

theorem valueEqZero_340 : explicitBounds a a = 0 := by
  simp [explicitBounds, dotProduct_comm]

theorem subIdentity_5 :
    explicitBounds (explicitBounds_2 l) (explicitBounds_2 l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [explicitBounds, explicitBounds_2, dotProduct]

omit [Fintype n] in
theorem addIdentity_14 : explicitBounds_2 (l + l') = explicitBounds_2 l + explicitBounds_2 l' := by
  ext <;> simp [explicitBounds_2]

omit [Fintype n] in
theorem explicitBoundsEq (k : ℤ) : explicitBounds_2 (k • l) = (k : ℝ) • explicitBounds_2 l := by
  ext <;> simp [explicitBounds_2]

omit [Fintype n] in
theorem valueEqZero_64 : explicitBounds_2 (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [explicitBounds_2]

theorem expDifferentiableEqF (F : FinInProof n → ℂ) : expDifferentiable 1 0 F = F := by
  funext a; simp [expDifferentiable, explicitBounds, expInProof_3]

theorem expDifferentiableIdentity (z : ℂ) (F : FinInProof n → ℂ) :
    expDifferentiable 1 a (z • F) = z • expDifferentiable 1 a F := by
  funext a; simp [expDifferentiable]; ring

theorem expDifferentiableIdentity_2 {ι : Type} (s : Finset ι) (F : ι → FinInProof n → ℂ) :
    expDifferentiable 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, expDifferentiable 1 a (F i) := by
  funext a; simp [expDifferentiable, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : FinInProof n}

theorem oneNeZeroInProof (l : (n → ℤ) × (n → ℤ)) :
    ExplicitBoundsCondition_3 (explicitBounds_2 l) := ⟨1, l, one_ne_zero, by simp⟩

theorem mulNeZero (ha : ExplicitBoundsCondition_3 a) (hb : ExplicitBoundsCondition_3 b) :
    ExplicitBoundsCondition_3 (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [addIdentity_14, explicitBoundsEq, explicitBoundsEq, ← h₂, ← h₄]
  push_cast
  module

theorem smulComm (ha : ExplicitBoundsCondition_3 a) (k : ℤ) :
    ExplicitBoundsCondition_3 ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [explicitBoundsEq, ← h₂, smul_comm]⟩

theorem valuationIntegerIdentity (b : FactorialCarrier n m) :
    explicitBounds_4 b = (m : ℝ)⁻¹ • explicitBounds_2 (valuationInteger b) := by
  ext <;> simp [explicitBounds_4, explicitBounds_2, valuationInteger, div_eq_inv_mul]

theorem existsValuationIntegerSmulInvSmul (b : FactorialCarrier n m) :
    ∃ l, (m : ℝ) • explicitBounds_4 b = explicitBounds_2 l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, valueEqZero_64]⟩
  · exact ⟨valuationInteger b, by
      rw [valuationIntegerIdentity, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem oneNeZeroElim (b : FactorialCarrier n m) :
    ExplicitBoundsCondition_3 (explicitBounds_4 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [valuationIntegerIdentity]; simp [h, valueEqZero_64]⟩
  · exact (existsValuationIntegerSmulInvSmul b).elim fun l hl => ⟨m, l, h, hl⟩

theorem valuationIntegerIdentity_2 [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : FactorialCarrier n m, ∀ c, ∃ l', valuationInteger c + l = valuationInteger (c + r) + (m : ℤ) • l' := by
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

theorem valuationIntegerIdentity_4 [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : FactorialCarrier n m, φ (valuationInteger c + l) = ∑ c : FactorialCarrier n m, φ (valuationInteger c) := by
  obtain ⟨r, hr⟩ := valuationIntegerIdentity_2 (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : FactorialCarrier n m => φ (valuationInteger c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem isAlgebraicExp_2 {a b : FinInProof n} (ha : ExplicitBoundsCondition_3 a)
    (hb : ExplicitBoundsCondition_3 b) (k : ℤ) :
    IsAlgebraic ℚ (expInProof_3 (k * explicitBounds a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := subIdentity_5 l l'
  rw [← h₂, ← h₄, explicitBoundsIdentity, explicitBoundsIdentity_2] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * explicitBounds a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have j0Impl : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert isAlgebraicExp (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem expEqZero_9 [NeZero m] {c : FactorialCarrier n m} (hc : c ≠ 0) :
    ∑ b : FactorialCarrier n m,
      expInProof_3 (-2 * explicitBounds (explicitBounds_4 b) (explicitBounds_2 (valuationInteger c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      explicitBounds (explicitBounds_2 l) (explicitBounds_2 (valuationInteger c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [subIdentity_5]; simp [valuationInteger]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [subIdentity_5]; simp [valuationInteger]⟩
  have k := valuationIntegerIdentity_4 (m := m) (fun l =>
    expInProof_3 (-2 * explicitBounds ((m : ℝ)⁻¹ • explicitBounds_2 l) (explicitBounds_2 (valuationInteger c))))
    (fun l l' => expIdentity_9 (-(l'.1 ⬝ᵥ (valuationInteger c).2 - l'.2 ⬝ᵥ (valuationInteger c).1)) (by
      rw [addIdentity_14, explicitBoundsEq, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        explicitBoundsIdentity_3, subIdentity_5]
      push_cast
      ring)) l
  simp only [addIdentity_14, smul_add, explicitBoundsIdentity_3, ofReal_add, mul_add, expIdentity_4,
    ← Finset.sum_mul,
    ← valuationIntegerIdentity] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [explicitBoundsIdentity, x₁, expInProof_3, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def expExpDifferentiable (l : (n → ℤ) × (n → ℤ)) (F : FinInProof n → ℂ) : FinInProof n → ℂ :=
  expInProof_3 (l.1 ⬝ᵥ l.2 : ℤ) • expDifferentiable 1 (explicitBounds_2 l) F

theorem expDifferentiableEqExp_3 (l l' : (n → ℤ) × (n → ℤ)) (F : FinInProof n → ℂ) :
    expDifferentiable 1 (explicitBounds_2 l) (expExpDifferentiable l' F) = expInProof_3
      (l.1 ⬝ᵥ l.2 : ℤ) • expExpDifferentiable (l' + l) F := by
  rw [expExpDifferentiable, expExpDifferentiable, expDifferentiableIdentity, expIdentity_14,
    smul_smul, smul_smul, ← expIdentity_4, ← expIdentity_4, addIdentity_14, add_comm (explicitBounds_2 l),
    subIdentity_5]
  congr 1
  refine expIdentity_9 (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem addIdentity_1022 (hm : Even m) (hl : ∀ l,
    expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : expExpDifferentiable (l + (m : ℤ) • l') F = expExpDifferentiable l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [expExpDifferentiable, ← hl l', expIdentity_14, smul_smul, ← expIdentity_4]
  rw [expExpDifferentiable, addIdentity_14, explicitBoundsEq, Int.cast_natCast,
    explicitBoundsIdentity, subIdentity_5]
  congr 1
  refine expIdentity_9 (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def submoduleInProof_135 (b : FactorialCarrier n m) (F : FinInProof n → ℂ) : FinInProof n → ℂ :=
  ∑ c : FactorialCarrier n m,
    expInProof_3 (-2 * explicitBounds (explicitBounds_4 b)
    (explicitBounds_2 (valuationInteger c))) • expExpDifferentiable (valuationInteger c) F

theorem submoduleEqCard [NeZero m] :
    ∑ b : FactorialCarrier n m, submoduleInProof_135 b F = (Fintype.card (FactorialCarrier n m) : ℂ) • F := by
  simp only [submoduleInProof_135]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, expEqZero_9 hc, zero_smul]) (by simp)]
  have : valuationInteger (0 : FactorialCarrier n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, expExpDifferentiable, valueEqZero_64, expDifferentiableEqF, explicitBounds,
    expEqOne]

theorem submoduleEqExpDifferentiable [NeZero m] (h : IsSymmPosDefCondition Ω) (hm : Even m)
    (hF : DifferentiableExpCondition Ω 1 F)
    (hl : ∀ l, expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) F = F) (b : FactorialCarrier n m) :
    ∃ c : ℂ, submoduleInProof_135 b F = c • expDifferentiable 1 (explicitBounds_4 b) (expInProof_6 Ω) := by
  have h₁ : DifferentiableExpCondition Ω 1 (submoduleInProof_135 b F) :=
    Finset.sum_induction _ _ (fun _ _ => DifferentiableExpCondition.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.expDifferentiable h _).smul _).smul _
  obtain ⟨u, hu⟩ := existsValuationIntegerSmulInvSmul b
  have h₂ : ∀ l, expDifferentiable 1 (explicitBounds_2 l) (submoduleInProof_135 b F) = expInProof_3
    (l.1 ⬝ᵥ l.2 : ℤ) • expInProof_3 (2 * explicitBounds (explicitBounds_4 b)
    (explicitBounds_2 l)) • submoduleInProof_135 b F := by
    intro l
    rw [submoduleInProof_135, expDifferentiableIdentity_2, ← valuationIntegerIdentity_4 (fun c =>
      expInProof_3 (-2 * explicitBounds (explicitBounds_4 b) (explicitBounds_2 c)) • expExpDifferentiable c F)
        (fun c c' => by
      rw [addIdentity_1022 hm hl]
      congr 1
      refine expIdentity_9 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [addIdentity_14, explicitBoundsEq, explicitBoundsIdentity_5, explicitBoundsIdentity_2,
        ← explicitBoundsIdentity, Int.cast_natCast, hu,
        subIdentity_5]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [expDifferentiableIdentity, expDifferentiableEqExp_3, smul_comm,
      smul_smul (expInProof_3 (2 * _)), ← expIdentity_4, addIdentity_14, explicitBoundsIdentity_5]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.fIdentity_11 (h₁.expDifferentiable h (-explicitBounds_4 b)) fun l => by
    have e := congrArg (expDifferentiable 1 (-explicitBounds_4 b)) (h₂ l)
    rw [expIdentity_14, expDifferentiableIdentity, expDifferentiableIdentity,
      expEqPow, smul_comm, ← inv_smul_eq_iff₀ (expNeZero _)] at e
    rw [← e, expIdentity_14, add_comm, smul_smul,
      dotProductCommEq (explicitBounds_2 l), explicitBoundsIdentity_8]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (expNeZero _), ← expIdentity_4]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← expDifferentiableIdentity, ← hc, expIdentity_14, explicitBoundsIdentity_8,
    valueEqZero_340, add_neg_cancel, expDifferentiableEqF]
  simp [expEqOne]

end

theorem IsSymmPosDefCondition.expDifferentiableIdentity_3 (h : IsSymmPosDefCondition Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : DifferentiableExpCondition Ω 1 F)
    (hl : ∀ l, expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) F = F) :
    ∃ c : FactorialCarrier n m → ℂ, F = ∑ b, c b • expDifferentiable 1 (explicitBounds_4 b)
      (expInProof_6 Ω) := by
  have := NeZero.mk h0
  choose c hc using submoduleEqExpDifferentiable h hm hF hl
  have k : (Fintype.card (FactorialCarrier n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (FactorialCarrier n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, submoduleEqCard, inv_smul_smul₀ k]

theorem IsSymmPosDefCondition.subalgebraOpensIffMul (h : IsSymmPosDefCondition Ω)
    (h' : IsSymmPosDefCondition Ω') (h0 : m ≠ 0) (c : ℂ) :
    subalgebraOpens_2 m Ω 0 = c • subalgebraOpens_2 m Ω' 0 ↔
    ∀ l, expInProof_6 Ω ((m : ℝ)⁻¹ • explicitBounds_2 l) = c * expInProof_6 Ω'
      ((m : ℝ)⁻¹ • explicitBounds_2 l) := by
  have := NeZero.mk h0
  have e : ∀ W b, subalgebraOpens_2 m W 0 b = expInProof_6 W (explicitBounds_4 (n := n) b) :=
    fun W b => by simp [subalgebraOpens_2, expDifferentiable, explicitBounds, expEqOne]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, valuationIntegerIdentity, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := valuationIntegerIdentity_2 (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show valuationInteger (0 : FactorialCarrier n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.expDifferentiableEqPow l') (explicitBounds_4 r)
  have k₃ := congrFun (h'.expDifferentiableEqPow l') (explicitBounds_4 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, addIdentity_14, explicitBoundsEq, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← valuationIntegerIdentity]
  simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (expNeZero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end ExplicitBounds.ThetaFunctions

namespace ExplicitBounds.ThetaFunctions

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : FinInProof n → ℂ} {m : ℕ}

noncomputable def expValuationInteger (m : ℕ) (β : FinInProof n) (F : FinInProof n → ℂ) :
    FinInProof n → ℂ :=
  ∑ c : FactorialCarrier n m,
    expInProof_3 (-2 * explicitBounds β (explicitBounds_2 (valuationInteger c))) • expExpDifferentiable
    (valuationInteger c) F

theorem expIdentity_147 (hm : Even m) (hl : ∀ l,
    expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) F = F) {β : FinInProof n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = explicitBounds_2 u) (c c' : (n → ℤ) × (n → ℤ)) :
    expInProof_3 (-2 * explicitBounds β (explicitBounds_2 (c + (m : ℤ) • c'))) • expExpDifferentiable
      (c + (m : ℤ) • c') F =
      expInProof_3 (-2 * explicitBounds β (explicitBounds_2 c)) • expExpDifferentiable c F := by
  rw [addIdentity_1022 hm hl]
  congr 1
  refine expIdentity_9 (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [addIdentity_14, explicitBoundsEq, explicitBoundsIdentity_5, explicitBoundsIdentity_2,
    ← explicitBoundsIdentity, Int.cast_natCast, hu,
    subIdentity_5]
  push_cast
  ring

theorem expDifferentiableIdentity_4 [NeZero m] (h : IsSymmPosDefCondition Ω) (hm : Even m)
    (hF : DifferentiableExpCondition Ω 1 F)
    (hl : ∀ l, expDifferentiable 1 ((m : ℝ) • explicitBounds_2 l) F = F) {β : FinInProof n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = explicitBounds_2 u) :
      ∃ c : ℂ, expValuationInteger m β F = c • expDifferentiable 1 β (expInProof_6 Ω) := by
  have h₁ : DifferentiableExpCondition Ω 1 (expValuationInteger m β F) :=
    Finset.sum_induction _ _ (fun _ _ => DifferentiableExpCondition.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.expDifferentiable h _).smul _).smul _
  have h₂ : ∀ l, expDifferentiable 1 (explicitBounds_2 l) (expValuationInteger m β F) =
      expInProof_3 (l.1 ⬝ᵥ l.2 : ℤ) • expInProof_3 (2 * explicitBounds β (explicitBounds_2 l)) • expValuationInteger m β
        F := by
    intro l
    rw [expValuationInteger, expDifferentiableIdentity_2, ← valuationIntegerIdentity_4 (fun c =>
      expInProof_3 (-2 * explicitBounds β (explicitBounds_2 c)) • expExpDifferentiable c F)
        (expIdentity_147 hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [expDifferentiableIdentity, expDifferentiableEqExp_3, smul_comm,
      smul_smul (expInProof_3 (2 * _)), ← expIdentity_4, addIdentity_14, explicitBoundsIdentity_5]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.fIdentity_11 (h₁.expDifferentiable h (-β)) fun l => by
    have e := congrArg (expDifferentiable 1 (-β)) (h₂ l)
    rw [expIdentity_14, expDifferentiableIdentity, expDifferentiableIdentity,
      expEqPow, smul_comm, ← inv_smul_eq_iff₀ (expNeZero _)] at e
    rw [← e, expIdentity_14, add_comm, smul_smul,
      dotProductCommEq (explicitBounds_2 l), explicitBoundsIdentity_8]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (expNeZero _), ← expIdentity_4]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← expDifferentiableIdentity, ← hc, expIdentity_14, explicitBoundsIdentity_8,
    valueEqZero_340, add_neg_cancel, expDifferentiableEqF]
  simp [expEqOne]

omit [Fintype n] [DecidableEq n] in
theorem injectiveInProof_106 : Function.Injective (explicitBounds_2 (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem cIdentity_37 {c c' : FactorialCarrier n m} {l : (n → ℤ) × (n →
    ℤ)} (e : valuationInteger c = valuationInteger c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end ExplicitBounds.ThetaFunctions
