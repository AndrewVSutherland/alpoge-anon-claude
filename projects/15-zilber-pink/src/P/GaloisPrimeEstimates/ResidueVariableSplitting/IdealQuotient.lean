module
public import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' adjoinMembership q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero adjoinMembership] [NeZero q]

private theorem mulStrictBound_34 (a : ℕ) (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  calc a < m0 * M * v₁ * v' := ha
    _ = v₁ * v' * (m0 * M) := by ring

private theorem zModIff_15 (a b : ℕ) (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 : 0 < v₁ := NeZero.pos v₁
  have hA := mulStrictBound_34 a ha
  have hB := mulStrictBound_34 b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc a / (m0 * M) < v₁ * v' := hA
      _ = v' * v₁ := mul_comm _ _
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc b / (m0 * M) < v₁ * v' := hB
      _ = v' * v₁ := mul_comm _ _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem elimIffMul (x y : expIdentity D (m0 * M * v₁ * v')) :
    (elimInProof_10 (m0 * M) (zModQ (m0 * M * v₁) x) = elimInProof_10 (m0 * M) (zModQ (m0 * M * v₁) y) ∧
      zMod_18 (m0 * M * v₁) v' x = zMod_18 (m0 * M * v₁) v' y) ↔
      (zModExpIdentity m0 M (v₁ * v') x).1 = (zModExpIdentity m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [elimInProof_10, zModQ, zMod_18, zModExpIdentity, ZMod.val_natCast]
  exact zModIff_15 (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem elimIffMul_2 (x y : expIdentity D (m0 * M * v₁ * v')) :
    elimInProof_10 (m0 * M) x = elimInProof_10 (m0 * M) y ↔ (zModExpIdentity m0 M (v₁ * v') x).1 = (zModExpIdentity m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, elimInProof_10, zModExpIdentity]
  refine forall_congr' fun j => ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mulStrictBound_34 _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (mulStrictBound_34 _ (ZMod.val_lt (y j)))]

private theorem zModIdentity_325 (x : expIdentity D (m0 * M * v₁ * v')) (j : D) :
    (((zModQ (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [zModQ, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem zModIdentity_277 (c : Module.Basis D ℤ O) {q : ℕ} (z w : expIdentity D q)
    (h : lieLeNorm c z - lieLeNorm c w ∈ Ideal.span {(m0 : O)}) (j : D) :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← idealIff c m0] at h
  have hj := congrFun h j
  simp only [expIdentity_2, map_sub, Finsupp.coe_sub, Pi.sub_apply, reprIdentity, Int.cast_sub, Int.cast_natCast,
    Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private theorem idealIff_14 {I : Ideal O} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, hzcImpl⟩
    have hzt : z = t := mul_right_cancel₀ hc (by rw [hzcImpl, mul_comm])
    exact hzt ▸ hz
  · intro ht
    exact ⟨t, ht, mul_comm _ _⟩

private theorem subIdentity_91 (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) :
    expIdentity_2 b q (s - t) = expIdentity_2 b q s - expIdentity_2 b q t := by
  simpa only [expIdentityIdentity_2] using map_sub (expIdentity_38 b q) s t

private theorem mapSumMapZsmulEq_3 (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : expIdentity D q) : lieLeNorm b' x = σ (lieLeNorm b x) := by
  simp only [lieLeNorm, map_sum, map_zsmul, hb']

private theorem idealIff_21 [CharZero O] {N₀ : ℕ} (t : O) :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem idealBound_5 {N₀ : ℕ} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by push_cast; ring⟩

private theorem idealIff_13 (σ : O ≃+* O) (N₀ : ℕ) (t : O) :
    σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, by rw [map_mul, map_natCast]⟩

def zMod_201 (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M adjoinMembership v' : ℕ) {q : ℕ} (x : expIdentity D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (lieLeNorm b (zModQ adjoinMembership x)), elimInProof_10 (m0 * M) (zModQ adjoinMembership x), zMod_18 adjoinMembership v' x)

def idealQuotient_5 (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : expIdentity D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lieLeNorm b' x), elimInProof_10 (m0 * M) x)

section Map
variable {K : Type} [Field K]

theorem setoidIdentity_18 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (b : Module.Basis D ℤ O) (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫 : Ideal O}
    (hRingHomIdentity_2 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (zMod_201 b 𝔫 m0 M adjoinMembership v') =
      Setoid.ker (fun x : expIdentity D q => (ι (lieLeNorm b (expIdentity_13 m0 M x)), zModExpIdentity m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hRingHomIdentity_2
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have key : ∀ x y : expIdentity D (m0 * M * v₁ * v'), zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lieLeNorm b (zModQ (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lieLeNorm b (zModQ (m0 * M * v₁) y)) ↔
        ι (lieLeNorm b (expIdentity_13 m0 M x)) = ι (lieLeNorm b (expIdentity_13 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, adjoinMembershipEqExpIdentity_2 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, adjoinMembershipEqExpIdentity_2 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, idealIff_14 hm, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [zMod_201, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y := by
      refine Prod.ext ((elimIffMul x y).1 hct) (funext fun j => ?_)
      have hj := zModIdentity_277 b _ _ (hle (Ideal.Quotient.eq.1 hc)) j
      rw [zModIdentity_325, zModIdentity_325] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (elimIffMul x y).2 (congrArg Prod.fst hr)⟩

theorem setoidIdentity_20 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫 : Ideal O}
    (hRingHomIdentity_2 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (idealQuotient_5 b' 𝔫 m0 M) =
      Setoid.ker (fun x : expIdentity D q => (ι (lieLeNorm b (expIdentity_13 m0 M x)), zModExpIdentity m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hRingHomIdentity_2
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : expIdentity D (m0 * M * v₁ * v'), zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lieLeNorm b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (lieLeNorm b' y) ↔
        ι (lieLeNorm b (expIdentity_13 m0 M x)) = ι (lieLeNorm b (expIdentity_13 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, mapSumMapZsmulEq_3 b b' σ hb' x, mapSumMapZsmulEq_3 b b' σ hb' y, ← map_sub, expIdentityIdentity_12 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      expIdentityIdentity_12 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      idealIff_14 hm, RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealQuotient_5, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y :=
      Prod.ext ((elimIffMul_2 x y).1 hcell)
        (funext fun j => zModIdentity_277 b' x y (hle (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (elimIffMul_2 x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

theorem setoidIdentity_17 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (b : Module.Basis D ℤ O) {N₀ : ℕ} (hN : N₀ ∣ M) {𝔫 : Ideal O}
    (hRingHomIdentity_2 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (zMod_201 b 𝔫 m0 M adjoinMembership v') =
      Setoid.ker (fun x : expIdentity D q => (expIdentity_2 b N₀ (lieLeNorm b (expIdentity_13 m0 M x)), zModExpIdentity m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hRingHomIdentity_2
  have key : ∀ x y : expIdentity D (m0 * M * v₁ * v'), zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lieLeNorm b (zModQ (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lieLeNorm b (zModQ (m0 * M * v₁) y)) ↔
        expIdentity_2 b N₀ (lieLeNorm b (expIdentity_13 m0 M x)) = expIdentity_2 b N₀ (lieLeNorm b (expIdentity_13 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, adjoinMembershipEqExpIdentity_2 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, adjoinMembershipEqExpIdentity_2 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, idealIff_21, ← idealIff b N₀, subIdentity_91, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [zMod_201, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y := by
      refine Prod.ext ((elimIffMul x y).1 hct) (funext fun j => ?_)
      have hj := zModIdentity_277 b _ _ (idealBound_5 (Ideal.Quotient.eq.1 hc)) j
      rw [zModIdentity_325, zModIdentity_325] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (elimIffMul x y).2 (congrArg Prod.fst hr)⟩

theorem setoidIdentity_19 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀ : ℕ}
    (hN : N₀ ∣ M) {𝔫 : Ideal O} (hRingHomIdentity_2 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (idealQuotient_5 b' 𝔫 m0 M) =
      Setoid.ker (fun x : expIdentity D q => (expIdentity_2 b N₀ (lieLeNorm b (expIdentity_13 m0 M x)), zModExpIdentity m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst hRingHomIdentity_2
  have key : ∀ x y : expIdentity D (m0 * M * v₁ * v'), zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lieLeNorm b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (lieLeNorm b' y) ↔
        expIdentity_2 b N₀ (lieLeNorm b (expIdentity_13 m0 M x)) = expIdentity_2 b N₀ (lieLeNorm b (expIdentity_13 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, mapSumMapZsmulEq_3 b b' σ hb' x, mapSumMapZsmulEq_3 b b' σ hb' y, ← map_sub, expIdentityIdentity_12 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      expIdentityIdentity_12 (adjoinMembership := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, idealIff_21,
      idealIff_13, ← idealIff b N₀, subIdentity_91, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealQuotient_5, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : zModExpIdentity m0 M (v₁ * v') x = zModExpIdentity m0 M (v₁ * v') y :=
      Prod.ext ((elimIffMul_2 x y).1 hcell)
        (funext fun j => zModIdentity_277 b' x y (idealBound_5 (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (elimIffMul_2 x y).2 (congrArg Prod.fst hr)⟩

end Principal

end ZeroFreeHalfPlane.Field
