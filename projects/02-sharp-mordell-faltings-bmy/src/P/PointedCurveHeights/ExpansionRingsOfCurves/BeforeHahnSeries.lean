import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace beforeSingle
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K] {j : K →ₐ[F] F⸨X⸩} {g : ℕ}
  {w : AbsoluteValue F ℝ} {ι : regularOff j →ₐ[F] F⸨X⸩} {μ : F}

theorem smulEqMatrix (c : F) (a : regularOff j) : ι (c • a) = c • ι a := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, MilnorWood.GenusImpl.algebraMapIdentity_7]

theorem orderEqLeadingCoeff (h : IsDisc g w ι μ) {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ a : regularOff j, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 ∧
      ∀ n, w ((ι a).coeff n) ≤ 1 := by
  have key : ∀ f ∈ Submodule.span F (Set.range ι), ∃ a, ι a = f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ι a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, smulEqMatrix c a⟩
  obtain ⟨f, hf, ord, lead, int⟩ := h.2.2 k hk
  obtain ⟨a, rfl⟩ := key f hf
  exact ⟨a, ord, lead, int⟩

theorem orderEqLeadingCoeff_5 (hg : 0 < g) (h : IsDisc g w ι μ) {O : ValuationSubring F}
    (B : Subalgebra O.toSubring (regularOff j)) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) :
    ∀ k : ℕ, 2 * g ≤ k → ∃ a ∈ B, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : k ≤ 4 * g
    · obtain ⟨a, ord, lead, int⟩ := orderEqLeadingCoeff h ⟨hk, hk'⟩
      exact ⟨a, (hB a).2 int, ord, lead⟩
    · obtain ⟨a, ha, ord, lead⟩ := ih (k - 2 * g) (by omega) (by omega)
      obtain ⟨b, hIntLeRfl, hIntLeRfl_2, int⟩ := orderEqLeadingCoeff h (k := 2 * g) ⟨le_rfl, by omega⟩
      refine ⟨a * b, B.mul_mem ha ((hB b).2 int), ?_, ?_⟩
      · rw [map_mul,
          HahnSeries.order_mul_of_ne_zero (by rw [lead, hIntLeRfl_2, one_mul]; exact one_ne_zero),
          ord, hIntLeRfl]
        omega
      · rw [map_mul, HahnSeries.leadingCoeff_mul, lead, hIntLeRfl_2, one_mul]

theorem submoduleMembership_105 {O : ValuationSubring F} (B : Subalgebra O.toSubring (regularOff j))
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (c : F) (b : regularOff j)
    (hb : ∀ m, w ((ι b).coeff m) ≤ w c) : c⁻¹ • b ∈ B := by
  rw [hB]
  intro m
  rw [smulEqMatrix, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (hb m) (w.nonneg c)

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}

def toFunAdditive {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem injectiveInProof_267 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (h : Function.Injective ρ) : Function.Injective (toFunAdditive ρ) := fun x y e => by
  ext n
  exact h (congrArg (fun z : S⸨X⸩ => z.coeff n) e)

def lift (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (b : B) :
    O⸨X⸩ where
  coeff n := ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩
  isPWO_support' := (ι b.1).isPWO_support.mono fun _ hn h0 => hn (Subtype.ext h0)

variable (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem subtypeIdentity_15 (b : B) : toFunAdditive O.subtype (lift hO hB b) = ι b.1 := by
  ext n
  rfl

def intermediateFieldInProof_36 : B →+* O⸨X⸩ where
  toFun := lift hO hB
  map_one' := injectiveInProof_267 O.subtype Subtype.val_injective (by
    rw [subtypeIdentity_15, map_one]; exact map_one ι)
  map_mul' a b := injectiveInProof_267 O.subtype Subtype.val_injective (by
    rw [map_mul, subtypeIdentity_15, subtypeIdentity_15, subtypeIdentity_15]; exact map_mul ι a.1 b.1)
  map_zero' := injectiveInProof_267 O.subtype Subtype.val_injective (by
    rw [subtypeIdentity_15, map_zero]; exact map_zero ι)
  map_add' a b := injectiveInProof_267 O.subtype Subtype.val_injective (by
    rw [map_add, subtypeIdentity_15, subtypeIdentity_15, subtypeIdentity_15]; exact map_add ι a.1 b.1)

def polynomialIdentity : B →+* (IsLocalRing.ResidueField O)⸨X⸩ :=
  (toFunAdditive (IsLocalRing.residue O)).comp (intermediateFieldInProof_36 hO hB)

include hO hB in
theorem polynomialIdentityEqIsLocalRing_20 (b : B) (n : ℤ) :
    (polynomialIdentity hO hB b).coeff n = IsLocalRing.residue O ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩ :=
  rfl

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO in
theorem isLocalRingIff_6 (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w x.1 < 1 := by
  have hx : w x.1 ≤ 1 := (hO _).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
    have hi : x.1⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, e, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : O) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, hu⟩
    have e : w (u : O).1 * w (u⁻¹ : Oˣ).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact w.map_one
    have h1 : w (u⁻¹ : Oˣ).1.1 ≤ 1 := (hO _).1 (u⁻¹ : Oˣ).1.2
    rw [hu] at e
    have h2 : w x.1 * w (u⁻¹ : Oˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h1) h
    exact (ne_of_lt h2) e

include hO hB in
theorem aevalAevalEqZero (b : B) : polynomialIdentity hO hB b = 0 ↔ ∀ n, w ((ι b.1).coeff n) < 1 := by
  constructor
  · intro h n
    have := congrArg (fun z : (IsLocalRing.ResidueField O)⸨X⸩ => z.coeff n) h
    simp only [polynomialIdentityEqIsLocalRing_20, HahnSeries.coeff_zero] at this
    exact (isLocalRingIff_6 hO _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  · intro h
    ext n
    rw [polynomialIdentityEqIsLocalRing_20, HahnSeries.coeff_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((isLocalRingIff_6 hO _).2 (h n))

include hB in
theorem cardEqPow (c : F) (hc : w c ≤ 1) {b : regularOff j} (hb : b ∈ B) : c • b ∈ B := by
  rw [hB] at hb ⊢
  intro m
  rw [smulEqMatrix, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) hc).trans (hb m)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
include hO in
theorem oneStrictBound_68 (hϖ : Irreducible ϖ) : w ϖ.1 < 1 :=
  (isLocalRingIff_6 hO ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)

include hO hB in
theorem bMembership_17 (hϖ : Irreducible ϖ) {b : regularOff j} (hb : b ∈ B)
    (h0 : polynomialIdentity hO hB ⟨b, hb⟩ = 0) : (ϖ.1)⁻¹ • b ∈ B := by
  refine submoduleMembership_105 B hB _ b fun m => ?_
  have hm := (isLocalRingIff_6 hO ⟨(ι b).coeff m, (hO _).2 ((hB b).1 hb m)⟩).2
    ((aevalAevalEqZero hO hB ⟨b, hb⟩).1 h0 m)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have e : (ι b).coeff m = y.1 * ϖ.1 := (congrArg Subtype.val hy).symm
  rw [e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) ((hO _).1 y.2)

include hO hB in
theorem oneLeIdeal (hϖ : Irreducible ϖ)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤) (a : regularOff j) :
    ∃ m : ℕ, (ϖ.1 ^ m) • a ∈ B := by
  have finrankEqSubmodule : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (oneStrictBound_68 hO hϖ).le
  have ha : a ∈ Submodule.span F (B : Set (regularOff j)) := hspanImpl ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact B.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    have e : ϖ.1 ^ (m + m') • (x + y) = ϖ.1 ^ m' • (ϖ.1 ^ m • x) + ϖ.1 ^ m • (ϖ.1 ^ m' • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m' m]
    rw [e]
    exact B.add_mem (cardEqPow hB _ (finrankEqSubmodule _) hm) (cardEqPow hB _ (finrankEqSubmodule _) hm')
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    by_cases hc : w c ≤ 1
    · refine ⟨m, ?_⟩
      rw [smul_comm]
      exact cardEqPow hB _ hc hm
    · have c0 : c ≠ 0 := fun e => hc (by rw [e, map_zero]; exact zero_le_one)
      have ci : c⁻¹ ∈ O := (hO _).2 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc)))
      have hInvNeZeroDistinct_2 : (⟨c⁻¹, ci⟩ : O) ≠ 0 := fun e => inv_ne_zero c0 (congrArg Subtype.val e)
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hInvNeZeroDistinct_2 hϖ
      have hu' : c⁻¹ = (u : O).1 * ϖ.1 ^ k := congrArg Subtype.val hu
      have u0 : (u : O).1 ≠ 0 := fun e => by
        rw [e, zero_mul] at hu'; exact inv_ne_zero c0 hu'
      refine ⟨m + k, ?_⟩
      have e : ϖ.1 ^ (m + k) • (c • x) = ((u : O).1)⁻¹ • (ϖ.1 ^ m • x) := by
        rw [smul_smul, smul_smul]
        congr 1
        have : c = ((u : O).1 * ϖ.1 ^ k)⁻¹ := by rw [← hu', inv_inv]
        have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
        rw [this, pow_add]
        field_simp
      rw [e]
      refine cardEqPow hB _ ?_ hm
      have hu1 : ((u⁻¹ : Oˣ) : O).1 = ((u : O).1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl)
      rw [← hu1]
      exact (hO _).1 ((u⁻¹ : Oˣ) : O).2

include hO hB in
theorem fMemSubring (hϖ : Irreducible ϖ)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤) {a d : regularOff j} (hd : d ∈ B)
    (hd0Impl : polynomialIdentity hO hB ⟨d, hd⟩ ≠ 0) (sumBound : a * d ∈ B) : a ∈ B := by
  classical
  have ex := oneLeIdeal hO hB hϖ hspanImpl a
  obtain ⟨m, hm, hminImpl⟩ : ∃ m, ϖ.1 ^ m • a ∈ B ∧ ∀ k < m, ϖ.1 ^ k • a ∉ B :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have finrankEqSubmodule : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (oneStrictBound_68 hO hϖ).le
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, pow_zero, one_smul] at hm
    exact hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hb0Impl : polynomialIdentity hO hB ⟨_, hm⟩ ≠ 0 := by
    intro h0
    have := bMembership_17 hO hB hϖ hm h0
    rw [smul_smul, pow_succ, mul_comm (ϖ.1 ^ k), ← mul_assoc, inv_mul_cancel₀ p0, one_mul] at this
    exact hminImpl k (by omega) this
  refine absurd ?_ (mul_ne_zero hb0Impl hd0Impl)
  rw [← map_mul]
  have e : (⟨_, hm⟩ * ⟨d, hd⟩ : B) = ⟨ϖ.1 ^ (k + 1) • (a * d), cardEqPow hB _ (finrankEqSubmodule _) sumBound⟩ :=
    Subtype.ext (smul_mul_assoc _ _ _)
  rw [e, aevalAevalEqZero]
  intro n
  rw [smulEqMatrix, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
  calc w ϖ.1 ^ (k + 1) * w ((ι (a * d)).coeff n) ≤ w ϖ.1 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left ((hB _).1 sumBound n) (pow_nonneg (w.nonneg _) _)
    _ < 1 := by
        rw [mul_one]; exact pow_lt_one₀ (w.nonneg _) (oneStrictBound_68 hO hϖ) (by omega)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem polynomialIdentityNeZero_4 {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B) (hb0Impl : polynomialIdentity hO hB ⟨b, hb⟩ ≠ 0)
    (hd0Impl : polynomialIdentity hO hB ⟨d, hd⟩ ≠ 0) : polynomialIdentity hO hB ⟨b * d, B.mul_mem hb hd⟩ ≠ 0 := by
  change polynomialIdentity hO hB (⟨b, hb⟩ * ⟨d, hd⟩) ≠ 0
  rw [map_mul]
  exact mul_ne_zero hb0Impl hd0Impl

include hO hB in
theorem toExtLeMatrix (hϖ : Irreducible ϖ) (hι : Function.Injective ι) {b : regularOff j} (hb : b ∈ B)
    (b0Impl : b ≠ 0) : ∃ (k : ℕ) (b' : regularOff j) (hb' : b' ∈ B), polynomialIdentity hO hB ⟨b', hb'⟩ ≠ 0 ∧
      b = ϖ.1 ^ k • b' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (ι b).coeff n ≠ 0 := by
    by_contra! h
    exact b0Impl (hι (by rw [map_zero]; ext n; rw [h n, HahnSeries.coeff_zero]))
  have hpos : 0 < w ((ι b).coeff n) := w.pos hn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (oneStrictBound_68 hO hϖ)
  let P : ℕ → Prop := fun k => ∃ b' ∈ B, b = ϖ.1 ^ k • b'
  have bound : ∀ k, P k → k < N := fun k ⟨b', hb', e⟩ => by
    by_contra! hk
    have h1 : w ((ι b).coeff n) ≤ w ϖ.1 ^ k := by
      rw [e, smulEqMatrix, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) ((hB _).1 hb' n)
    have h2 : w ϖ.1 ^ k ≤ w ϖ.1 ^ N :=
      pow_le_pow_of_le_one (w.nonneg _) (oneStrictBound_68 hO hϖ).le hk
    exact absurd (h1.trans h2) (not_le.2 hN)
  have P0 : P 0 := ⟨b, hb, by rw [pow_zero, one_smul]⟩
  obtain ⟨b', hb', e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) P0
  refine ⟨_, b', hb', fun h0 => ?_, e⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have colIdentityMemValuationSubring : P (Nat.findGreatest P N + 1) := ⟨_, bMembership_17 hO hB hϖ hb' h0, by
    rw [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ p0, mul_one]; exact e⟩
  have := Nat.le_findGreatest (bound _ colIdentityMemValuationSubring).le colIdentityMemValuationSubring
  omega

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem algebraMapIdentity_303 (r : F) (x : regularOff j) :
    ((r • x : regularOff j) : F⸨X⸩) = algebraMap F F⸨X⸩ r * x := by
  rw [Algebra.smul_def]
  rfl

omit [IsDiscreteValuationRing O] in
theorem polynomialIdentityNeZero_5 : polynomialIdentity hO hB ⟨1, B.one_mem⟩ ≠ 0 := by
  change polynomialIdentity hO hB 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

def PolynomialMvPolynomialCondition_26 (f : K) : Prop := ∃ (b d : regularOff j) (_ : b ∈ B) (hd : d ∈ B),
  polynomialIdentity hO hB ⟨d, hd⟩ ≠ 0 ∧ j f * d = b

def valuationSubringInProof_29 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (hValuationIdentity : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j) :
    ValuationSubring K where
  carrier := {f | PolynomialMvPolynomialCondition_26 hO hB f}
  mul_mem' := by
    rintro f f' ⟨b, d, hb, hd, hd0Impl, e⟩ ⟨b', d', hb', hd', hAlgebraMapNeIsFractionRing, e'⟩
    refine ⟨b * b', d * d', B.mul_mem hb hb', B.mul_mem hd hd',
      polynomialIdentityNeZero_4 hO hB hd hd' hd0Impl hAlgebraMapNeIsFractionRing, ?_⟩
    simp only [map_mul, MulMemClass.coe_mul]
    rw [← e, ← e']
    ring
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, polynomialIdentityNeZero_5 hO hB, by simp⟩
  add_mem' := by
    rintro f f' ⟨b, d, hb, hd, hd0Impl, e⟩ ⟨b', d', hb', hd', hAlgebraMapNeIsFractionRing, e'⟩
    refine ⟨b * d' + b' * d, d * d', B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd),
      B.mul_mem hd hd', polynomialIdentityNeZero_4 hO hB hd hd' hd0Impl hAlgebraMapNeIsFractionRing, ?_⟩
    simp only [map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← e, ← e']
    ring
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, polynomialIdentityNeZero_5 hO hB, by simp⟩
  neg_mem' := by
    rintro f ⟨b, d, hb, hd, hd0Impl, e⟩
    refine ⟨-b, d, B.neg_mem hb, hd, hd0Impl, ?_⟩
    simp only [map_neg, NegMemClass.coe_neg]
    rw [← e]
    ring
  mem_or_inv_mem' := by
    intro f
    by_cases pairIdentity : f = 0
    · exact Or.inl ⟨0, 1, B.zero_mem, B.one_mem, polynomialIdentityNeZero_5 hO hB, by simp [pairIdentity]⟩
    obtain ⟨c, c0, hc, hcf⟩ := hValuationIdentity f
    have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    have finrankEqSubmodule : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
      rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (oneStrictBound_68 hO hϖ).le
    have P0 : algebraMap F F⸨X⸩ ϖ.1 ≠ 0 := (map_ne_zero _).2 p0
    have castGtNeZero : j f ≠ 0 := (map_ne_zero _).2 pairIdentity
    have hMapNeZeroDistinct_14 : j c ≠ 0 := (map_ne_zero _).2 c0
    obtain ⟨m₁, h₁⟩ := oneLeIdeal hO hB hϖ hspanImpl ⟨j c, hc⟩
    obtain ⟨m₂, h₂⟩ := oneLeIdeal hO hB hϖ hspanImpl ⟨j (c * f), hcf⟩
    have hd₀ : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact cardEqPow hB _ (finrankEqSubmodule _) h₁
    have hb₀ : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact cardEqPow hB _ (finrankEqSubmodule _) h₂
    have hSubalgebraDistinct_6 : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [algebraMapIdentity_303] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0)) hMapNeZeroDistinct_14 this
    have hSubalgebraDistinct_5 : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [algebraMapIdentity_303] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0))
        ((map_ne_zero _).2 (mul_ne_zero c0 pairIdentity)) this
    obtain ⟨k, d', hd', hHdIdentity, mvPolynomialInProof_20⟩ := toExtLeMatrix hO hB hϖ hι hd₀ hSubalgebraDistinct_6
    obtain ⟨l, b', hb', hMaxEqLeMaxRight, evalIdentity⟩ := toExtLeMatrix hO hB hϖ hι hb₀ hSubalgebraDistinct_5
    have hSubtypeIdentity_3 := congrArg Subtype.val mvPolynomialInProof_20
    have eb' := congrArg Subtype.val evalIdentity
    rw [algebraMapIdentity_303, algebraMapIdentity_303] at hSubtypeIdentity_3 eb'
    simp only [map_pow] at hSubtypeIdentity_3 eb'
    have E : j f * ((algebraMap F F⸨X⸩ ϖ.1) ^ k * d') = (algebraMap F F⸨X⸩ ϖ.1) ^ l * b' := by
      rw [← hSubtypeIdentity_3, ← eb', add_comm m₂ m₁, map_mul]
      ring
    rcases le_or_gt k l with existsDenCast | existsDenCast
    · obtain ⟨t, rfl⟩ : ∃ t, l = k + t := ⟨l - k, by omega⟩
      refine Or.inl ⟨ϖ.1 ^ t • b', d', cardEqPow hB _ (finrankEqSubmodule _) hb', hd', hHdIdentity, ?_⟩
      rw [algebraMapIdentity_303, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero k P0)
      rw [pow_add] at E
      linear_combination E
    · obtain ⟨t, rfl⟩ : ∃ t, k = l + t := ⟨k - l, by omega⟩
      refine Or.inr ⟨ϖ.1 ^ t • d', b', cardEqPow hB _ (finrankEqSubmodule _) hd', hb', hMaxEqLeMaxRight, ?_⟩
      rw [algebraMapIdentity_303, map_pow, map_inv₀, inv_mul_eq_iff_eq_mul₀ castGtNeZero]
      apply mul_left_cancel₀ (pow_ne_zero l P0)
      rw [pow_add] at E
      linear_combination -E

include hO hB in
theorem valuationSubringIff_23 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (hValuationIdentity : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j)
    (f : K) (a : regularOff j) (e : j f = a) : a ∈ B ↔ f ∈ valuationSubringInProof_29 hO hB hϖ hι hspanImpl hValuationIdentity := by
  constructor
  · intro ha
    exact ⟨a, 1, ha, B.one_mem, polynomialIdentityNeZero_5 hO hB, by simp [e]⟩
  · rintro ⟨b, d, hb, hd, hd0Impl, e'⟩
    refine fMemSubring hO hB hϖ hspanImpl hd hd0Impl ?_
    have : a * d = b := Subtype.ext (by rw [MulMemClass.coe_mul, ← e, e'])
    rw [this]
    exact hb

omit [IsDiscreteValuationRing O] in
include hB in
theorem algebraMapIffValuation_3 (c : F) : algebraMap F (regularOff j) c ∈ B ↔ w c ≤ 1 := by
  rw [hB, ι.commutes, MilnorWood.GenusImpl.algebraMapEqHahnSeries]
  constructor
  · intro h
    simpa using h 0
  · intro h m
    by_cases hm : m = 0
    · subst hm; simpa using h
    · rw [HahnSeries.coeff_single_of_ne hm, map_zero]
      exact zero_le_one

include hO hB in
theorem algebraMapIff_44 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (hValuationIdentity : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j) (c : F) :
    algebraMap F K c ∈ valuationSubringInProof_29 hO hB hϖ hι hspanImpl hValuationIdentity ↔ w c ≤ 1 := by
  rw [← valuationSubringIff_23 hO hB hϖ hι hspanImpl hValuationIdentity _ (algebraMap F (regularOff j) c)
    (j.commutes c), algebraMapIffValuation_3 hB]

end

section
open IsLocalRing
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem polynomialIdentityEqAlgebraMap_2 (c : O) (hc : algebraMap F (regularOff j) c.1 ∈ B) :
    polynomialIdentity hO hB ⟨_, hc⟩ = algebraMap (ResidueField O) (ResidueField O)⸨X⸩ (residue O c) := by
  have e : ∀ n, (ι (algebraMap F (regularOff j) c.1)).coeff n = (HahnSeries.single 0 c.1).coeff n :=
    fun n => by rw [ι.commutes, MilnorWood.GenusImpl.algebraMapEqHahnSeries]
  rw [MilnorWood.GenusImpl.algebraMapEqHahnSeries]
  ext n
  rw [polynomialIdentityEqIsLocalRing_20]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same]
    exact congrArg (residue O) (Subtype.ext (by
      show (ι (algebraMap F _ c.1)).coeff 0 = c.1
      rw [e, HahnSeries.coeff_single_same]))
  · rw [HahnSeries.coeff_single_of_ne hn]
    refine (congrArg (residue O) (Subtype.ext ?_)).trans (map_zero _)
    show (ι (algebraMap F _ c.1)).coeff n = 0
    rw [e, HahnSeries.coeff_single_of_ne hn]

def subalgebraResidueField : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  toSubsemiring := (polynomialIdentity hO hB).rangeS
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨⟨_, (algebraMapIffValuation_3 hB c.1).2 ((hO _).1 c.2)⟩, polynomialIdentityEqAlgebraMap_2 hO hB c _⟩

def intermediateFieldResidueField : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ :=
  IntermediateField.adjoin (ResidueField O) (Set.range (polynomialIdentity hO hB))

instance instResidueField : Algebra (ResidueField O) (intermediateFieldResidueField hO hB) :=
  (intermediateFieldResidueField hO hB).algebra

open Classical in
def residueFieldInProof_5 (f : K) : (ResidueField O)⸨X⸩ :=
  if h : PolynomialMvPolynomialCondition_26 hO hB f then
    polynomialIdentity hO hB ⟨h.choose, h.choose_spec.choose_spec.choose⟩ /
      polynomialIdentity hO hB ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose⟩
  else 0

theorem residueFieldEqPolynomialIdentity_2 {f : K} {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B)
    (hd0Impl : polynomialIdentity hO hB ⟨d, hd⟩ ≠ 0) (e : j f * d = b) :
    residueFieldInProof_5 hO hB f = polynomialIdentity hO hB ⟨b, hb⟩ / polynomialIdentity hO hB ⟨d, hd⟩ := by
  have h : PolynomialMvPolynomialCondition_26 hO hB f := ⟨b, d, hb, hd, hd0Impl, e⟩
  rw [residueFieldInProof_5, dif_pos h]
  obtain ⟨hb₁, hd₁, hMemEqualizer_2, e₁⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff hMemEqualizer_2 hd0Impl, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change h.choose * d = b * h.choose_spec.choose
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
  linear_combination (-(d : F⸨X⸩)) * e₁ + ((h.choose_spec.choose : regularOff j) : F⸨X⸩) * e

theorem polynomialIdentityIdentity_56 {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B) :
    polynomialIdentity hO hB ⟨b * d, B.mul_mem hb hd⟩ = polynomialIdentity hO hB ⟨b, hb⟩ * polynomialIdentity hO hB ⟨d, hd⟩ := by
  exact (polynomialIdentity hO hB).map_mul ⟨b, hb⟩ ⟨d, hd⟩

theorem polynomialIdentityIdentity_61 {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B) :
    polynomialIdentity hO hB ⟨b + d, B.add_mem hb hd⟩ = polynomialIdentity hO hB ⟨b, hb⟩ + polynomialIdentity hO hB ⟨d, hd⟩ := by
  exact (polynomialIdentity hO hB).map_add ⟨b, hb⟩ ⟨d, hd⟩

theorem polynomialIdentityEqZero_12 : polynomialIdentity hO hB ⟨0, B.zero_mem⟩ = 0 := map_zero _

theorem polynomialIdentityEqOne_2 : polynomialIdentity hO hB ⟨1, B.one_mem⟩ = 1 := map_one _

variable [IsDiscreteValuationRing O] {ϖ : O}

def isLocalRingResidueField (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (hValuationIdentity : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j) :
    valuationSubringInProof_29 hO hB hϖ hι hspanImpl hValuationIdentity →+* intermediateFieldResidueField hO hB where
  toFun f := ⟨residueFieldInProof_5 hO hB f.1, by
    obtain ⟨b, d, hb, hd, hd0Impl, e⟩ := f.2
    rw [residueFieldEqPolynomialIdentity_2 hO hB hb hd hd0Impl e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change residueFieldInProof_5 hO hB 1 = 1
    rw [residueFieldEqPolynomialIdentity_2 hO hB B.one_mem B.one_mem (polynomialIdentityNeZero_5 hO hB) (by simp), polynomialIdentityEqOne_2, div_one])
  map_mul' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, hd0Impl, e⟩ := f.2
    obtain ⟨b', d', hb', hd', hAlgebraMapNeIsFractionRing, e'⟩ := f'.2
    change residueFieldInProof_5 hO hB (f.1 * f'.1) = residueFieldInProof_5 hO hB f.1 * residueFieldInProof_5 hO hB f'.1
    rw [residueFieldEqPolynomialIdentity_2 hO hB hb hd hd0Impl e, residueFieldEqPolynomialIdentity_2 hO hB hb' hd' hAlgebraMapNeIsFractionRing e',
      residueFieldEqPolynomialIdentity_2 hO hB (B.mul_mem hb hb') (B.mul_mem hd hd') (polynomialIdentityNeZero_4 hO hB hd hd' hd0Impl hAlgebraMapNeIsFractionRing)
        (by rw [map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, ← e, ← e']; ring),
      polynomialIdentityIdentity_56 hO hB hb hb', polynomialIdentityIdentity_56 hO hB hd hd', div_mul_div_comm])
  map_zero' := Subtype.ext (by
    change residueFieldInProof_5 hO hB 0 = 0
    rw [residueFieldEqPolynomialIdentity_2 hO hB B.zero_mem B.one_mem (polynomialIdentityNeZero_5 hO hB) (by simp), polynomialIdentityEqZero_12, zero_div])
  map_add' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, hd0Impl, e⟩ := f.2
    obtain ⟨b', d', hb', hd', hAlgebraMapNeIsFractionRing, e'⟩ := f'.2
    change residueFieldInProof_5 hO hB (f.1 + f'.1) = residueFieldInProof_5 hO hB f.1 + residueFieldInProof_5 hO hB f'.1
    rw [residueFieldEqPolynomialIdentity_2 hO hB hb hd hd0Impl e, residueFieldEqPolynomialIdentity_2 hO hB hb' hd' hAlgebraMapNeIsFractionRing e',
      residueFieldEqPolynomialIdentity_2 hO hB (B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd)) (B.mul_mem hd hd')
        (polynomialIdentityNeZero_4 hO hB hd hd' hd0Impl hAlgebraMapNeIsFractionRing)
        (by rw [map_add, AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul,
          MulMemClass.coe_mul, ← e, ← e']; ring),
      polynomialIdentityIdentity_61 hO hB (B.mul_mem hb hd') (B.mul_mem hb' hd), polynomialIdentityIdentity_56 hO hB hb hd',
      polynomialIdentityIdentity_56 hO hB hb' hd, polynomialIdentityIdentity_56 hO hB hd hd', div_add_div _ _ hd0Impl hAlgebraMapNeIsFractionRing,
      mul_comm (polynomialIdentity hO hB ⟨d, hd⟩) (polynomialIdentity hO hB ⟨b', hb'⟩)])

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem polynomialIdentityIff_5 (x : (ResidueField O)⸨X⸩) : x ∈ intermediateFieldResidueField hO hB ↔
    ∃ b d : B, polynomialIdentity hO hB d ≠ 0 ∧ x = polynomialIdentity hO hB b / polynomialIdentity hO hB d ∨ x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have le : Algebra.adjoin (ResidueField O) (Set.range (polynomialIdentity hO hB)) ≤ subalgebraResidueField hO hB :=
      Algebra.adjoin_le fun _ h => h
    obtain ⟨b, rfl⟩ := le hr
    obtain ⟨d, rfl⟩ := le hs
    by_cases hd : polynomialIdentity hO hB d = 0
    · exact ⟨b, d, Or.inr (by rw [e, hd, div_zero])⟩
    · exact ⟨b, d, Or.inl ⟨hd, e⟩⟩
  · rintro ⟨b, d, (⟨-, rfl⟩ | rfl)⟩
    · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · exact zero_mem _

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem polynomialIdentityEqOrder {b : B} (h1 : (ι b.1).leadingCoeff = 1) :
    (polynomialIdentity hO hB b).order = (ι b.1).order ∧ (polynomialIdentity hO hB b).coeff (ι b.1).order = 1 := by
  have c1 : (polynomialIdentity hO hB b).coeff (ι b.1).order = 1 := by
    rw [polynomialIdentityEqIsLocalRing_20]
    have : (⟨(ι b.1).coeff (ι b.1).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 1 :=
      Subtype.ext (by rw [HahnSeries.leadingCoeff_eq] at h1; exact h1)
    rw [this, map_one]
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c1]; exact one_ne_zero)) ?_, c1⟩
  have tendstoGtAtTop : polynomialIdentity hO hB b ≠ 0 := fun e => by
    rw [e, HahnSeries.coeff_zero] at c1; exact zero_ne_one c1
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro e
  have := mt HahnSeries.coeff_order_eq_zero.1 tendstoGtAtTop
  rw [polynomialIdentityEqIsLocalRing_20] at this
  apply this
  have : (⟨(ι b.1).coeff (polynomialIdentity hO hB b).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 0 :=
    Subtype.ext e
  rw [this, map_zero]

variable (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
  (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤)
  (hValuationIdentity : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j)

include hϖ hι hspanImpl hValuationIdentity in
theorem zModEqMulVec {f : K} {a : regularOff j} (ha : a ∈ B) (e : j f = a)
    (hf : f ∈ valuationSubringInProof_29 hO hB hϖ hι hspanImpl hValuationIdentity) :
    ((isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity ⟨f, hf⟩ : intermediateFieldResidueField hO hB) : (ResidueField O)⸨X⸩) =
      polynomialIdentity hO hB ⟨a, ha⟩ := by
  change residueFieldInProof_5 hO hB f = _
  rw [residueFieldEqPolynomialIdentity_2 hO hB ha B.one_mem (polynomialIdentityNeZero_5 hO hB) (by simp [e]), polynomialIdentityEqOne_2, div_one]

include hϖ hι hspanImpl hValuationIdentity in
theorem surjectiveInProof_15 (hreg : ∀ y : regularOff j, ∃ f : K, j f = y) :
    Function.Surjective (isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, h | rfl⟩ := (polynomialIdentityIff_5 hO hB x).1 hx
  · obtain ⟨hd0Impl, rfl⟩ := h
    obtain ⟨fb, evalIdentity⟩ := hreg b.1
    obtain ⟨fd, mvPolynomialInProof_20⟩ := hreg d.1
    have d0 : (d.1 : F⸨X⸩) ≠ 0 := fun e0 => hd0Impl (by
      have : d = 0 := Subtype.ext (Subtype.ext e0)
      rw [this, map_zero])
    have e : j (fb / fd) * d.1 = b.1 := by
      rw [map_div₀, evalIdentity, mvPolynomialInProof_20, div_mul_cancel₀ _ d0]
    have hf : fb / fd ∈ valuationSubringInProof_29 hO hB hϖ hι hspanImpl hValuationIdentity := ⟨b.1, d.1, b.2, d.2, hd0Impl, e⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    change residueFieldInProof_5 hO hB (fb / fd) = _
    rw [residueFieldEqPolynomialIdentity_2 hO hB b.2 d.2 hd0Impl e]
  · exact ⟨0, Subtype.ext (by rw [map_zero]; rfl)⟩

include hϖ hι hspanImpl hValuationIdentity in
theorem hspanEqAlgebraMap :
    isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity '' {f | f.1 ∈ (algebraMap F K).range} =
      (algebraMap (ResidueField O) (intermediateFieldResidueField hO hB)).range := by
  ext x
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨c, rfl⟩, rfl⟩
    have hc : w c ≤ 1 := (algebraMapIff_44 hO hB hϖ hι hspanImpl hValuationIdentity c).1 hf
    refine ⟨residue O ⟨c, (hO c).2 hc⟩, Subtype.ext ?_⟩
    rw [zModEqMulVec hO hB hϖ hι hspanImpl hValuationIdentity ((algebraMapIffValuation_3 hB c).2 hc) (j.commutes c) hf,
      polynomialIdentityEqAlgebraMap_2 hO hB ⟨c, (hO c).2 hc⟩]
    rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective r
    have hc : w c.1 ≤ 1 := (hO _).1 c.2
    have hf := (algebraMapIff_44 hO hB hϖ hι hspanImpl hValuationIdentity c.1).2 hc
    refine ⟨⟨_, hf⟩, ⟨c.1, rfl⟩, Subtype.ext ?_⟩
    rw [zModEqMulVec hO hB hϖ hι hspanImpl hValuationIdentity ((algebraMapIffValuation_3 hB c.1).2 hc) (j.commutes _) hf,
      polynomialIdentityEqAlgebraMap_2 hO hB c]
    rfl

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem intermediateFieldSubsetAdjoin_2 :
    Field.LaurentSeriesOrderTheory.SubringClosureCondition (intermediateFieldResidueField hO hB).val (subalgebraResidueField hO hB) := by
  refine ⟨fun y hy => ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
  obtain ⟨b, d, h | h⟩ := (polynomialIdentityIff_5 hO hB f.1).1 f.2
  · obtain ⟨hd0Impl, e⟩ := h
    refine ⟨polynomialIdentity hO hB d, ⟨d, rfl⟩, hd0Impl, ?_⟩
    change polynomialIdentity hO hB d * f.1 ∈ subalgebraResidueField hO hB
    rw [e, mul_div_cancel₀ _ hd0Impl]
    exact ⟨b, rfl⟩
  · refine ⟨1, (subalgebraResidueField hO hB).one_mem, one_ne_zero, ?_⟩
    change 1 * f.1 ∈ subalgebraResidueField hO hB
    rw [h, mul_zero]
    exact (subalgebraResidueField hO hB).zero_mem

end

section
open IsLocalRing

set_option maxHeartbeats 800000 in
theorem existsValuationSubring_6 [NumberField F] (before : IndependentGeneratorDimensionData) (single : OrderTranscendentalCondition)
    {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] (hg : 0 < g) (hgen : AlgebraMapRangeCondition F K g) (ht : ∃ t, (j t).order = 1)
    (h : IsDisc g w ι μ) (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (cardLeDistBound : DiscFormComparison.OrderEncardCondition g (subalgebraResidueField hO hB)) (normal : IsIntegrallyClosed (subalgebraResidueField hO hB)) :
    ∃ (V : ValuationSubring K) (φ : V), OrderCondition g w j φ ∧
      ∀ f (a : regularOff j), j f = a.1 → (a ∈ B ↔ f ∈ V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pl := before.haveIPrime F K g j hgen ht
  have gp := before.cardLeDistBound F K g j hgen ht
  have hreg : ∀ y : regularOff j, ∃ f : K, j f = y := fun y => by
    obtain ⟨f, -, e⟩ := (pl.1 y).1 y.2
    exact ⟨f, e⟩
  have hValuationIdentity : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j :=
    fun f => by
    obtain ⟨c, c0, hc, hcf⟩ := gp.2.2 f
    exact ⟨c, c0, (pl.1 _).2 ⟨c, hc, rfl⟩, (pl.1 _).2 ⟨_, hcf, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro x y e
    by_contra hNeInProof
    have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
    have lead := (h.2.1 (x - y)).2
    rw [z, HahnSeries.leadingCoeff_zero] at lead
    have hxy : (x - y).1 ≠ 0 := fun e0 => hNeInProof (sub_eq_zero.1 (Subtype.ext e0))
    exact mul_ne_zero (zpow_ne_zero _ h.1)
      ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm
  obtain ⟨a, ha, ord, lead⟩ := orderEqLeadingCoeff_5 hg h B hB (2 * g) le_rfl
  obtain ⟨toOverBaseChange, hoff, hBefore⟩ := (pl.1 a.1).1 a.2
  have hφ : toOverBaseChange ∈ valuationSubringInProof_29 hO hB hϖ hι hspanImpl hValuationIdentity :=
    (valuationSubringIff_23 hO hB hϖ hι hspanImpl hValuationIdentity toOverBaseChange a hBefore).1 ha
  have hOrderEqMul : (j toOverBaseChange).order = -((2 * g : ℕ) : ℤ) := by
    rw [hBefore, ← (h.2.1 a).1, ord]
  refine ⟨valuationSubringInProof_29 hO hB hϖ hι hspanImpl hValuationIdentity, ⟨toOverBaseChange, hφ⟩, ⟨?_, hoff, by rw [hOrderEqMul]; omega⟩,
    fun f a' e => valuationSubringIff_23 hO hB hϖ hι hspanImpl hValuationIdentity f a' e⟩
  have R := before.dimensionInProof_160 (ResidueField O) (intermediateFieldResidueField hO hB) g (intermediateFieldResidueField hO hB).val
    (subalgebraResidueField hO hB) cardLeDistBound normal (intermediateFieldSubsetAdjoin_2 hO hB)
  have hElimIdentity_5 := zModEqMulVec hO hB hϖ hι hspanImpl hValuationIdentity ha hBefore hφ
  have hHspanIdentity : ((intermediateFieldResidueField hO hB).val (isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity ⟨toOverBaseChange, hφ⟩)).order =
      -((2 * g : ℕ) : ℤ) := by
    change ((isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity ⟨toOverBaseChange, hφ⟩ : intermediateFieldResidueField hO hB) :
      (ResidueField O)⸨X⸩).order = _
    rw [hElimIdentity_5, (polynomialIdentityEqOrder hO hB (b := ⟨a, ha⟩) lead).1, ord]
  have inrAevalIff := before.haveIPrime (ResidueField O) (intermediateFieldResidueField hO hB) g (intermediateFieldResidueField hO hB).val R.1 R.2.1
  have hSdiffSubsetIdentity : Field.ValuationSubringAlgebraMapCondition (intermediateFieldResidueField hO hB).val (isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity ⟨toOverBaseChange, hφ⟩) := by
    have mem : (intermediateFieldResidueField hO hB).val (isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity ⟨toOverBaseChange, hφ⟩) ∈
        regularOff (intermediateFieldResidueField hO hB).val := by
      rw [R.2.2]
      change ((isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity ⟨toOverBaseChange, hφ⟩ : intermediateFieldResidueField hO hB) :
        (ResidueField O)⸨X⸩) ∈ subalgebraResidueField hO hB
      rw [hElimIdentity_5]
      exact ⟨_, rfl⟩
    obtain ⟨f', hf', e'⟩ := (inrAevalIff.1 _).1 mem
    rwa [show f' = isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity ⟨toOverBaseChange, hφ⟩ from Subtype.ext e'] at hf'
  have s1 := single F K g j hgen ht toOverBaseChange (2 * g) hoff hOrderEqMul (by omega)
  have s2 := single (ResidueField O) (intermediateFieldResidueField hO hB) g (intermediateFieldResidueField hO hB).val R.1 R.2.1 _ (2 * g)
    hSdiffSubsetIdentity hHspanIdentity (by omega)
  refine ⟨ResidueField O, intermediateFieldResidueField hO hB, inferInstance, inferInstance, inferInstance,
    isLocalRingResidueField hO hB hϖ hι hspanImpl hValuationIdentity, fun c => algebraMapIff_44 hO hB hϖ hι hspanImpl hValuationIdentity c,
    surjectiveInProof_15 hO hB hϖ hι hspanImpl hValuationIdentity hreg, hspanEqAlgebraMap hO hB hϖ hι hspanImpl hValuationIdentity, R.1,
    ?_, s2.2.1.trans s1.2.1.symm⟩
  rintro ⟨c, hc⟩
  have e1 := congrArg (fun x : intermediateFieldResidueField hO hB => (x : (ResidueField O)⸨X⸩).order) hc
  rw [hElimIdentity_5, (polynomialIdentityEqOrder hO hB (b := ⟨a, ha⟩) lead).1, ord] at e1
  change (algebraMap (ResidueField O) (ResidueField O)⸨X⸩ c).order = _ at e1
  rw [MilnorWood.GenusImpl.algebraMapEqHahnSeries] at e1
  by_cases c0 : c = 0
  · rw [c0, HahnSeries.single_eq_zero, HahnSeries.order_zero] at e1
    omega
  · rw [HahnSeries.order_single c0] at e1
    omega

end

section
open IsLocalRing GenusImpl

set_option maxHeartbeats 800000 in
theorem isAdmissibleEqRange [NumberField F] (before : IndependentGeneratorDimensionData) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : AlgebraMapRangeCondition F K g) (ht : ∃ t, (j t).order = 1) (h : IsDisc g w ι μ)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤) :
    ∃ D : MvPolynomialPolynomialConstBallData O.toSubring g, D.IsAdmissibleImpl ∧ (D.map (algebraMap O.toSubring F)).ring = ι.range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have gp := before.cardLeDistBound F K g j hgen ht
  have hA : DiscFormComparison.OrderEncardCondition g ι.range := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (ι x).order ≤ 0
      rw [(h.2.1 x).1]
      exact gp.1.1 x.1 x.2
    · have : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -(k : ℤ)} =
          {k : ℕ | ∀ f ∈ regularOff j, f.order ≠ -(k : ℤ)} := by
        ext k
        constructor
        · intro H f hf
          have := H (ι ⟨f, hf⟩) ⟨_, rfl⟩
          rwa [(h.2.1 _).1] at this
        · rintro H _ ⟨x, rfl⟩
          change (ι x).order ≠ _
          rw [(h.2.1 x).1]
          exact H x.1 x.2
      rw [this]
      exact gp.1.2
  obtain ⟨C, hC, -, hCr⟩ := (before.cells.rootIff.extensionsInProof F g ι.range).1 hA.1 hA.2
  have : IsFractionRing O.toSubring F := (inferInstance : IsFractionRing O F)
  have : IsDiscreteValuationRing O.toSubring := (inferInstance : IsDiscreteValuationRing O)
  obtain ⟨D, hD, hDr, -⟩ := before.cells.model O.toSubring F g C hg hC (fun k hk => by
      obtain ⟨a, ord, lead, int⟩ := orderEqLeadingCoeff h hk
      refine ⟨ι a, hCr ▸ ⟨a, rfl⟩, ⟨?_, fun n hn => ?_⟩, fun n => ⟨⟨_, (hO _).2 (int n)⟩, rfl⟩⟩
      · rw [← ord, ← HahnSeries.leadingCoeff_eq, lead]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ord]; exact hn))
    (fun k _ => by
      obtain ⟨x, hx⟩ : C.f k ∈ ι.range := hCr ▸ Algebra.subset_adjoin ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := oneLeIdeal hO hB hϖ hspanImpl x
      refine ⟨ϖ.1 ^ m, pow_ne_zero _ fun e => hϖ.ne_zero (Subtype.ext e), fun n => ?_⟩
      have := (hB _).1 hm n
      rw [smulEqMatrix] at this
      refine ⟨⟨_, (hO _).2 ?_⟩, rfl⟩
      rw [← hx]
      exact this)
  exact ⟨D, hD, hDr.trans hCr⟩

end

section
open IsLocalRing GenusImpl
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

omit [Algebra F K] in
theorem coeffIdentity_384 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) (n : ℤ) :
    (toFunAdditive ρ y).coeff n = ρ (y.coeff n) := rfl

omit [Algebra F K] in
theorem coeffIdentityHahnSeriesEq {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) (y : R⸨X⸩) :
    toFunAdditive ρ (c • y) = ρ c • toFunAdditive ρ y := by
  ext n
  rw [coeffIdentity_384, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeffIdentity_384, smul_eq_mul,
    smul_eq_mul, map_mul]

omit [Algebra F K] in
theorem coeffDistinct_14 {R : Type} [CommRing R] (y : R⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hl
  simp only [Set.mem_Iic]
  omega

set_option maxHeartbeats 800000 in
include hO hB in
theorem liftIff_4 (before : IndependentGeneratorDimensionData) {D : MvPolynomialPolynomialConstBallData O.toSubring g}
    (hD : D.IsAdmissibleImpl) (hDr : (D.map (algebraMap O.toSubring F)).ring = ι.range) (y : O⸨X⸩) :
    y ∈ D.ring ↔ ∃ b : B, lift hO hB b = y := by
  have fromBlocksIdentity := before.cells.rootIff.genusInProof O.toSubring g D hD
  have boundedDegreeRename_2 := fromBlocksIdentity.2.2.2.2.2.1 F (algebraMap O.toSubring F)
  have bl' := before.cells.rootIff.genusInProof F g _ boundedDegreeRename_2.1
  constructor
  · intro hy
    have hm : toFunAdditive (algebraMap O.toSubring F) y ∈ ι.range := hDr ▸ boundedDegreeRename_2.2.2.2.1 y hy
    obtain ⟨x, hx⟩ := hm
    have hxB : x ∈ B := (hB x).2 fun n => by
      have e : (ι x).coeff n = (y.coeff n).1 := congrArg (fun z => HahnSeries.coeff z n) hx
      rw [e]
      exact (hO _).1 (y.coeff n).2
    refine ⟨⟨x, hxB⟩, ?_⟩
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) hx
  · rintro ⟨b, rfl⟩
    rw [fromBlocksIdentity.1]
    apply injectiveInProof_267 (algebraMap O.toSubring F) (fun x y e => Subtype.ext e)
    have hfin : (Function.support fun l : ℕ => (lift hO hB b).coeff (-(l : ℤ)) • D.f l).Finite :=
      (coeffDistinct_14 (lift hO hB b)).subset fun l hl h0 => hl (by
        show (lift hO hB b).coeff (-(l : ℤ)) • D.f l = 0
        rw [h0, zero_smul])
    rw [map_finsum _ hfin]
    have hι' : ι b.1 ∈ (D.map (algebraMap O.toSubring F)).ring := hDr ▸ ⟨b.1, rfl⟩
    change toFunAdditive O.subtype (lift hO hB b) = _
    rw [subtypeIdentity_15, (bl'.1 _).1 hι']
    refine finsum_congr fun l => ?_
    rw [coeffIdentityHahnSeriesEq]
    rfl

end

section
open IsLocalRing GenusImpl

omit [Algebra F K] in
theorem yMemS_3 {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {S : Subalgebra R L} : IsIntegrallyClosed S ↔
      ∀ y : L, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let i : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (g := Algebra.ofId S L)
    Subtype.val_injective
  have hi : Function.Injective i := i.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : i (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, i.commutes, i.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff i hi).1 (e ▸ hy))
    rw [← e, ← hc, i.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map i) ⟨a, a.2, ha0, ?_⟩⟩, hi (i.commutes _)⟩
    rw [map_div₀, i.commutes, i.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

omit [Algebra F K] in
theorem isIntegrallyClosedInProof_5 {k L : Type} [Field k] [Field L] (basis : MilnorWood.GenusImpl.IsAdmissibleCoeffCondition)
    (ρ : k →+* L)
    {C : MvPolynomialPolynomialConstBallData k g} (hC : C.IsAdmissibleImpl) (h : IsIntegrallyClosed (C.map ρ).ring) :
    IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 L ρ
  refine yMemS_3.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring :=
    ((toFunAdditive ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : toFunAdditive ρ y ∈ (C.map ρ).ring := yMemS_3.1 h _
    (hy.map_of_comp_eq φ (toFunAdditive ρ) (RingHom.ext fun _ => rfl))
    ⟨toFunAdditive ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (toFunAdditive ρ).injective ((((basis L g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((toFunAdditive ρ).toAddMonoidHom.map_finsum_of_preimage_zero
    (fun x hx => (map_eq_zero (toFunAdditive ρ)).1 hx) _).trans (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

end

section
open IsLocalRing GenusImpl
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

theorem injectiveInProof_181 (h : IsDisc g w ι μ) : Function.Injective ι := by
  intro x y e
  by_contra hNeInProof
  have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
  have lead := (h.2.1 (x - y)).2
  rw [z, HahnSeries.leadingCoeff_zero] at lead
  have hxy : (x - y).1 ≠ 0 := fun e0 => hNeInProof (sub_eq_zero.1 (Subtype.ext e0))
  exact mul_ne_zero (zpow_ne_zero _ h.1)
    ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm

include hO hB in
theorem liftEqAlgebraMap_2 (r : O.toSubring) :
    lift hO hB (algebraMap O.toSubring B r) = algebraMap O.toSubring (O.toSubring)⸨X⸩ r := by
  apply injectiveInProof_267 O.subtype Subtype.val_injective
  rw [subtypeIdentity_15]
  change ι (algebraMap F (regularOff j) r.1) = _
  rw [ι.commutes, MilnorWood.GenusImpl.algebraMapEqHahnSeries, MilnorWood.GenusImpl.algebraMapEqHahnSeries]
  ext n
  rw [coeffIdentity_384]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

set_option maxHeartbeats 800000 in
include hO hB in
theorem algebraMapEqAeval (before : IndependentGeneratorDimensionData) (hι : Function.Injective ι) {D : MvPolynomialPolynomialConstBallData O.toSubring g}
    (hD : D.IsAdmissibleImpl) (hDr : (D.map (algebraMap O.toSubring F)).ring = ι.range) :
    Nonempty (B ≃ₐ[O.toSubring] D.ring) := by
  have mem : ∀ b : B, lift hO hB b ∈ D.ring := fun b =>
    (liftIff_4 hO hB before hD hDr _).2 ⟨b, rfl⟩
  let f : B →ₐ[O.toSubring] D.ring :=
    { toFun := fun b => ⟨lift hO hB b, mem b⟩
      map_one' := Subtype.ext ((intermediateFieldInProof_36 hO hB).map_one)
      map_mul' := fun a b => Subtype.ext ((intermediateFieldInProof_36 hO hB).map_mul a b)
      map_zero' := Subtype.ext ((intermediateFieldInProof_36 hO hB).map_zero)
      map_add' := fun a b => Subtype.ext ((intermediateFieldInProof_36 hO hB).map_add a b)
      commutes' := fun r => Subtype.ext (liftEqAlgebraMap_2 hO hB r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b e => ?_, fun y => ?_⟩⟩
  · have e' : lift hO hB a = lift hO hB b := congrArg Subtype.val e
    have e'' := congrArg (toFunAdditive O.subtype) e'
    rw [subtypeIdentity_15, subtypeIdentity_15] at e''
    exact Subtype.ext (hι e'')
  · obtain ⟨b, hb⟩ := (liftIff_4 hO hB before hD hDr y.1).1 y.2
    exact ⟨b, Subtype.ext hb⟩

end

section
open IsLocalRing GenusImpl

set_option maxHeartbeats 800000 in
theorem isIntegrallyClosedInProof_9 [NumberField F] (before : IndependentGeneratorDimensionData) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : AlgebraMapRangeCondition F K g) (ht : ∃ t, (j t).order = 1) (h : IsDisc g w ι μ)
    (hspanImpl : Submodule.span F (B : Set (regularOff j)) = ⊤) [Algebra.Smooth O.toSubring B] :
    DiscFormComparison.OrderEncardCondition g (subalgebraResidueField hO hB) ∧ IsIntegrallyClosed (subalgebraResidueField hO hB) := by
  obtain ⟨D, hD, hDr⟩ := isAdmissibleEqRange before hO hB hg hgen ht h hspanImpl
  have hι := injectiveInProof_181 h
  have : IsLocalRing O.toSubring := (inferInstance : IsLocalRing O)
  obtain ⟨e⟩ := algebraMapEqAeval hO hB before hι hD hDr
  have smImpl : Algebra.Smooth O.toSubring D.ring := Algebra.Smooth.of_equiv e
  have cot := (before.cells.extensionsInProof_3 g).2 O.toSubring D hD smImpl
    (AlgebraicClosure (ResidueField O.toSubring))
    ((algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))).comp (residue O.toSubring))
  have fromBlocksIdentity := before.cells.rootIff.genusInProof O.toSubring g D hD
  have colIdentity := fromBlocksIdentity.2.2.2.2.2.1 (ResidueField O.toSubring) (residue O.toSubring)
  have hIsIntegrallyClosedIdentity : IsIntegrallyClosed (D.map (residue O.toSubring)).ring :=
    isIntegrallyClosedInProof_5 before.cells.rootIff.genusInProof
      (algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))) colIdentity.1 cot
  have hBeforeIdentity := (before.cells.rootIff.extensionsInProof (ResidueField O.toSubring) g
    (D.map (residue O.toSubring)).ring).2 _ colIdentity.1 rfl
  have eq : ((subalgebraResidueField hO hB : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩) :
      Set (ResidueField O)⸨X⸩) = ((D.map (residue O.toSubring)).ring : Set _) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact colIdentity.2.2.2.1 (lift hO hB b) ((liftIff_4 hO hB before hD hDr _).2 ⟨b, rfl⟩)
    · intro hx
      change x ∈ Algebra.adjoin _ _ at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (liftIff_4 hO hB before hD hDr (D.f l)).1
          (Algebra.subset_adjoin ⟨l, rfl⟩)
        refine ⟨b, ?_⟩
        change toFunAdditive (residue O) (lift hO hB b) = _
        rw [hb]
        rfl
      | algebraMap r => exact (subalgebraResidueField hO hB).algebraMap_mem r
      | add x y _ _ hx hy => exact (subalgebraResidueField hO hB).add_mem hx hy
      | mul x y _ _ hx hy => exact (subalgebraResidueField hO hB).mul_mem hx hy
  have submoduleSubfieldIdentity_10 : subalgebraResidueField hO hB = (D.map (residue O.toSubring)).ring := SetLike.coe_injective eq
  rw [submoduleSubfieldIdentity_10]
  exact ⟨⟨hBeforeIdentity.1, hBeforeIdentity.2.1⟩, hIsIntegrallyClosedIdentity⟩

end

end beforeSingle

theorem beforeSingle : GeneratorsConditionArithmetic_5 := by
  intro before single F K _ _ _ _ g w O j hO hgen ht hg ι μ B h hB hspanImpl hsmImpl
  obtain ⟨⟨isDiscreteValuationRingNeTop, fin⟩, -⟩ := before.dimensionInProof_15 F K w O ∅ g hO
  obtain ⟨cardLeDistBound, normal⟩ :=
    beforeSingle.isIntegrallyClosedInProof_9 (w := w.1) before hO hB hg hgen ht h hspanImpl
  exact beforeSingle.existsValuationSubring_6 (w := w.1) before single hO hB hg hgen ht h hspanImpl cardLeDistBound normal

end Arithmetic.SmoothCurve
