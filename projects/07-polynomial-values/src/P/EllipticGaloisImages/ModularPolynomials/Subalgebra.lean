module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplexEqAdd
public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity
public import P.EllipticGaloisImages.ModularPolynomials.HasSumAlgebraMapCondition
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

variable {l : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def rangeInProof_112 (l : ℕ) (x y z : R) (w : ℕ → R) : R :=
  (x ^ (l * (l - 1)) * y - z) * ∏ b ∈ Finset.range l, (y - x ^ (l - 1) * w b) +
    (y ^ l - x ^ (l * (l - 1)) * y) ^ 2

theorem rangeIdentity_294 {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x y z : R)
    (w : ℕ → R) :
    φ (rangeInProof_112 l x y z w) = rangeInProof_112 l (φ x) (φ y) (φ z) fun b ↦ φ (w b) := by
  simp [rangeInProof_112, map_prod]

def powerSeries_17 (R : Type*) [CommRing R] (c : ℕ → ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R)

def powerSeries_34 (c : ℕ → ℤ) (ζ : R) (l b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R) * ζ ^ (b * (n + l - 1))

theorem powerSeriesIdentity_42 (φ : R →+* S) (c : ℕ → ℤ) : PowerSeries.map φ (powerSeries_17 R c) = powerSeries_17 S c := by
  ext n; simp [powerSeries_17]

theorem powerSeriesIdentity_37 (φ : R →+* S) (c : ℕ → ℤ) (ζ : R) (l b : ℕ) :
    PowerSeries.map φ (powerSeries_34 c ζ l b) = powerSeries_34 c (φ ζ) l b := by
  ext n; simp [powerSeries_34]

theorem powerSeriesIdentity_26 (c : ℕ → ℤ) (l b : ℕ) : powerSeries_34 c (1 : R) l b = powerSeries_17 R c := by
  ext n; simp [powerSeries_34, powerSeries_17]

theorem rangeEqZero_23 (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    rangeInProof_112 l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  unfold rangeInProof_112
  rw [Finset.prod_const, Finset.card_range,
    ← frob (PowerSeries.expand l hl.ne_zero Y - PowerSeries.X ^ (l - 1) * Y),
    ← frob (PowerSeries.expand l hl.ne_zero Y)]
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  ring

end Algebra

section Disc

def subringPowerSeries_3 : Subring (PowerSeries ℂ) where
  carrier := {f | ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ _ := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
  add_mem' {f g} hf hg r h0 h1 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hf r h0 h1).add (hg r h0 h1))
    rw [map_add, ← add_mul]
    gcongr
    exact norm_add_le _ _
  neg_mem' {f} hf r h0 h1 := by simpa using hf r h0 h1
  mul_mem' {f g} hf hg r h0 h1 := by
    have key := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n) (g := fun n ↦ ‖PowerSeries.coeff n g‖ * r ^ n)
      (by simpa [abs_of_nonneg h0] using hf r h0 h1) (by simpa [abs_of_nonneg h0] using hg r h0 h1)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) key
    rw [PowerSeries.coeff_mul]
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖) * r ^ n := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
      _ = ∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * r ^ p.1 * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hp, pow_add]
          ring
      _ ≤ _ := Real.le_norm_self _

variable {u : ℂ}

theorem summablePowerSeries {f : PowerSeries ℂ} (hf : f ∈ subringPowerSeries_3)
    (hu : ‖u‖ < 1) : Summable fun n ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  simpa [norm_mul, norm_pow] using hf ‖u‖ (norm_nonneg u) hu

def subalgebraInProof_103 (u : ℂ) (hu : ‖u‖ < 1) : subringPowerSeries_3 →+* ℂ where
  toFun f := ∑' n, PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn]]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summablePowerSeries f.2 hu) (summablePowerSeries g.2 hu)]
    refine tsum_congr fun n ↦ ?_
    rw [MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (summablePowerSeries f.2 hu).of_norm.tsum_add
      (summablePowerSeries g.2 hu).of_norm]
    refine tsum_congr fun n ↦ ?_
    simp [add_mul]

theorem hasSumPowerSeries_3 (hu : ‖u‖ < 1) (f : subringPowerSeries_3) :
    HasSum (fun n ↦ PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n) (subalgebraInProof_103 u hu f) :=
  (summablePowerSeries f.2 hu).of_norm.hasSum

theorem powerSeriesMembership_3 : (PowerSeries.X : PowerSeries ℂ) ∈ subringPowerSeries_3 :=
  fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp [PowerSeries.coeff_X, Finset.mem_singleton.not.mp hn]

theorem hasSumPowerSeries :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) u := by
  simpa using hasSum_single
    (f := fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) 1
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]

theorem powerSeriesMembership_6 {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ subringPowerSeries_3) : PowerSeries.expand k hk f ∈ subringPowerSeries_3 := by
  intro r h0 h1
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.summable_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
      hf (r ^ k) (by positivity) (pow_lt_one₀ h0 h1 hk)

theorem hasSumPowerSeries_2 {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ} {s : ℂ}
    (h : HasSum (fun n ↦ PowerSeries.coeff n f * (u ^ k) ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand k hk f) * u ^ n) s := by
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using h

theorem gMembership_22 {f g : PowerSeries ℂ} (hf : f ∈ subringPowerSeries_3)
    (h : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g ∈ subringPowerSeries_3 :=
  fun r h0 h1 ↦ (hf r h0 h1).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by gcongr; exact h n

theorem powerSeriesMembership_5 {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * Function.Periodic.qParam 1 τ ^ n) :
    PowerSeries.mk a ∈ subringPowerSeries_3 := by
  intro r h0 h1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, r < ‖Function.Periodic.qParam 1 τ‖ := by
    have hy0 : (0 : ℝ) < (1 - r) / 16 := by linarith
    refine ⟨⟨((1 - r) / 16 : ℝ) * Complex.I, by simpa using hy0⟩, ?_⟩
    rw [Function.Periodic.norm_qParam]
    calc r < -2 * Real.pi * ((1 - r) / 16) / 1 + 1 := by nlinarith [Real.pi_le_four]
      _ ≤ Real.exp (-2 * Real.pi * ((1 - r) / 16) / 1) := Real.add_one_le_exp _
      _ = _ := by simp
  set s := ‖Function.Periodic.qParam 1 τ‖
  have hs0 : 0 < s := h0.trans_lt hτ
  have ht := (h τ).tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (r / s) ^ n)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hτ)) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  rw [norm_mul, norm_pow] at hn
  rw [Real.norm_of_nonneg (by positivity), PowerSeries.coeff_mk]
  calc ‖a n‖ * r ^ n = ‖a n‖ * s ^ n * (r / s) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ 1 * (r / s) ^ n := by gcongr
    _ = (r / s) ^ n := one_mul _

end Disc

section Expansion

theorem prodEqRange_2 (hl : l.Prime) (g : ℕ × ℕ × ℕ → ℂ) :
    ∏ x ∈ divisorsAntidiagonalBiUnion l, g x = g (l, 0, 1) * ∏ b ∈ Finset.range l, g (1, b, l) := by
  have hsetImpl : divisorsAntidiagonalBiUnion l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
    ext ⟨a, b, d⟩
    simp only [mulIff_5, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨sumBound, -, hbdImpl⟩
      rcases hl.eq_one_or_self_of_dvd a ⟨d, sumBound.symm⟩ with ha | ha
      · subst ha
        exact Or.inr ⟨b, by omega, rfl, rfl, by omega⟩
      · subst ha
        have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (sumBound.trans (mul_one a).symm)
        exact Or.inl ⟨rfl, by omega, hd⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨b', hb', rfl, rfl, rfl⟩)
      · exact ⟨mul_one _, hl.ne_zero, zero_lt_one⟩
      · exact ⟨one_mul _, hl.ne_zero, hb'⟩
  rw [hsetImpl, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ h
    simpa using h
  · rintro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hb
    exact hl.one_lt.ne hb.1

theorem hasSumMemDiscriminant (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * discriminantInProof_2 τ)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (rangeInProof_112 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (powerSeries_17 ℂ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (powerSeries_17 ℂ c)))
        (fun b ↦ powerSeries_34 c (Complex.exp (2 * Real.pi * Complex.I / l)) l b)) *
          Function.Periodic.qParam l τ ^ n)
      (Function.Periodic.qParam l τ ^ (2 * l * l) *
        ((∏ x ∈ divisorsAntidiagonalBiUnion l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ))) +
          (discriminantInProof_2 τ ^ l - discriminantInProof_2 τ) ^ 2)) := by
  have hAlgebraMapNeZero := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l hAlgebraMapNeZero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with hTdef
  have hContDiffAtIdentity : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAlgebraMapNeZero
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have hJImpl : powerSeries_17 ℂ c ∈ subringPowerSeries_3 := powerSeriesMembership_5 fun τ ↦ (hc τ).summable
  have hE := powerSeriesMembership_6 hAlgebraMapNeZero hJImpl
  have hEE := powerSeriesMembership_6 hAlgebraMapNeZero hE
  have hW (b : ℕ) : powerSeries_34 c ζ l b ∈ subringPowerSeries_3 :=
    gMembership_22 hJImpl fun n ↦ by
      simp [powerSeries_34, powerSeries_17, hprim.norm'_eq_one hAlgebraMapNeZero]
  let artinLSeries : subringPowerSeries_3 := rangeInProof_112 l ⟨_, powerSeriesMembership_3⟩ ⟨_, hE⟩ ⟨_, hEE⟩
    fun b ↦ ⟨_, hW b⟩
  have derivationInProof_134 := rangeIdentity_294 (l := l) subringPowerSeries_3.subtype ⟨_, powerSeriesMembership_3⟩
    ⟨_, hE⟩ ⟨_, hEE⟩ fun b ↦ ⟨_, hW b⟩
  simp only [Subring.subtype_apply] at derivationInProof_134
  rw [← derivationInProof_134]
  convert hasSumPowerSeries_3 hT artinLSeries using 1
  have hmemL : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ divisorsAntidiagonalBiUnion l :=
    mulIff_5.mpr ⟨mul_one l, hAlgebraMapNeZero, zero_lt_one⟩
  have hmemB {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ divisorsAntidiagonalBiUnion l :=
    mulIff_5.mpr ⟨one_mul l, hAlgebraMapNeZero, hb⟩
  have hq1Impl : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [hTdef, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hqL : Function.Periodic.qParam 1 (ofComplexInProof_2 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [hTdef, Function.Periodic.qParam, ofComplexEqAdd hmemL, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have coeffInProof_55 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (ofComplexInProof_2 (1, b, l) τ) = ζ ^ b * T := by
    simp only [hTdef, ζ, Function.Periodic.qParam, ofComplexEqAdd (hmemB hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have elimInr_10 : subalgebraInProof_103 T hT ⟨_, powerSeriesMembership_3⟩ = T :=
    (hasSumPowerSeries_3 hT _).unique hasSumPowerSeries
  have submoduleZMod_6 : subalgebraInProof_103 T hT ⟨_, hE⟩ = T ^ l * discriminantInProof_2 τ :=
    (hasSumPowerSeries_3 hT _).unique <| hasSumPowerSeries_2 hAlgebraMapNeZero <| by
      simpa [powerSeries_17, hq1Impl] using hc τ
  have hSubalgebraEqDiscriminant : subalgebraInProof_103 T hT ⟨_, hEE⟩ = (T ^ l) ^ l * discriminantInProof_2 (ofComplexInProof_2 (l, 0, 1) τ) :=
    (hasSumPowerSeries_3 hT _).unique <| hasSumPowerSeries_2 hAlgebraMapNeZero <| hasSumPowerSeries_2 hAlgebraMapNeZero <| by
      simpa [powerSeries_17, hqL] using hc (ofComplexInProof_2 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have elimInr_29 (b : ℕ) (hb : b < m + 1) :
      subalgebraInProof_103 T hT ⟨_, hW b⟩ = T * discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ) := by
    refine (hasSumPowerSeries_3 hT _).unique ?_
    have := (hc (ofComplexInProof_2 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [coeffInProof_55 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [powerSeries_34, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [rangeIdentity_294, elimInr_10, submoduleZMod_6, hSubalgebraEqDiscriminant, prodEqRange_2 hl]
  unfold rangeInProof_112
  simp only [Nat.add_sub_cancel]
  have hprodImpl : ∏ b ∈ Finset.range (m + 1),
      (T ^ (m + 1) * discriminantInProof_2 τ - T ^ m * subalgebraInProof_103 T hT ⟨_, hW b⟩) =
      (T ^ (m + 1)) ^ (m + 1) *
        ∏ b ∈ Finset.range (m + 1), (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1),
          T ^ (m + 1) * (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [elimInr_29 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprodImpl]
  ring

theorem powerSeriesMemIdeal_2 (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (n : ℕ) :
    PowerSeries.coeff n (rangeInProof_112 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (powerSeries_17 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (powerSeries_17 _ c)))
        (fun b ↦ powerSeries_34 c ζ l b)) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have hPowerSeries_2 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have logInProof_159 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, hPowerSeries_2] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr logInProof_159
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h : PowerSeries.map π (rangeInProof_112 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (powerSeries_17 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (powerSeries_17 _ c)))
        (fun b ↦ powerSeries_34 c ζ l b)) =
      PowerSeries.map ι (rangeInProof_112 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (powerSeries_17 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (powerSeries_17 _ c)))
        (fun _ ↦ powerSeries_17 _ c)) := by
    simp only [rangeIdentity_294, PowerSeries.map_expand, PowerSeries.map_X, powerSeriesIdentity_42,
      powerSeriesIdentity_37, hPowerSeries_2, powerSeriesIdentity_26]
  rw [h, rangeEqZero_23 hl, map_zero, map_zero]

end Expansion

theorem integralClosureMemIdeal (hl : l.Prime) :
    ∃ ζ : integralClosure ℤ ℂ, (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l) ∧
      ∃ c : ℕ → integralClosure ℤ ℂ, (∀ n, c n ∈ Ideal.span {1 - ζ}) ∧
        HasSumAlgebraMapCondition l (2 * l * l) c fun τ ↦
          (∏ x ∈ divisorsAntidiagonalBiUnion l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ))) +
            (discriminantInProof_2 τ ^ l - discriminantInProof_2 τ) ^ 2 := by
  obtain ⟨c, -, -, hc⟩ := hasSumIdentity
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / l)) :=
    (Complex.isPrimitiveRoot_exp l hl.ne_zero).isIntegral hl.pos
  let ζ : integralClosure ℤ ℂ := ⟨_, hint⟩
  refine ⟨ζ, rfl, _, powerSeriesMemIdeal_2 hl c rfl, fun τ ↦ ?_⟩
  convert hasSumMemDiscriminant hl hc τ using 3 with n
  rw [← PowerSeries.coeff_map, rangeIdentity_294]
  simp only [PowerSeries.map_expand, PowerSeries.map_X, powerSeriesIdentity_42, powerSeriesIdentity_37]
  rfl

end UpperHalfPlaneMatrixGroupsTheory_2
