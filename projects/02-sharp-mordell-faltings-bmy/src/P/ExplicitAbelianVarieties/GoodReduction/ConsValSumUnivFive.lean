import P.ExplicitAbelianVarieties.ThetaFunctions.CastRingHomToAddMonoidHom
import P.ExplicitAbelianVarieties.ThetaHeightBounds.CastSmulEqNsmulOfRealNatCast
import P.ExplicitAbelianVarieties.GoodReduction.PowDistinct

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : FinInProof (Fin h)}

theorem sumIdentity_597 (hW : IsSymmPosDefCondition W) (r₀ : r ≠ 0) :
    ∃ c : FactorialCarrier (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → FinInProof (Fin h)) B δ, ∑ j, A j = r • B → ∑ j,
      β j = r • δ →
      (r : ℂ) ^ h * ∏ j, expDifferentiable 1 (β j) (expInProof_6 W) (A j) =
        ∑ b, expInProof_3 (c b) * expInProof_3 ((-r : ℤ) * explicitBounds (explicitBounds_4 b) δ) * ∏ j,
          expDifferentiable 1 (β j - δ + explicitBounds_4 b) (expInProof_6 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (expGt_2 hW r₀).prodLeSum
  have dense : DenseRange (explicitBounds_6 : ExplicitBoundsCarrier (Fin h) → FinInProof (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ =>
      Rat.denseRange_cast)
  have cont := hW.isOpenUnivDifferentiableOnConst.continuousInProof
  have real (a : Fin (2 * r) → FinInProof (Fin h)) :
    (r : ℂ) ^ h * ∏ i, expInProof_6 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, expInProof_3 (c b + explicitBounds (explicitBounds_4 b) (∑ j, a j)) * ∏ i,
        expInProof_6 W (a i + explicitBounds_4 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold expInProof_3 explicitBounds
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (explicitBounds_6 : ExplicitBoundsCarrier (Fin h) → FinInProof (Fin h)) addIdentity_32
    have sum : explicitBounds_6 (∑ j, a j) = ∑ j, explicitBounds_6 (a j) := map_sum ρ _ _
    have sub (u v) : explicitBounds_6 (u - v) = explicitBounds_6 u - explicitBounds_6 v := map_sub ρ u v
    have form (u v : ExplicitBoundsCarrier (Fin h)) :
      ((explicitBounds_7 u v : ℚ) : ℂ) = explicitBounds (explicitBounds_6 u) (explicitBounds_6 v) := by
        rw [dotProductEq_5, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, actionEq_2, sum, addIdentity_32, explicitBoundsIdentity_14,
      Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ hJImpl A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq hJImpl).symm
  have s₁ (A : J → FinInProof (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hJImpl]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => expInProof_6 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j =>
    expInProof_6 W (A j - B + (β j - δ) + explicitBounds_4 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [expDifferentiable, Finset.prod_mul_distrib, ← expIdentity_31, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← expIdentity_4, ← expIdentity_4, ← expIdentity_4]
  congr 2
  let σ := LinearMap.mk₂ ℝ (explicitBounds : FinInProof (Fin h) → _) explicitBoundsIdentity_3
    (fun t a b => explicitBoundsIdentity a b t) explicitBoundsIdentity_5
    fun t a b => explicitBoundsIdentity_2 a b t
  have : ∑ j, σ (β j) (A j) + σ (explicitBounds_4 b) ((r : ℝ) • -(B + δ)) = -r * σ
    (explicitBounds_4 b) δ + ∑ j, σ (β j - δ + explicitBounds_4 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul,
        map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hJImpl]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def zMod_62 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ FinInProof (Fin h) :=
  .mk' (nNeValuation k) fun a b => by rw [nNeValuation, addIdentity_14, smul_add, nNeValuation, nNeValuation]

theorem mulIdentity_415 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) :
    nNeValuation (r * k) (k • l) = nNeValuation r l := by
  rw [nNeValuation, ← natCast_zsmul, explicitBoundsEq, smul_smul, Nat.cast_mul, mul_inv,
    Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), nNeValuation]

theorem intermediateFieldIdentity_17 (l) : intermediateFieldInProof_18 W κ k (-z) l = intermediateFieldInProof_18 W κ k z (-l) := by
  rw [intermediateFieldInProof_18, intermediateFieldInProof_18, show nNeValuation k (-l) = -nNeValuation k l from map_neg
    (zMod_62 h k) l, expDifferentiable, expDifferentiable,
    ← fstNegNegDotProductEq, neg_add, neg_neg, dotProductCommEq, explicitBoundsIdentity_8,
      explicitBoundsIdentity_8, neg_neg, dotProductCommEq]

namespace GeneratesIntermediateFieldCondition

theorem mulEqOne_29 (b : GeneratesIntermediateFieldCondition r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * intermediateFieldInProof_18 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ :=
    b.specMapIdentity_3 (x := nNeValuation (r * k) l) (isRatInProof_6 (oneNeZeroInProof l)
    (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [intermediateFieldInProof_18, show nNeValuation _ (l + k • p) = nNeValuation _ l + nNeValuation _ (k • p) from map_add
    (zMod_62 h _) _ _,
    mulIdentity_415 k₀, expDifferentiable, valueEqZero_102, zero_add]
  simpa [expEqOne] using e

theorem intermediateFieldIdentity_15 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : IsSymmPosDefCondition W) (r₀ : r ≠ 0)
    (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → FinInProof (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i,
      m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : FactorialCarrier (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, intermediateFieldInProof_18 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i,
          intermediateFieldInProof_18 W κ (r * k) (A i - B) (l i - d + k • valuationInteger c) ^ m i := by
  obtain ⟨c, hc⟩ := sumIdentity_597 hW r₀
  let t := zMod_62 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : FactorialCarrier (Fin h) r) (i) :
    nNeValuation (r * k) (l i - d + k • valuationInteger c) = t (l i) - t d + explicitBounds_4 c := by
    rw [valuationIntegerIdentity, ← map_sub, ← nNeValuation,
      ← show t (k • valuationInteger c) = _ from mulIdentity_415 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a =>
    mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.expMemR
      (oneNeZeroElim a)
    (isRatInProof_6 (oneNeZeroInProof d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [intermediateFieldInProof_18, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i,
    κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end GeneratesIntermediateFieldCondition

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : FinInProof (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem GeneratesInProof.rMembership_14 (h : GeneratesInProof R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem GeneratesInProof.congr (h : GeneratesInProof R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R)
    (h₂ : ν' / ν ∈ R) : GeneratesInProof R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem rMembership_8 [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace GeneratesIntermediateFieldCondition

theorem generatesInProof_6 (b : GeneratesIntermediateFieldCondition r W κ R) (r₀ : r ≠ 0) :
    GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.mulEqOne_29 r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by
    simpa using b.rMembership_2 (pow_ne_zero 2 r₀)
      (valueEqZero_64 ▸ oneNeZeroInProof 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem powMemR_3 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : IsSymmPosDefCondition W) (hr : 2 ≤ r)
    (hx : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) x) ν) (hz : ∀ l,
      intermediateFieldInProof_18 W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    intermediateFieldInProof_18 W κ (r ^ 2) (x + z) l * intermediateFieldInProof_18 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.generatesInProof_6 r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨measureInProof_22, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.mulEqOne_29 r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.mulEqOne_29 r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.intermediateFieldIdentity_15 hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p,
      0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by
      simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    sub_self, zero_sub,
    intermediateFieldIdentity_17] at sum
  have := mul_mem
    (mul_mem (mul_mem (rMembership_8 sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _))
      (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem generatesEqPow (b : GeneratesIntermediateFieldCondition r W κ R) (hW : IsSymmPosDefCondition W) (hr : 2 ≤ r)
    (hx : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) x) ν)
      (hz : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) z) ν') :
    ∃ ξ finiteIndexInProof, GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) (x + z)) ξ ∧
      GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) (x - z)) finiteIndexInProof ∧
      ξ * finiteIndexInProof = ν ^ 2 * ν' ^ 2 := by
  have mem := b.powMemR_3 hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ :
    ∃ l l', intermediateFieldInProof_18 W κ (r ^ 2) (x + z) l * intermediateFieldInProof_18 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (intermediateFieldInProof_18 W κ (r ^ 2) (x + z) l * intermediateFieldInProof_18 W κ (r ^ 2)
        (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.generatesInProof_6 r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨measureInProof_22, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.mulEqOne_29 r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.intermediateFieldIdentity_15 hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by
        simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel,
      add_comm z,
      neg_add_eq_sub z, intermediateFieldIdentity_17, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ :=
      powDistinct (fun a =>
      mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by
        simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', measureInProof_22, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩,
    ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem generatesInProof_4 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : IsSymmPosDefCondition W) (hr : 2 ≤ r)
    (hz : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) z) ν) (n : ℕ) :
    GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.generatesInProof_6 (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, finiteIndexInProof, g, g', e⟩ := b.generatesEqPow hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have measureInProof_22 := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / finiteIndexInProof := by
      rw [div_eq_div_iff measureInProof_22 g'.1, e]
      ring
    exact g.congr measureInProof_22 (this ▸ h₀.rMembership_14 g'.2.1) (by
      rw [← inv_div, this, inv_div]; exact g'.rMembership_14 h₀.2.1)

theorem powMemR (b : GeneratesIntermediateFieldCondition r W κ R) (hW : IsSymmPosDefCondition W) (hr : 2 ≤ r)
    (hz : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    intermediateFieldInProof_18 W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.generatesInProof_4 hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.mulEqOne_29 s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.mulEqOne_29 s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ :=
      b.intermediateFieldIdentity_15 hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y
        (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by
        simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') :
      intermediateFieldInProof_18 W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        intermediateFieldInProof_18 W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, intermediateFieldInProof_18, mul_comm (s + 1), mulIdentity_415 s.add_one_ne_zero,
        intermediateFieldInProof_18]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by
      module] at sum
    have := mul_mem (mul_mem (rMembership_8 sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 *
      (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • valuationInteger a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (valuationInteger a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (valuationInteger a + p') - (p + (2 * s) • p'))) (by
          module), intermediateFieldIdentity_17, intermediateFieldIdentity_17]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu)
        (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have measureInProof_22 := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem aevalIdentity_40 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : IsSymmPosDefCondition W) (hr : 2 ≤ r) (z) :
    ∃ l, intermediateFieldInProof_18 W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 (hW.isOpenUnivDifferentiableOnConst.valueNeZero_20 hW
    (hW.isOpenUnivDifferentiableOnConst.expDifferentiable hW z) hW.valueNeZero_35 fun e =>
    hW.valueNeZero_35 (funext fun y =>
    by simpa [expDifferentiable, expNeZero] using congrFun e (y - z)))
  have infinitePlaceInProof : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : expInProof_6 W y ≠ 0) : GeneratesInProof ⊤ (intermediateFieldInProof_18 W κ (r ^ 2) y) 1 :=
    ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero infinitePlaceInProof (by rwa [nNeValuation, valueEqZero_64, smul_zero, expDifferentiableEqF]),
      trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).generatesEqPow hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end GeneratesIntermediateFieldCondition

end ExplicitAbelianVarieties

end
