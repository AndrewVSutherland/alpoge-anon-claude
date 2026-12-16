import P.EffectiveAbelianVarieties.ThetaValueIntegrality.DenseRangePiMap
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.PowDistinct

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem GeneratesInProof.presheafMemLocalRing (h : GeneratesInProof R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem GeneratesInProof.congr (h : GeneratesInProof R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R) (h₂ : ν' / ν ∈ R) : GeneratesInProof R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem rMembership_8 [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace GeneratesIntermediateFieldCondition

theorem generatesInProof_6 (b : GeneratesIntermediateFieldCondition r W κ R) (r₀ : r ≠ 0) : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.mulEqOne_29 r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by simpa using b.rMembership_2 (pow_ne_zero 2 r₀) (valueEqZero_40 ▸ isRatInProof_2 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem powMemR_3 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : subringMvPolynomial W) (hr : 2 ≤ r)
    (hx : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) x) ν) (hz : ∀ l, intermediateFieldInProof_18 W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    intermediateFieldInProof_18 W κ (r ^ 2) (x + z) l * intermediateFieldInProof_18 W κ (r ^ 2) (x - z) l' / (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.generatesInProof_6 r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨measureInProof_22, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.mulEqOne_29 r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.mulEqOne_29 r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.intermediateFieldIdentity_15 hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p, 0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left, sub_self, zero_sub,
    intermediateFieldIdentity_17] at sum
  have := mul_mem (mul_mem (mul_mem (rMembership_8 sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _)) (hx _))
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

theorem generatesEqPow (b : GeneratesIntermediateFieldCondition r W κ R) (hW : subringMvPolynomial W) (hr : 2 ≤ r)
    (hx : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) x) ν) (hz : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) z) ν') :
    ∃ ξ finiteIndexInProof, GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) (x + z)) ξ ∧ GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) (x - z)) finiteIndexInProof ∧
      ξ * finiteIndexInProof = ν ^ 2 * ν' ^ 2 := by
  have mem := b.powMemR_3 hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ : ∃ l l', intermediateFieldInProof_18 W κ (r ^ 2) (x + z) l * intermediateFieldInProof_18 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (intermediateFieldInProof_18 W κ (r ^ 2) (x + z) l * intermediateFieldInProof_18 W κ (r ^ 2) (x - z) l' /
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
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel, add_comm z,
      neg_add_eq_sub z, intermediateFieldIdentity_17, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ := powDistinct (fun a => mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', measureInProof_22, ν₁, ne,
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
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩, ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem generatesInProof_4 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : subringMvPolynomial W) (hr : 2 ≤ r)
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
    exact g.congr measureInProof_22 (this ▸ h₀.presheafMemLocalRing g'.2.1) (by rw [← inv_div, this, inv_div]; exact g'.presheafMemLocalRing h₀.2.1)

theorem powMemR (b : GeneratesIntermediateFieldCondition r W κ R) (hW : subringMvPolynomial W) (hr : 2 ≤ r)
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
    obtain ⟨c, hc, sum⟩ := b.intermediateFieldIdentity_15 hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') : intermediateFieldInProof_18 W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        intermediateFieldInProof_18 W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, intermediateFieldInProof_18, mul_comm (s + 1), mulIdentity_415 s.add_one_ne_zero, intermediateFieldInProof_18]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by module] at sum
    have := mul_mem (mul_mem (rMembership_8 sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 * (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • up a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (up a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (up a + p') - (p + (2 * s) • p'))) (by module), intermediateFieldIdentity_17, intermediateFieldIdentity_17]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu) (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have measureInProof_22 := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem aevalIdentity_40 (b : GeneratesIntermediateFieldCondition r W κ R) (hW : subringMvPolynomial W) (hr : 2 ≤ r) (z) :
    ∃ l, intermediateFieldInProof_18 W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (hW.differentiableAtGtTop.valueNeZero_20 hW (hW.differentiableAtGtTop.algebraicIndependentEqZero hW z) hW.intermediateFieldNeZero_2 fun e => hW.intermediateFieldNeZero_2 (funext fun y =>
    by simpa [algebraicIndependentEqZero, valueNeZero] using congrFun e (y - z)))
  have infinitePlaceInProof : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : intermediateFieldInProof W y ≠ 0) : GeneratesInProof ⊤ (intermediateFieldInProof_18 W κ (r ^ 2) y) 1 := ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero infinitePlaceInProof (by rwa [nNeValuation, valueEqZero_40, smul_zero, depEqAlgHom]), trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).generatesEqPow hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end GeneratesIntermediateFieldCondition

end ExplicitAbelianVarieties
