import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBounds3
import P.ExplicitAbelianVarieties.ThetaFunctions.Matrix
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExplicitBoundsCondition3
import P.ExplicitAbelianVarieties.TorsionGaloisAction.AlgebraicClosureCondition

section

section
open ExplicitBounds.RingAutContinuousTheory
namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : ExplicitBoundsCarrier (Fin g) → k}

theorem eNeAdd (h : EvenSubmoduleCardAddSubgroupData r e θ) {m : ℕ} (m0 : m ≠ 0)
    (a : ExplicitBoundsCarrier (Fin g)) {l} (hl : l ∈ submoduleInProof_55 (Fin g)) :
    explicitBounds_24 m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + explicitBounds_7 a l)) • explicitBounds_24 m e θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * linearMapFstAdd_2 _ (explicitBounds_9 b) l = z := by
    obtain ⟨w, rfl⟩ := submoduleIff_20.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, castNeZeroFieldSimpGt m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← explicitBoundsIdentity_9, explicitBounds_7, explicitBounds_62, dotProduct]⟩
  rw [Pi.smul_apply, explicitBounds_24, explicitBounds_24, smul_add, add_right_comm,
    h.mapsToIdentity _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)),
      ← mulEqOne_47 h z, ← h.add,
    ← hz]
  congr 2
  simp only [explicitBoundsIdentity_9, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

private theorem addEqPow_46 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : LawMvPolynomialIsWeightedData_2 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, evalIdentity_244 h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev addSubgroupInProof_64 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

private theorem addSubgroupIff_21 {t : ℚ} : t ∈ addSubgroupInProof_64 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem submoduleIffAddSubgroup_2 {a : ExplicitBoundsCarrier (Fin g)} :
    a ∈ submoduleInProof_55 (Fin g) ↔ (∀ i, a.1 i ∈ addSubgroupInProof_64) ∧ ∀ i, a.2 i ∈ addSubgroupInProof_64 := by
  simp only [submoduleInProof_55, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

private theorem addSubgroupMembership_27 {u v : Fin g → ℚ} (hu : ∀ i,
    u i ∈ addSubgroupInProof_64) (hvImpl : ∀ i,
    v i ∈ addSubgroupInProof_64) : u ⬝ᵥ v ∈ addSubgroupInProof_64 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := addSubgroupIff_21.1 (hu i)
    obtain ⟨y, hy⟩ := addSubgroupIff_21.1 (hvImpl i)
    exact addSubgroupIff_21.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

private theorem addSubgroupMembership_35 {a b : ExplicitBoundsCarrier (Fin g)} (ha : a ∈ submoduleInProof_55
    (Fin g))
    (hb : b ∈ submoduleInProof_55 (Fin g)) : explicitBounds_7 a b ∈ addSubgroupInProof_64 :=
  sub_mem (addSubgroupMembership_27 (submoduleIffAddSubgroup_2.1 ha).1
    (submoduleIffAddSubgroup_2.1 hb).2) (addSubgroupMembership_27
    (submoduleIffAddSubgroup_2.1 ha).2 (submoduleIffAddSubgroup_2.1 hb).1)

private theorem aMemSubmodule_19 {a : ExplicitBoundsCarrier (Fin g)} (h : ∀ w ∈ submoduleInProof_55
    (Fin g), explicitBounds_7 w a ∈ addSubgroupInProof_64) : a ∈ submoduleInProof_55 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ addSubgroupInProof_64 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine submoduleIffAddSubgroup_2.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [explicitBounds_7] using h (0, Pi.single i 1) (submoduleIffAddSubgroup_2.2 ⟨fun _ =>
      zero_mem _, s i⟩)
  · simpa [explicitBounds_7] using h (Pi.single i 1, 0) (submoduleIffAddSubgroup_2.2 ⟨s i, fun _ =>
      zero_mem _⟩)

private theorem mulIdentity_1159 (t : ℚ) (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 (t • a) b = t * explicitBounds_7 a b := by
  simp [explicitBounds_7, mul_sub]

private theorem mulIdentity_1351 (t : ℚ) (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 a (t • b) = t * explicitBounds_7 a b := by
  simp [explicitBounds_7, mul_sub]

private theorem addIdentity_966 (a a' b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 (a + a') b = explicitBounds_7 a b + explicitBounds_7 a' b := by
  simp only [explicitBounds_7, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem dotProductCommEq_8 (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 a b = -explicitBounds_7 b a := by
  simp only [explicitBounds_7, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

private theorem explicitBoundsEqZero (b : ExplicitBoundsCarrier (Fin g)) : explicitBounds_7 0 b = 0 := by
  simp [explicitBounds_7]

private theorem subMemSubmodule_13 {M : ℕ} (hM : M ≠ 0) {u : ExplicitBoundsCarrier (Fin g)}
    (hu : M • u ∈ submoduleInProof_55 (Fin g)) :
    ∃ b : FactorialCarrier (Fin g) M, u - explicitBounds_9 b ∈ submoduleInProof_55 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ addSubgroupInProof_64 → ∃ j : Fin M, t - (j : ℚ) / M ∈ addSubgroupInProof_64 :=
    fun t ht => by
    obtain ⟨z, hz⟩ := addSubgroupIff_21.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, addSubgroupIff_21.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((submoduleIffAddSubgroup_2.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((submoduleIffAddSubgroup_2.1 hu).2 i)
  exact ⟨(b₁, b₂), submoduleIffAddSubgroup_2.2 ⟨h₁, h₂⟩⟩

section
variable (h : EvenSubmoduleCardAddSubgroupData r e θ)
include h

private theorem oneIdentity_247 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

private theorem mulEqOne_110 (t : ℚ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, oneIdentity_247 h]

private theorem valueNeZero_657 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (mulEqOne_110 h t)

private theorem mulEqPow_60 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [oneIdentity_247 h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

private theorem mulIffNatAbs_2 (z : ℤ) (t : ℚ) :
    e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← mulEqPow_60 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := mulEqOne_110 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

private theorem mulEqOne_98 {t : ℚ} (ht : t ∈ addSubgroupInProof_64) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := addSubgroupIff_21.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, mulIffNatAbs_2 h, this, one_pow]

private theorem tMemAddSubgroup (he : IsPrimitiveRootCondition_2 e) {m : ℕ}
    (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ addSubgroupInProof_64)
    (h₁ : e (2 * t) = 1) : t ∈ addSubgroupInProof_64 := by
  obtain ⟨z, hz⟩ := addSubgroupIff_21.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by
    rw [hz]; field_simp, mulIffNatAbs_2 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact addSubgroupIff_21.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

private theorem aMemSubmodule_15 (h₀ : (r : k) ≠ 0)
    (hs : SubmoduleCondition_25 r θ) (he : IsPrimitiveRootCondition_2 e) {a : ExplicitBoundsCarrier (Fin g)}
    (ha : r • a ∈ submoduleInProof_55 (Fin g)) {c : k}
      (hc : explicitBounds_24 (r ^ 2) e θ a = c • explicitBounds_24 (r ^ 2) e θ 0) :
    a ∈ submoduleInProof_55 (Fin g) := by
  have tendstoGtAtTop : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 tendstoGtAtTop
  have hl : r ^ 2 • a ∈ submoduleInProof_55 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ submoduleInProof_55 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * explicitBounds_7 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, b1Impl, b2Impl⟩ := hs u
    obtain ⟨b, hb⟩ := subMemSubmodule_13 (pow_ne_zero 2 tendstoGtAtTop) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem b1Impl r))
    have p1 := h.mapsToIdentity (explicitBounds_9 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (explicitBounds_9 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ b2Impl)
    have p3Impl := congrFun hc b
    simp only [explicitBounds_24, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at p3Impl
    rw [add_comm, h.mapsToIdentity _ _ hl, dotProductCommEq_8 _ 0, explicitBoundsEqZero, neg_zero,
      oneIdentity_247 h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at p3Impl
    have primrecGtPair : explicitBounds_7 β (r ^ 2 • a) ∈ addSubgroupInProof_64 := by
      have := addSubgroupMembership_35 b1Impl ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, mulIdentity_1159, ← mulIdentity_1351,
        Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have primrecGt := mulEqOne_98 h (sub_mem (addSubgroupMembership_35 hb hl) primrecGtPair)
    have mulVecAddMulVecSmul : explicitBounds_7 u (r ^ 2 • a) = explicitBounds_7 (explicitBounds_9 b) (r ^ 2 • a) +
        (explicitBounds_7 (u + β - explicitBounds_9 b) (r ^ 2 • a) - explicitBounds_7 β
          (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← addIdentity_966, add_sub_cancel, addIdentity_966,
        add_sub_cancel_right]
    rw [mulVecAddMulVecSmul, mul_add, h.add, primrecGt, mul_one, ← p3Impl, h.add, two_mul, h.add]
    ring
  have mvPolynomialInProof := key 0 (by simp)
  rw [explicitBoundsEqZero, mul_zero, oneIdentity_247 h, mul_one] at mvPolynomialInProof
  refine aMemSubmodule_19 fun w hw =>
    tMemAddSubgroup h he h₀ ?_ ?_
  · rw [← mulIdentity_1351, Nat.cast_smul_eq_nsmul]
    exact addSubgroupMembership_35 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← mvPolynomialInProof, mul_eq_left₀ (valueNeZero_657 h _), mulIdentity_1159,
      ← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_1351, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem addIdentity_410 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : LawMvPolynomialIsWeightedData_2 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, addEqPow_46 h e]
  ring

theorem aMemSubmodule_14 (h : EvenSubmoduleCardAddSubgroupData r e θ) (hr : r.Prime)
    (h₀ : (r : k) ≠ 0) (hs : SubmoduleCondition_25 r θ) (he : IsPrimitiveRootCondition_2 e)
    {a : ExplicitBoundsCarrier (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ submoduleInProof_55 (Fin g))
      {c : k}
    (hc : explicitBounds_24 (r ^ 2) e θ a = c • explicitBounds_24 (r ^ 2) e θ 0) :
      a ∈ submoduleInProof_55 (Fin g) := by
  have L := explicitBounds_71 h hr.two_le h₀ hs
  have mapsToIdentity := fun a l hl => eNeAdd h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => aMemSubmodule_15 h h₀ hs he
    (a := a) ha (c := c) hc
  generalize explicitBounds_24 (r ^ 2) e θ = x at L mapsToIdentity st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => addIdentity_410 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := addEqPow_46 L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have k1Impl := q w w
    have k2Impl := q w (y - w)
    rw [e1, sub_self] at k1Impl
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at k2Impl
    rw [k1Impl, k2Impl]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have finrankEqSubmodule : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (mapsToIdentity 0 _ ha))
  rw [div_self z0, one_pow, mul_one, explicitBoundsEqZero, add_zero] at K1
  have four : r ^ 4 • a ∈ submoduleInProof_55 (Fin g) :=
    aMemSubmodule_19 fun l hl => tMemAddSubgroup h he hm (by
    rw [← mulIdentity_1351, Nat.cast_smul_eq_nsmul, smul_comm]
    exact addSubgroupMembership_35 hl (nsmul_mem ha _)) (by
    have k1Impl := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (mapsToIdentity _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (valueNeZero_657 h _), ← finrankEqSubmodule,
      ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, mulIdentity_1159, ← Nat.cast_smul_eq_nsmul ℚ,
        mulIdentity_1351, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at k1Impl
    have k2Impl := mapsToIdentity a l hl
    have k3 := mapsToIdentity 0 l hl
    have k4 := hC 0
    rw [add_zero] at k4
    rw [zero_add, explicitBoundsEqZero, add_zero] at k3
    rw [hC, k3, k4, smul_smul, smul_smul, k1Impl, mul_add, h.add, dotProductCommEq_8 a] at k2Impl
    have k5 : e ((r ^ 2 : ℕ) ^ 2 * explicitBounds_7 l a) = e ((r ^ 2 : ℕ) ^ 2 * -explicitBounds_7 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (valueNeZero_657 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ k2Impl)
    have k6 := mulEqOne_110 h ((r ^ 2 : ℕ) ^ 2 * explicitBounds_7 l a)
    rw [← mul_neg, ← k5, ← h.add] at k6
    rw [← k6, ← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_1351]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ submoduleInProof_55 (Fin g) → a ∈ submoduleInProof_55 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end ExplicitBounds.ThetaFunctions

end

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {w : B.X ⟶ B.X}
  {j : FinInProof (Fin g) →+ AdditiveOverSpecCarrier_2 B (e.comp (algebraMap M algebraicClosureInProof))} {σ : RingAut ℂ}

theorem aMemSubmodule_11 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : ExplicitBoundsCarrier (Fin g) → k} (h : EvenSubmoduleCardAddSubgroupData r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : SubmoduleCondition_25 r θ) (he : IsPrimitiveRootCondition_2 E)
      {a : ExplicitBoundsCarrier (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ submoduleInProof_55 _) {c : k}
    (hc : explicitBounds_24 (r ^ 2) E θ a = c • explicitBounds_24 (r ^ 2) E θ 0) : a ∈ submoduleInProof_55 _ :=
  aMemSubmodule_14 h hr h₀ hs he hm ha hc

end ExplicitBounds.ThetaFunctions

end

end

section

section
open ExplicitBounds.GroundNumberFieldCondition
open Matrix Module

noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : ExplicitBoundsCarrier n →
    k}

theorem addEqPow_43 (h : EvenSubmoduleCardAddSubgroupData 2 E θ) (a : ExplicitBoundsCarrier n) {l}
    (hl : l ∈ submoduleInProof_55 n) :
    explicitBounds_24 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + explicitBounds_7 a l)) • explicitBounds_24 4 E θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * linearMapFstAdd_2 _ (explicitBounds_9 b) l = z := by
    obtain ⟨w, rfl⟩ := submoduleIff_20.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
      castNeZeroFieldSimpGt four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← explicitBoundsIdentity_9, explicitBounds_7, explicitBounds_62, dotProduct]⟩
  rw [Pi.smul_apply, explicitBounds_24, explicitBounds_24, smul_add, add_right_comm,
    h.mapsToIdentity _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)),
      ← mulEqOne_47 h z, ← h.add,
    ← hz]
  congr 2
  simp only [explicitBoundsIdentity_9, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem nNeSubmodule_3 (a : ExplicitBoundsCarrier n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ submoduleInProof_55 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _),
      submoduleIff_26.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end ExplicitBounds.ThetaFunctions.CompletionCondition

namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {e : algebraicClosureInProof →+* ℂ} {ε : ℚ → algebraicClosureInProof}

theorem mulIdentity_388 {n : Type} [Fintype n] [DecidableEq n]
    {L : intermediateFieldAlgebraicClosure_2} [NumberField L] (Y : AddMonoidEndSubmoduleAltData L e ε n) {τ : algebraicClosureInProof_2 L}
    (f : ExplicitBoundsCondition_5 Y.Φ τ (2 * 4 ^ 2)) {a a' : ExplicitBoundsCarrier n} (u : Y.Φ τ a = a') :
    ∃ c : algebraicClosureInProof, ∀ b, τ.1 (explicitBounds_24 4 ε Y.θ a b) = c * explicitBounds_24 4 ε Y.θ a' b := by
  have h := Y.avImpl.matrixInProof_21 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := nNeSubmodule_3 a
  obtain ⟨U, u₁, lamSubmodule, u₃⟩ := submoduleMembership_65 Y.avImpl τ (N := 2 * 4 ^ 2 * m) (by
    positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ submoduleInProof_55 n :=
    submoduleMembership_33 (dvd_mul_left _ _) hm
  have w := addEqPow_43 h a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((lamSubmodule a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := submoduleMembership_13 four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := addIdentity_126 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • explicitBounds_9 b ∈ submoduleInProof_55 n :=
    submoduleMembership_33 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ submoduleInProof_55 n :=
    smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [explicitBounds_24, explicitBounds_24, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.mapsToIdentity _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (ε (explicitBounds_7 (explicitBounds_9 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [explicitBoundsIdentity_9, map_add, LinearMap.add_apply]
  linear_combination dotProductCommEq_5 y (4 • U a)

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

section
open ExplicitBounds.RingAutContinuousTheory
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : ExplicitBoundsCarrier (Fin g) → k}
  {φ : AddMonoid.End (ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g))} (h : MatrixCardRoundData E θ)
    (t : (2 : k) ≠ 0) (s : SubmoduleCondition_25 2 θ) (r : IsPrimitiveRootCondition_2 E)
include h t s r

theorem submoduleIdentity_107 (z : (N : k) ≠ 0) {b b' : ExplicitBoundsCarrier (Fin g)}
    (o : N • ((b : ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g)) - b') = 0) {c : k}
    (e : explicitBounds_24 4 E θ b = c • explicitBounds_24 4 E θ b') :
      (b : ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g)) = b' := by
  obtain ⟨d, e⟩ :=
    addIdentity_410 (explicitBounds_71 h.matrixInProof_21 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (aMemSubmodule_11 h.matrixInProof_21 Nat.prime_two t s
    r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

end
