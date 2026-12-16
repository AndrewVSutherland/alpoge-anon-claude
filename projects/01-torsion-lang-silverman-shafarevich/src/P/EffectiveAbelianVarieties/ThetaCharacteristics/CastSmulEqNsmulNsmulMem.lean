import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.EvalIff
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Vright
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo

namespace ComplexTori.T.SubSubEqAddSubDvdOfPowEqOneTheory

open Matrix MvPolynomial ThetaCharacteristics.K ChartsAndUniformization
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : ZmultiplesCarrier (Fin g) → k}

open AddSubAssocZsmulOneTheory in
theorem addEqPow_18 (h : EvenSubmoduleCardZmultiplesData r e θ) {m : ℕ} (m0 : m ≠ 0) (a : ZmultiplesCarrier (Fin g)) {l} (hl : l ∈ submoduleInProof_19 (Fin g)) :
    subIffIdeal m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + subIsSymm a l)) • subIffIdeal m e θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * linearMapFstAdd _ (natDegreeEqEval b) l = z := by
    obtain ⟨w, rfl⟩ := isIntegralIff_2.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, isIntegralIdentity_2 m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← smulSndEq, subIsSymm, isIntegralInProof, dotProduct]⟩
  rw [Pi.smul_apply, subIffIdeal, subIffIdeal, smul_add, add_right_comm, h.mapsToIdentity _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)), ← mulEqOne_22 h z, ← h.add,
    ← hz]
  congr 2
  simp only [smulSndEq, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem addEqPow_63 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : LawMvPolynomialIsWeightedData r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, ProdAddIndexInductionLinearTheory.evalIff h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev addSubgroupInProof_12 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

theorem addSubgroupIff_20 {t : ℚ} : t ∈ addSubgroupInProof_12 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

theorem isIntegralIff_2 {a : ZmultiplesCarrier (Fin g)} : a ∈ submoduleInProof_19 (Fin g) ↔ (∀ i, a.1 i ∈ addSubgroupInProof_12) ∧ ∀ i, a.2 i ∈ addSubgroupInProof_12 := by
  simp only [submoduleInProof_19, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

theorem zIdentity_25 {u v : Fin g → ℚ} (hu : ∀ i, u i ∈ addSubgroupInProof_12) (hvImpl : ∀ i, v i ∈ addSubgroupInProof_12) : u ⬝ᵥ v ∈ addSubgroupInProof_12 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := addSubgroupIff_20.1 (hu i)
    obtain ⟨y, hy⟩ := addSubgroupIff_20.1 (hvImpl i)
    exact addSubgroupIff_20.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

theorem zIdentity_10 {a b : ZmultiplesCarrier (Fin g)} (ha : a ∈ submoduleInProof_19 (Fin g)) (hb : b ∈ submoduleInProof_19 (Fin g)) : subIsSymm a b ∈ addSubgroupInProof_12 :=
  sub_mem (zIdentity_25 (isIntegralIff_2.1 ha).1 (isIntegralIff_2.1 hb).2) (zIdentity_25 (isIntegralIff_2.1 ha).2 (isIntegralIff_2.1 hb).1)

theorem aMemSubmodule_18 {a : ZmultiplesCarrier (Fin g)} (h : ∀ w ∈ submoduleInProof_19 (Fin g), subIsSymm w a ∈ addSubgroupInProof_12) : a ∈ submoduleInProof_19 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ addSubgroupInProof_12 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine isIntegralIff_2.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [subIsSymm] using h (0, Pi.single i 1) (isIntegralIff_2.2 ⟨fun _ => zero_mem _, s i⟩)
  · simpa [subIsSymm] using h (Pi.single i 1, 0) (isIntegralIff_2.2 ⟨s i, fun _ => zero_mem _⟩)

theorem mulIdentity_982 (t : ℚ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm (t • a) b = t * subIsSymm a b := by
  simp [subIsSymm, mul_sub]

theorem mulIdentity_964 (t : ℚ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm a (t • b) = t * subIsSymm a b := by
  simp [subIsSymm, mul_sub]

theorem addIdentity_898 (a a' b : ZmultiplesCarrier (Fin g)) : subIsSymm (a + a') b = subIsSymm a b + subIsSymm a' b := by
  simp only [subIsSymm, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem unfoldDotProductCommEq (a b : ZmultiplesCarrier (Fin g)) : subIsSymm a b = -subIsSymm b a := by
  simp only [subIsSymm, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem valueEqZero_1025 (b : ZmultiplesCarrier (Fin g)) : subIsSymm 0 b = 0 := by simp [subIsSymm]

theorem subIdentity_37 {M : ℕ} (hM : M ≠ 0) {u : ZmultiplesCarrier (Fin g)} (hu : M • u ∈ submoduleInProof_19 (Fin g)) :
    ∃ b : toLexInProof (Fin g) M, u - natDegreeEqEval b ∈ submoduleInProof_19 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ addSubgroupInProof_12 → ∃ j : Fin M, t - (j : ℚ) / M ∈ addSubgroupInProof_12 := fun t ht => by
    obtain ⟨z, hz⟩ := addSubgroupIff_20.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, addSubgroupIff_20.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((isIntegralIff_2.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((isIntegralIff_2.1 hu).2 i)
  exact ⟨(b₁, b₂), isIntegralIff_2.2 ⟨h₁, h₂⟩⟩

section
variable (h : EvenSubmoduleCardZmultiplesData r e θ)
include h

theorem aevalIffSumAlgEquiv : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem mulEqOne_122 (t : ℚ) : e t * e (-t) = 1 := by rw [← h.add, add_neg_cancel, aevalIffSumAlgEquiv h]

theorem algebraMapNeZero_2 (t : ℚ) : e t ≠ 0 := left_ne_zero_of_mul_eq_one (mulEqOne_122 h t)

theorem mulEqPow_45 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [aevalIffSumAlgEquiv h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem mulIffNatAbs (z : ℤ) (t : ℚ) : e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← mulEqPow_45 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := mulEqOne_122 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

theorem mulEqOne_22 {t : ℚ} (ht : t ∈ addSubgroupInProof_12) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := addSubgroupIff_20.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, mulIffNatAbs h, this, one_pow]

theorem bMemO (he : IsPrimitiveRootCondition e) {m : ℕ} (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ addSubgroupInProof_12)
    (h₁ : e (2 * t) = 1) : t ∈ addSubgroupInProof_12 := by
  obtain ⟨z, hz⟩ := addSubgroupIff_20.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by rw [hz]; field_simp, mulIffNatAbs h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact addSubgroupIff_20.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

theorem polynomialIdentity_2 (h₀ : (r : k) ≠ 0) (hs : ElimCondition r θ) (he : IsPrimitiveRootCondition e) {a : ZmultiplesCarrier (Fin g)}
    (ha : r • a ∈ submoduleInProof_19 (Fin g)) {c : k} (hc : subIffIdeal (r ^ 2) e θ a = c • subIffIdeal (r ^ 2) e θ 0) :
    a ∈ submoduleInProof_19 (Fin g) := by
  have tendstoGtAtTop : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 tendstoGtAtTop
  have hl : r ^ 2 • a ∈ submoduleInProof_19 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ submoduleInProof_19 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * subIsSymm u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, b1Impl, b2Impl⟩ := hs u
    obtain ⟨b, hb⟩ := subIdentity_37 (pow_ne_zero 2 tendstoGtAtTop) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem b1Impl r))
    have p1 := h.mapsToIdentity (natDegreeEqEval b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (natDegreeEqEval b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ b2Impl)
    have p3Impl := congrFun hc b
    simp only [subIffIdeal, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at p3Impl
    rw [add_comm, h.mapsToIdentity _ _ hl, unfoldDotProductCommEq _ 0, valueEqZero_1025, neg_zero, aevalIffSumAlgEquiv h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at p3Impl
    have primrecGtPair : subIsSymm β (r ^ 2 • a) ∈ addSubgroupInProof_12 := by
      have := zIdentity_10 b1Impl ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, mulIdentity_982, ← mulIdentity_964, Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have primrecGt := mulEqOne_22 h (sub_mem (zIdentity_10 hb hl) primrecGtPair)
    have mulVecAddMulVecSmul : subIsSymm u (r ^ 2 • a) = subIsSymm (natDegreeEqEval b) (r ^ 2 • a) +
        (subIsSymm (u + β - natDegreeEqEval b) (r ^ 2 • a) - subIsSymm β (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← addIdentity_898, add_sub_cancel, addIdentity_898, add_sub_cancel_right]
    rw [mulVecAddMulVecSmul, mul_add, h.add, primrecGt, mul_one, ← p3Impl, h.add, two_mul, h.add]
    ring
  have mvPolynomialInProof := key 0 (by simp)
  rw [valueEqZero_1025, mul_zero, aevalIffSumAlgEquiv h, mul_one] at mvPolynomialInProof
  refine aMemSubmodule_18 fun w hw => bMemO h he h₀ ?_ ?_
  · rw [← mulIdentity_964, Nat.cast_smul_eq_nsmul]
    exact zIdentity_10 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← mvPolynomialInProof, mul_eq_left₀ (algebraMapNeZero_2 h _), mulIdentity_982, ← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_964, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem addIdentity_350 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : LawMvPolynomialIsWeightedData r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, addEqPow_63 h e]
  ring

theorem inj (h : EvenSubmoduleCardZmultiplesData r e θ) (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : ElimCondition r θ) (he : IsPrimitiveRootCondition e)
    {a : ZmultiplesCarrier (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ submoduleInProof_19 (Fin g)) {c : k}
    (hc : subIffIdeal (r ^ 2) e θ a = c • subIffIdeal (r ^ 2) e θ 0) : a ∈ submoduleInProof_19 (Fin g) := by
  have L := ringAut h hr.two_le h₀ hs
  have mapsToIdentity := fun a l hl => addEqPow_18 h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => polynomialIdentity_2 h h₀ hs he (a := a) ha (c := c) hc
  generalize subIffIdeal (r ^ 2) e θ = x at L mapsToIdentity st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => addIdentity_350 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := addEqPow_63 L (hC y) z i j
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
  rw [div_self z0, one_pow, mul_one, valueEqZero_1025, add_zero] at K1
  have four : r ^ 4 • a ∈ submoduleInProof_19 (Fin g) := aMemSubmodule_18 fun l hl => bMemO h he hm (by
    rw [← mulIdentity_964, Nat.cast_smul_eq_nsmul, smul_comm]
    exact zIdentity_10 hl (nsmul_mem ha _)) (by
    have k1Impl := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (mapsToIdentity _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (algebraMapNeZero_2 h _), ← finrankEqSubmodule, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, mulIdentity_982, ← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_964, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at k1Impl
    have k2Impl := mapsToIdentity a l hl
    have k3 := mapsToIdentity 0 l hl
    have k4 := hC 0
    rw [add_zero] at k4
    rw [zero_add, valueEqZero_1025, add_zero] at k3
    rw [hC, k3, k4, smul_smul, smul_smul, k1Impl, mul_add, h.add, unfoldDotProductCommEq a] at k2Impl
    have k5 : e ((r ^ 2 : ℕ) ^ 2 * subIsSymm l a) = e ((r ^ 2 : ℕ) ^ 2 * -subIsSymm l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (algebraMapNeZero_2 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ k2Impl)
    have k6 := mulEqOne_122 h ((r ^ 2 : ℕ) ^ 2 * subIsSymm l a)
    rw [← mul_neg, ← k5, ← h.add] at k6
    rw [← k6, ← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_964]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ submoduleInProof_19 (Fin g) → a ∈ submoduleInProof_19 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end ComplexTori.T.SubSubEqAddSubDvdOfPowEqOneTheory
