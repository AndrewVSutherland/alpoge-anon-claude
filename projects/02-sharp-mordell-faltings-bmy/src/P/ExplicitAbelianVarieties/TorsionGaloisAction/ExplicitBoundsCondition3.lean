import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PadicAlgCl
import P.ExplicitAbelianVarieties.TorsionGaloisAction.PosRangeIdentityDecAltData
import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBounds2

namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
section

def addSubgroupInProof_36 (n : Type) (m : ℕ) : AddSubgroup (ExplicitBoundsCarrier n) :=
  (submoduleInProof_55 n).comap (nsmulAddMonoidHom m)

omit [Fintype n] [DecidableEq n] in
theorem addSubgroupBound_3 {m m' : ℕ} (h : m ∣ m') :
    addSubgroupInProof_36 n m ≤ addSubgroupInProof_36 n m' := fun a ha => by
  obtain ⟨c, rfl⟩ := h
  change (m * c) • a ∈ submoduleInProof_55 n
  rw [mul_comm, mul_smul]
  exact (submoduleInProof_55 n).nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem addSubgroupMembership_21 {m r : ℕ} (hr : r ≠ 0) {a : ExplicitBoundsCarrier n}
    (h : a ∈ addSubgroupInProof_36 n m) : (r : ℚ)⁻¹ • a ∈ addSubgroupInProof_36 n (m * r) := by
  change (m * r) • _ ∈ submoduleInProof_55 n
  rwa [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ (Nat.cast_ne_zero.2 hr)]

omit [DecidableEq n] in
theorem addSubgroupMembership_34 {m : ℕ} (hm : m ≠ 0) :
    ∃ F : Set (ExplicitBoundsCarrier n), F.Finite ∧ ∀ a ∈ addSubgroupInProof_36 n m, ∃ t ∈ F,
      a - t ∈ submoduleInProof_55 n := by
  let A : Set ℚ := (fun k : ℤ => (k : ℚ) / m) '' Set.Ico 0 m
  have hA : A.Finite := (Set.finite_Ico _ _).image _
  have m0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have k : ∀ x : ℚ, m • x ∈ AddSubgroup.zmultiples (1 : ℚ) →
      ∃ t ∈ A, x - t ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x ⟨z, hz⟩
    refine ⟨_, ⟨z % m, ⟨Int.emod_nonneg _ m0, Int.emod_lt_of_pos _ (by omega)⟩, rfl⟩, z / m, ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv z m)
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz ⊢
    have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    field_simp
    linear_combination this + hz
  refine ⟨_, (Set.Finite.pi' fun _ : n => hA).prod (Set.Finite.pi' fun _ : n => hA), fun a ha => ?_⟩
  choose t t1 t2 using fun i => k _ (ha.1 i trivial)
  choose s s1 s2 using fun i => k _ (ha.2 i trivial)
  exact ⟨(t, s), ⟨t1, s1⟩, fun i _ => t2 i, fun i _ => s2 i⟩

omit [DecidableEq n] in
theorem addSubgroupBound_4 {m : ℕ} (hm : m ≠ 0) {g : ExplicitBoundsCarrier n →
    ℝ} (hg : ∀ a, ∀ l ∈ submoduleInProof_55 n, g (a + l) = g a) :
    ∃ a ∈ addSubgroupInProof_36 n m, ∀ a' ∈ addSubgroupInProof_36 n m, g a' ≤ g a := by
  obtain ⟨F, f1, f2⟩ := addSubgroupMembership_34 (n := n) hm
  have : (g '' addSubgroupInProof_36 n m).Finite := (f1.image g).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, t1, t2⟩ := f2 a ha
    exact ⟨t, t1, by rw [← hg t _ t2, add_sub_cancel]⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this ⟨_, 0, zero_mem _, rfl⟩
  exact ⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩

theorem existsMemIcoZpowTransLeMem {A : Type} {ρ m M : ℝ} (hρ : 1 < ρ) (hm : 0 < m)
    {S : Set A} (hS : S.Nonempty)
    {g : A → ℝ} (h : ∀ a ∈ S, m ≤ g a ∧ g a ≤ M ∧ (g a = 0 ∨ ∃ z : ℤ, g a = ρ ^ z)) :
    (∃ a ∈ S, ∀ a' ∈ S, g a' ≤ g a) ∧ ∃ a ∈ S, ∀ a' ∈ S, g a ≤ g a' := by
  obtain ⟨z₁, h₁, -⟩ := exists_mem_Ico_zpow hm hρ
  obtain ⟨z₂, -, h₂⟩ := exists_mem_Ico_zpow (hm.trans_le (le_max_left m M)) hρ
  have : (g '' S).Finite := ((Set.finite_Icc z₁ (z₂ + 1)).image (ρ ^ ·)).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨k1Impl, k2Impl, k3 | ⟨z, k3⟩⟩ := h a ha
    · linarith
    · rw [k3] at k1Impl k2Impl
      exact ⟨z, ⟨(zpow_le_zpow_iff_right₀ hρ).1 (h₁.trans k1Impl), (zpow_le_zpow_iff_right₀ hρ).1
        (k2Impl.trans ((le_max_right m M).trans h₂.le))⟩, k3.symm⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this (hS.image g)
  obtain ⟨_, ⟨b, hb, rfl⟩, k'⟩ := Set.exists_min_image _ id this (hS.image g)
  exact ⟨⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩, b, hb, fun a' h => k' _ ⟨a', h, rfl⟩⟩

omit [DecidableEq n] in
theorem addSubgroupEqM {q : ℕ} {f : ExplicitBoundsCarrier n → ℝ} (pairIdentity : ∀ a,
    0 ≤ f a) (f1 : ∀ a, f (-a) = f a)
    (f2 : ∀ a, ∀ l ∈ submoduleInProof_55 n, f (a + l) = f a)
    (R1Impl : ∀ z c s, s = ((q + 2 : ℕ) : ℚ)⁻¹ • (z + (2 * q + 3) • c) →
      ∃ β ∈ addSubgroupInProof_36 n (q + 2),
      f z * f c ^ (2 * q + 3) ≤ f (z - s + β) * f (c - s + β) ^ (2 * q + 3))
    (R2Impl : ∀ a b c s, s = b + ((q + 2 : ℕ) : ℚ)⁻¹ • q • c → ∃ β ∈ addSubgroupInProof_36 n (q + 2),
      f a * (f a * (f b ^ (q + 2) * f c ^ q)) ≤
        f (a - s + β) * (f (-a - s + β) * (f (b - s + β) ^ (q + 2) * f (c - s + β) ^ q)))
    {j : ℕ} {C : ℝ} (hl : ∀ a, ∀ b ∈ addSubgroupInProof_36 n ((q + 2) ^ (j + 1)),
      ∃ b' ∈ addSubgroupInProof_36 n ((q + 2) ^ j), 0 < f (a + b') ∧ f (a + b) ≤ C * f (a + b'))
    {N : ℕ} (hN : N ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (hvImpl : ∀ i, ∀ a ∈ addSubgroupInProof_36 n (N * (q + 2) ^ i), f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z) :
    ∃ M, 0 < M ∧ ∀ a ∈ addSubgroupInProof_36 n N, (∀ b ∈ addSubgroupInProof_36 n (q + 2), f (a + b) ≤ M) ∧
      ∃ b ∈ addSubgroupInProof_36 n (q + 2), f (a + b) = M := by
  set r := q + 2 with hr
  have tendstoGtAtTop : r ≠ 0 := by omega
  have aevalIff_2 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 tendstoGtAtTop
  have p0 : ∀ i, r ^ i ≠ 0 := fun i => pow_ne_zero i tendstoGtAtTop
  let W : ℕ → AddSubgroup (ExplicitBoundsCarrier n) := fun i => addSubgroupInProof_36 n (N * r ^ i)
  have addCasesSym : Monotone W :=
    fun i i' h => addSubgroupBound_3 (mul_dvd_mul_left N (pow_dvd_pow r h))
  have TightValInvCornerData : ∀ {i i'}, i ≤ i' → addSubgroupInProof_36 n (r ^ i) ≤ W i' := fun h =>
    addSubgroupBound_3 ((pow_dvd_pow r h).mul_left N)
  have L1 : ∀ i, addSubgroupInProof_36 n r ≤ addSubgroupInProof_36 n (r ^ (i + 1)) :=
    fun i => addSubgroupBound_3 (dvd_pow_self r i.succ_ne_zero)
  have subInProof_13 : ∀ {i a}, a ∈ addSubgroupInProof_36 n (r ^ i) →
    (r : ℚ)⁻¹ • a ∈ addSubgroupInProof_36 n (r ^ (i + 1)) := fun h => addSubgroupMembership_21 tendstoGtAtTop h
  let V := ⨆ i, W i
  have transLeExpLeExpLe : ∀ {a}, a ∈ V ↔ ∃ i, a ∈ W i := AddSubgroup.mem_iSup_of_directed addCasesSym.directed_le
  have CanonicalHeightsImpl : ∀ {i}, addSubgroupInProof_36 n (r ^ i) ≤ V := fun {i} => (TightValInvCornerData le_rfl).trans (le_iSup W i)
  have hCanonicalHeightsIdentity : addSubgroupInProof_36 n r ≤ V := (L1 0).trans CanonicalHeightsImpl
  have rangeRenaming : ∀ {a}, a ∈ V → (r : ℚ)⁻¹ • a ∈ V := fun h => by
    obtain ⟨i, hi⟩ := transLeExpLeExpLe.1 h
    exact transLeExpLeExpLe.2 ⟨i + 1, by
      simpa only [W, pow_succ, mul_assoc] using addSubgroupMembership_21 tendstoGtAtTop hi⟩
  have hElimIdentity_19 : ∀ a ∈ V, f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z := fun a h => (transLeExpLeExpLe.1 h).elim fun i => hvImpl i a
  choose B B1Impl B2Impl using fun i a => addSubgroupBound_4 (p0 i) (g := fun b =>
    f (a + b))
    fun b l hl => by rw [← add_assoc, f2 _ l hl]
  let φ : ℕ → ExplicitBoundsCarrier n → ℝ := fun i a => f (a + B i a)
  have equivPerm : ∀ a b, ∀ l ∈ submoduleInProof_55 n, f (a + l + b) = f (a + b) := fun a b l hl => by
    rw [add_right_comm, f2 _ l hl]
  have mvPolynomialInProof_1022 : ∀ i a, ∀ l ∈ submoduleInProof_55 n, φ i (a + l) = φ i a := fun i a l hl => le_antisymm
    ((equivPerm a _ l hl).trans_le (B2Impl i a _ (B1Impl i _)))
    ((equivPerm a _ l hl).symm.trans_le (B2Impl i (a + l) _ (B1Impl i a)))
  obtain ⟨c₀, c1, c2, -⟩ := hl 0 0 (zero_mem _)
  rw [zero_add] at c2
  have up : ∃ K, ∀ a ∈ V, f a ≤ K := by
    refine ⟨max 1 (φ (j + 1) 0 ^ (q + 3) / f c₀ ^ q), fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := transLeExpLeExpLe.1 h
    obtain ⟨a, a1, a2⟩ :=
      addSubgroupBound_4 (mul_ne_zero hN (p0 (i + j + 1))) f2
    refine (a2 a' (addCasesSym (by omega) hi)).trans (le_max_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_))
    replace h1 := (not_le.1 h1).le
    obtain ⟨β, b1Impl, b2Impl⟩ := R2Impl a a c₀ _ rfl
    have t1 := subInProof_13 (nsmul_mem c1 q)
    generalize (r : ℚ)⁻¹ • q • c₀ = t at t1 b2Impl
    have t2 : t ∈ W (i + j + 1) := TightValInvCornerData (by omega) t1
    have b3Impl : β ∈ W (i + j + 1) := TightValInvCornerData (by omega) (L1 j b1Impl)
    have e1 : f (a - (a + t) + β) ≤ φ (j + 1) 0 := by
      convert B2Impl (j + 1) 0 _ (sub_mem (L1 j b1Impl) t1) using 2
      abel
    have e2 := a2 _ (add_mem (sub_mem (neg_mem a1) (add_mem a1 t2)) b3Impl)
    have e3Impl := a2 _ (add_mem (sub_mem (TightValInvCornerData (by omega) c1) (add_mem a1 t2)) b3Impl)
    have e4 : f a ^ (q + 1) * (f a ^ 3 * f c₀ ^ q) ≤ f a ^ (q + 1) * φ (j + 1) 0 ^ (q + 3) := by
      calc _ = f a * (f a * (f a ^ r * f c₀ ^ q)) := by rw [hr]; ring
        _ ≤ φ (j + 1) 0 * (f a * (φ (j + 1) 0 ^ r * f a ^ q)) := b2Impl.trans (mul_le_mul e1
          (mul_le_mul e2 (mul_le_mul (pow_le_pow_left₀ (pairIdentity _) e1 _) (pow_le_pow_left₀ (pairIdentity _) e3Impl _)
            (pow_nonneg (pairIdentity _) _) (pow_nonneg (pairIdentity _) _)) (mul_nonneg (pow_nonneg (pairIdentity _) _)
              (pow_nonneg (pairIdentity _) _)) (pairIdentity _)) (mul_nonneg (pairIdentity _) (mul_nonneg (pow_nonneg (pairIdentity _) _)
                (pow_nonneg (pairIdentity _) _))) (pairIdentity _))
        _ = _ := by rw [hr]; ring
    rw [le_div_iff₀ (pow_pos c2 q)]
    refine le_trans ?_ (le_of_mul_le_mul_left e4 (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 three_ne_zero) (pow_pos c2 q).le
  obtain ⟨K, hK⟩ := up
  obtain ⟨⟨c, ⟨cVImpl, c3Impl⟩, ofNatCond⟩, -⟩ :=
    existsMemIcoZpowTransLeMem hρ c2 (S := {a | a ∈ V ∧ f c₀ ≤ f a})
    ⟨c₀, CanonicalHeightsImpl c1, le_rfl⟩ fun a h => ⟨h.2, hK a h.1, hElimIdentity_19 a h.1⟩
  have M0 : 0 < f c := c2.trans_le c3Impl
  have hM : ∀ a ∈ V, f a ≤ f c := fun a h =>
    (le_total (f c₀) (f a)).elim (fun k => ofNatCond a ⟨h, k⟩) fun k => k.trans c3Impl
  have I : ∀ i, ∀ a ∈ V, ∀ y ∈ V, φ i (r • (y - a) - (2 * q + 3) • y) * f y ^ (2 * q + 3) ≤
      f c * φ (i + 1) a ^ (2 * q + 3) := fun i a ha y hy => by
    have hVMembership : r • (y - a) - (2 * q + 3) • y ∈ V :=
      sub_mem (nsmul_mem (sub_mem hy ha) _) (nsmul_mem hy _)
    have x1 := B1Impl i (r • (y - a) - (2 * q + 3) • y)
    obtain ⟨β, b1Impl, b2Impl⟩ := R1Impl (r • (y - a) - (2 * q + 3) • y + B i (r • (y - a) - (2 * q + 3) • y)) y
      (y - a + (r : ℚ)⁻¹ • B i (r • (y - a) - (2 * q + 3) • y)) (by
        rw [add_right_comm, sub_add_cancel, smul_add, ← Nat.cast_smul_eq_nsmul ℚ r,
          inv_smul_smul₀ aevalIff_2])
    refine b2Impl.trans (mul_le_mul (hM _ (add_mem (sub_mem (add_mem hVMembership (CanonicalHeightsImpl x1))
      (add_mem (sub_mem hy ha) (CanonicalHeightsImpl (subInProof_13 x1)))) (hCanonicalHeightsIdentity b1Impl))) (pow_le_pow_left₀ (pairIdentity _) ?_ _)
      (pow_nonneg (pairIdentity _) _) M0.le)
    exact (congrArg f (by abel)).trans_le (B2Impl (i + 1) a _ (sub_mem (L1 i b1Impl) (subInProof_13 x1)))
  have toOverBaseChange : ∀ a, 0 < φ j a := fun a => by
    obtain ⟨b, k1Impl, k2Impl, -⟩ := hl a 0 (zero_mem _)
    exact k2Impl.trans_le (B2Impl j a b k1Impl)
  have algebraMapCodRestrict_6 : ∀ a, φ (j + 1) a ≤ max C 1 * φ j a := fun a => by
    obtain ⟨b, k1Impl, k2Impl, k3⟩ := hl a _ (B1Impl (j + 1) a)
    exact k3.trans (mul_le_mul (le_max_left _ _) (B2Impl j a b k1Impl) k2Impl.le (by positivity))
  have lo : ∃ m, 0 < m ∧ ∀ a ∈ V, m ≤ φ j a := by
    refine ⟨min 1 (f c₀ ^ (2 * q + 3) / (f c * max C 1 ^ (2 * q + 3))), by positivity,
      fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := transLeExpLeExpLe.1 h
    obtain ⟨a, a1, a2⟩ :=
      addSubgroupBound_4 (mul_ne_zero hN (p0 (i + j))) (g := fun a =>
      -φ j a)
      fun a l hl => by rw [mvPolynomialInProof_1022 j a l hl]
    simp only [neg_le_neg_iff] at a2
    refine le_trans (min_le_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_)) (a2 a' (addCasesSym (by omega) hi))
    replace h1 := (not_le.1 h1).le
    have ofNatCond_2 : c₀ ∈ W (i + j) := TightValInvCornerData (by omega) c1
    have e1 := a2 _ (sub_mem (nsmul_mem (sub_mem ofNatCond_2 a1) r) (nsmul_mem ofNatCond_2 (2 * q + 3)))
    have e2 := I j a (le_iSup W _ a1) c₀ (CanonicalHeightsImpl c1)
    have e3Impl := toOverBaseChange a
    have e4 : φ j a * f c₀ ^ (2 * q + 3) ≤
        φ j a * (φ j a ^ (2 * q + 2) * (f c * max C 1 ^ (2 * q + 3))) :=
      calc _ ≤ _ := mul_le_mul_of_nonneg_right e1 (pow_pos c2 _).le
        _ ≤ _ := e2
        _ ≤ f c * (max C 1 * φ j a) ^ (2 * q + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pairIdentity _) (algebraMapCodRestrict_6 a) _) M0.le
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    exact (le_of_mul_le_mul_left e4 e3Impl).trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one e3Impl.le h1 (by omega)) (by positivity))
  obtain ⟨m, m0, hm⟩ := lo
  have val : ∀ i, ∀ a ∈ V, m ≤ φ (j + i) a ∧ φ (j + i) a ≤ f c ∧
      (φ (j + i) a = 0 ∨ ∃ z : ℤ, φ (j + i) a = ρ ^ z) := fun i a h =>
    ⟨(hm a h).trans (B2Impl _ a _ (addSubgroupBound_3 (pow_dvd_pow r (by omega)) (B1Impl j a))),
      hM _ (add_mem h (CanonicalHeightsImpl (B1Impl _ _))), hElimIdentity_19 _ (add_mem h (CanonicalHeightsImpl (B1Impl _ _)))⟩
  choose u u1 primrecGtUnpair using fun i =>
    (existsMemIcoZpowTransLeMem hρ m0 (S := (V : Set (ExplicitBoundsCarrier n))) ⟨0,
      V.zero_mem⟩ (val i)).2
  obtain ⟨⟨i, -, hi⟩, -⟩ := existsMemIcoZpowTransLeMem hρ m0 (S := Set.univ) ⟨0, trivial⟩
    (g := fun i => φ (j + i) (u i)) fun i _ => val i _ (u1 i)
  have top : ∀ a ∈ V, ∃ x ∈ addSubgroupInProof_36 n (r ^ (j + (i + 1))), f (a + x) = f c := fun a h => by
    refine ⟨_, B1Impl _ a, le_antisymm (val (i + 1) a h).2.1 (le_trans ?_ (primrecGtUnpair (i + 1) a h))⟩
    have e1 := I (j + i) _ (u1 (i + 1)) c cVImpl
    have e2 := (hi (i + 1) trivial).trans (primrecGtUnpair i _ (sub_mem (nsmul_mem (sub_mem cVImpl (u1 (i + 1))) r)
      (nsmul_mem cVImpl (2 * q + 3))))
    have e3Impl := m0.trans_le (val (i + 1) _ (u1 (i + 1))).1
    have e4 := (mul_le_mul_of_nonneg_right e2 (pow_pos M0 (2 * q + 3)).le).trans e1
    change _ ≤ f c * φ (j + (i + 1)) _ ^ _ at e4
    generalize φ (j + (i + 1)) (u (i + 1)) = μ at e3Impl e4
    refine le_of_pow_le_pow_left₀ (n := 2 * q + 2) (by omega) e3Impl.le
      (le_of_mul_le_mul_left ?_ (mul_pos e3Impl M0))
    exact (by ring : _ = _).trans_le (e4.trans_eq (by ring))
  have tV := rangeRenaming (nsmul_mem cVImpl q)
  have step : ∀ a ∈ V, ∀ b ∈ V, f a = f c → f b = f c →
      ∃ β ∈ addSubgroupInProof_36 n r, f (a - (b + (r : ℚ)⁻¹ • q • c) + β) = f c :=
        fun a ha b hb e e' => by
    obtain ⟨β, b1Impl, b2Impl⟩ := R2Impl a b c _ rfl
    have k : ∀ x ∈ V, f (x - (b + (r : ℚ)⁻¹ • q • c) + β) ≤ f c := fun x hx =>
      hM _ (add_mem (sub_mem hx (add_mem hb tV)) (hCanonicalHeightsIdentity b1Impl))
    refine ⟨β, b1Impl, le_antisymm (k a ha) (le_of_mul_le_mul_right (a := f c * (f c ^ r * f c ^ q))
      ?_ (by positivity))⟩
    rw [e, e'] at b2Impl
    refine b2Impl.trans (mul_le_mul_of_nonneg_left (mul_le_mul (k _ (neg_mem ha)) (mul_le_mul
      (pow_le_pow_left₀ (pairIdentity _) (k b hb) _) (pow_le_pow_left₀ (pairIdentity _) (k c cVImpl) _)
      (pow_nonneg (pairIdentity _) _) (by positivity)) (mul_nonneg (pow_nonneg (pairIdentity _) _)
        (pow_nonneg (pairIdentity _) _)) M0.le) (pairIdentity _))
  generalize (r : ℚ)⁻¹ • q • c = t at tV step
  let H : ExplicitBoundsCarrier n → Prop := fun a => a ∈ V ∧ ∃ β ∈ addSubgroupInProof_36 n r, f (a + t + β) = f c
  have Ha : ∀ a b, H a → H b → H (a + b) := by
    rintro a b ⟨a1, α, a2, a3⟩ ⟨b1Impl, β, b2Impl, b3Impl⟩
    obtain ⟨γ, g1, g2⟩ := step _ (add_mem (add_mem a1 tV) (hCanonicalHeightsIdentity a2)) _
      (neg_mem (add_mem (add_mem b1Impl tV) (hCanonicalHeightsIdentity b2Impl))) a3 ((f1 _).trans b3Impl)
    refine ⟨add_mem a1 b1Impl, α + β + γ, add_mem (add_mem a2 b2Impl) g1, ?_⟩
    convert g2 using 2
    abel
  have Hn : ∀ a k, H a → H ((k + 1) • a) := fun a k h => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [succ_nsmul]; exact Ha _ _ ih h
  have all : ∀ a ∈ V, H a := fun a h => by
    have : ∀ k, ∃ a' ∈ V, r ^ k • a' = a := fun k => by
      induction k with
      | zero => exact ⟨a, h, by simp⟩
      | succ k ih =>
        obtain ⟨a', k1Impl, k2Impl⟩ := ih
        exact ⟨_, rangeRenaming k1Impl, by
          rw [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ aevalIff_2, k2Impl]⟩
    obtain ⟨a', k1Impl, k2Impl⟩ := this (j + (i + 1))
    obtain ⟨x, x1, x2Impl⟩ := top _ (add_mem k1Impl tV)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (p0 (j + (i + 1)))
    obtain ⟨-, β, b1Impl, b2Impl⟩ := Hn (a' + x) k ⟨add_mem k1Impl (CanonicalHeightsImpl x1), 0, zero_mem _, by
      rw [add_zero, add_right_comm, x2Impl]⟩
    rw [← Nat.succ_eq_add_one, ← hk, smul_add, k2Impl, add_right_comm a, add_right_comm _ _ β,
      f2 _ (_ • x) x1] at b2Impl
    exact ⟨h, β, b1Impl, b2Impl⟩
  refine ⟨f c, M0, fun a ha => ?_⟩
  have zMod_34 : a ∈ V := transLeExpLeExpLe.2 ⟨0, by simpa [W] using ha⟩
  obtain ⟨-, β, b1Impl, b2Impl⟩ := all _ (sub_mem zMod_34 tV)
  exact ⟨fun b hb => hM _ (add_mem zMod_34 (hCanonicalHeightsIdentity hb)), β, b1Impl, by rwa [sub_add_cancel] at b2Impl⟩

variable {k : Type} [NormedField k] {r : ℕ} {e : ℚ → k} {θ : ExplicitBoundsCarrier n → k}

theorem normEqOne_9 (h : EvenSubmoduleCardAddSubgroupData r e θ) (s : ℚ) : ‖e s‖ = 1 := by
  have e1 : ‖e 1‖ = 1 := by simp [h.one]
  have e0 : ‖e 0‖ = 1 := by
    have := congrArg norm (h.add 1 0)
    rwa [add_zero, norm_mul, e1, one_mul, eq_comm] at this
  have p : ∀ (m : ℕ) t, ‖e (m * t)‖ = ‖e t‖ ^ m := fun m t => by
    induction m with
    | zero => simpa using e0
    | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, norm_mul, ih, pow_succ]
  have z : ∀ m : ℕ, ‖e m‖ = 1 := fun m => by simpa [e1] using p m 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) s.den_ne_zero, ← p, mul_comm, Rat.mul_den_eq_num]
  obtain ⟨m, k | k⟩ := s.num.eq_nat_or_neg <;> rw [k]
  · exact z m
  · have := congrArg norm (h.add (-m) m)
    rw [neg_add_cancel, norm_mul, z, e0, mul_one] at this
    simpa using this.symm

theorem prodLeSum_7 [IsUltrametricDist k] (h : EvenSubmoduleCardAddSubgroupData r e θ)
    (hr : r ≠ 0) (h₁ : ‖(r : k)‖ = 1) {ι : Type}
    [Fintype ι] (hι : Fintype.card ι = 2 * r) (v : ι → ExplicitBoundsCarrier n) :
    ∃ β ∈ addSubgroupInProof_36 n r, ∏ i, ‖θ (v i)‖ ≤ ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + β)‖ := by
  have aevalIff_2 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have : NeZero r := ⟨hr⟩
  let σ := (Fintype.equivFinOfCardEq hι).symm
  obtain ⟨c, hc⟩ := h.prodLeSum
  have e1 := congrArg norm (hc fun i => v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j)
  have e2 : ∑ i, (v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j) = -∑ j, v j := by
    rw [Finset.sum_sub_distrib, σ.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ aevalIff_2, two_smul]
    abel
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : FactorialCarrier n r =>
    ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + explicitBounds_9 b)‖
  refine ⟨explicitBounds_9 b, ⟨fun i _ => ⟨(b.1 i : ℕ), ?_⟩, fun i _ => ⟨(b.2 i : ℕ), ?_⟩⟩, ?_⟩
  · simp [explicitBounds_9, mul_div_cancel₀ _ aevalIff_2]
  · simp [explicitBounds_9, mul_div_cancel₀ _ aevalIff_2]
  simp only [e2, smul_neg, sub_neg_eq_add, sub_add_cancel, norm_mul, norm_pow, h₁, one_pow, one_mul,
    norm_prod] at e1
  rw [← σ.prod_comp, e1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b' _ => ?_
  rw [norm_mul, normEqOne_9 h, one_mul, norm_prod]
  exact (σ.prod_comp fun i => ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + explicitBounds_9 b')‖).trans_le
    (hb b')

end

theorem EvenSubmoduleCardAddSubgroupData.submoduleDistinct_3 {k : Type} [NormedField k]
    [IsUltrametricDist k] {r : ℕ} {e : ℚ → k}
    {θ : ExplicitBoundsCarrier n → k} (h : EvenSubmoduleCardAddSubgroupData r e θ) (hr : 2 ≤ r) (h₁ : ‖(r : k)‖ = 1)
      (h₂ : SubmoduleCondition_71 r θ)
    (h₃ : ∀ N : ℕ, N ≠ 0 → ∃ ρ : ℝ, 1 < ρ ∧ ∀ a j, (N * r ^ j) • a ∈ submoduleInProof_55 n →
      θ a = 0 ∨ ∃ z : ℤ, ‖θ a‖ = ρ ^ z) :
    ∃ a₀, θ a₀ ≠ 0 ∧ ∀ a, ‖θ a‖ ≤ ‖θ a₀‖ ∧ ∃ b, r • b ∈ submoduleInProof_55 n ∧
      ‖θ (a + b)‖ = ‖θ a₀‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, C, hl⟩ := h₂
  have aevalIff_2 : ((q + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have f2 : ∀ a, ∀ l ∈ submoduleInProof_55 n, ‖θ (a + l)‖ = ‖θ a‖ := fun a l hl => by
    rw [h.mapsToIdentity a l hl, norm_mul, normEqOne_9 h, one_mul]
  have key : ∀ N : ℕ, N ≠ 0 → ∃ M, 0 < M ∧ ∀ a ∈ addSubgroupInProof_36 n N,
    (∀ b ∈ addSubgroupInProof_36 n (q + 2), ‖θ (a + b)‖ ≤ M) ∧
      ∃ b ∈ addSubgroupInProof_36 n (q + 2), ‖θ (a + b)‖ = M := fun N hN => by
    obtain ⟨ρ, hρ, hvImpl⟩ := h₃ N hN
    refine addSubgroupEqM (f := fun a => ‖θ a‖) (fun _ =>
      norm_nonneg _) (fun a => by rw [h.even]) f2 ?_ ?_
      (j := j) (C := C) (fun a b hb => (hl a b hb).imp fun _ k =>
        ⟨k.1, norm_pos_iff.2 k.2.1, k.2.2⟩) hN hρ
      fun i a ha => (hvImpl a i ha).imp_left norm_eq_zero.2
    · rintro z c _ rfl
      simpa only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        prodLeSum_7 h (by omega) h₁ (ι := Option (Fin (2 * q + 3))) (by
          simp; ring) fun o => o.elim z fun _ => c
    · rintro a b c _ rfl
      have := prodLeSum_7 h (by
        omega) h₁ (ι := Option (Option (Fin (q + 2) ⊕ Fin q))) (by simp; ring)
        fun o => o.elim a fun o => o.elim (-a) (Sum.elim (fun _ => b) fun _ => c)
      simp only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum_type,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h.even, add_neg_cancel_left] at this
      rwa [smul_add, ← Nat.cast_smul_eq_nsmul ℚ (q + 2), inv_smul_smul₀ aevalIff_2] at this
  obtain ⟨M, M0, hM⟩ := key 1 one_ne_zero
  obtain ⟨k1Impl, a₀, k2Impl, k3⟩ := hM 0 (zero_mem _)
  simp only [zero_add] at k1Impl k3
  refine ⟨a₀, norm_pos_iff.1 (k3 ▸ M0), fun a => ?_⟩
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, N ≠ 0 ∧ a ∈ addSubgroupInProof_36 n N := by
    have : ∀ (x : ℚ) (N : ℕ), x.den ∣ N → N • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
      rintro x _ ⟨c, rfl⟩
      exact ⟨c * x.num, by simp [← Rat.mul_den_eq_num]; ring⟩
    exact ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _), fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)⟩
  obtain ⟨M', -, hM'⟩ := key N hN
  obtain ⟨k4, b, k5, k6⟩ := hM' 0 (zero_mem _)
  simp only [zero_add] at k4 k6
  obtain rfl : M' = ‖θ a₀‖ := le_antisymm (k6 ▸ k3 ▸ k1Impl b k5) (k4 _ k2Impl)
  exact ⟨by simpa using (hM' a ha).1 0 (zero_mem _), (hM' a ha).2⟩

end ExplicitBounds.ThetaFunctions

section

open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {E : ℚ →
    algebraicClosureInProof} {θ : ExplicitBoundsCarrier n → algebraicClosureInProof}
  {Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {e : algebraicClosureInProof →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ExplicitBoundsCarrier n)} {R : Finset (ExplicitBoundsCarrier n)} {F : FinInProof n → ℂ}

def ExplicitBoundsCondition_5 (Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n))
    (g : algebraicClosureInProof_2 M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem submoduleMembership_65 (h : AlgebraicClosureAddMonoidEndConstr E θ Φ) (g : algebraicClosureInProof_2 M) {N : ℕ}
    (hN : N ≠ 0) : ∃ U, SubmoduleCondition_35 E θ g.1 N U ∧
    (∀ a : ExplicitBoundsCarrier n, N • a ∈ submoduleInProof_55 n → Φ g a = U a) ∧
      ∀ A, A ∣ N → ExplicitBoundsCondition_5 Φ g A → ∀ a, A • a ∈ submoduleInProof_55 n →
        U a - a ∈ submoduleInProof_55 n := by
  obtain ⟨U, u1, primrecGtUnpair⟩ := h.law g N hN
  refine ⟨U, u1, primrecGtUnpair, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← primrecGtUnpair a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem submoduleMembership_33 {A B : ℕ} (h : A ∣ B) {a : ExplicitBoundsCarrier n}
    (ha : A • a ∈ submoduleInProof_55 n) : B • a ∈ submoduleInProof_55 n :=
  addSubgroupBound_3 h ha

theorem wittVectorSubmoduleMembershipEq (h : AlgebraicClosureAddMonoidEndConstr E θ Φ) {g : algebraicClosureInProof_2 M} {m : ℕ}
    (hm : m ≠ 0) (f : ExplicitBoundsCondition_5 Φ g (2 * m ^ 2))
    {a : ExplicitBoundsCarrier n} (ha : m • a ∈ submoduleInProof_55 n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, wittVector⟩ := submoduleMembership_65 h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := addIdentity_126 (h.matrixInProof_21 2 le_rfl) hm (wittVector _ dvd_rfl f) ha
  rw [(u1.2 a (submoduleMembership_33 ⟨2 * m, by ring⟩ ha)).1, y2,
    (h.matrixInProof_21 2 le_rfl).mapsToIdentity _ _ y1Impl, hRLeY, one_mul]

theorem isCoprimeIffCoprimePowRight {g : algebraicClosureInProof_2 M} {A : ℕ} (hA : A ≠ 0) (h₁ : ExplicitBoundsCondition_5 Φ g A)
    (h₂ : ∀ j, ExplicitBoundsCondition_5 Φ g (2 ^ j)) (j : ℕ) : ExplicitBoundsCondition_5 Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := coprimeDvdPow (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem existsNumberFieldAlgebraicClosure (h : AlgebraicClosureAddMonoidEndConstr E θ Φ) {A : ℕ} (hA : A ≠ 0) :
    ∃ (K : intermediateFieldAlgebraicClosure_2) (_ : NumberField K) (le : M ≤ K),
    ∀ g : algebraicClosureInProof_2 K, ExplicitBoundsCondition_5 Φ (restrictImpl le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set algebraicClosureInProof)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set algebraicClosureInProof), ⟨⟩, le_sup_left, fun g =>
    hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem submoduleDistinct_4 (h : AlgebraicClosureAddMonoidEndConstr E θ Φ)
    (k : AlgebraicClosureMatrixExpConstrData e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : algebraicClosureInProof →+* PadicAlgCl l) (u : ∀ g : algebraicClosureInProof_2 M, ExplicitBoundsCondition_4 ι 1 g.1 → ∀ j,
      ExplicitBoundsCondition_5 Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ submoduleInProof_55 n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ submoduleInProof_55 n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, valuationBound⟩ :=
    (ringHomOneNeZeroGt_2 (h.matrixInProof_21 2 le_rfl) ι).submoduleDistinct_3 le_rfl
    (padicAlgClEqOne_2 h2)
    (submoduleConditionGt_4 k.sg le_rfl e k.polynomialMvPolynomial ι) fun N inlInr_2 => by
      obtain ⟨K, _, le, hK⟩ := existsNumberFieldAlgebraicClosure h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, realInProof_37, hρ⟩ := normEqPow_3 ι K
      refine ⟨ρ, realInProof_37, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := PlaceImpl.isAlgClosureAlgebraicClosure K l ι (θ a) fun g hg =>
        wittVectorSubmoduleMembershipEq h (g := restrictImpl le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact isCoprimeIffCoprimePowRight (by positivity) (hK g) (u _ hg) _) ha
      by_cases finsuppStrictBound : w = 0
      · left
        simpa [finsuppStrictBound] using hw
      · exact Or.inr (hw ▸ hρ w finsuppStrictBound)
  obtain ⟨b, b1Impl, b2Impl⟩ := (valuationBound 0).2
  rw [zero_add] at b2Impl
  refine ⟨b, b1Impl, fun d => z0 (norm_eq_zero.1 (by rw [← b2Impl, d, map_zero, norm_zero])), ?_⟩
  rwa [b2Impl]

end ExplicitBounds.ThetaFunctions

end
