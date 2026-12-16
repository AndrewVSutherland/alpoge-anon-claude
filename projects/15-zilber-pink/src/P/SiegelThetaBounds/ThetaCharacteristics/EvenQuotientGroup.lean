import P.SiegelThetaBounds.ThetaCharacteristics.ValuationEven

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.hPowIdentity_8
open Matrix SiegelModularVarieties.GaloisOrbitLemmas
variable {g : ℕ}

lemma rangeEqAeval (a b : LtImpl g) : aevalIdentity_2 a b = ∑ j, (a (.inr j) * b (.inl j) - a (.inl j) * b (.inr j)) := by
  have : J (Fin g) ℤ *ᵥ b = Sum.elim (fun j => - b (.inr j)) (fun j => b (.inl j)) := by
    rw [J, fromBlocks_mulVec]; ext (j | j) <;> simp [neg_mulVec]
  rw [aevalIdentity_2, this, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
lemma aevalIdentityIdentity_26 (a b : LtImpl g) : aevalIdentity_2 b a = -aevalIdentity_2 a b := by
  rw [rangeEqAeval, rangeEqAeval, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
@[simp] lemma aevalIdentityEqZero_9 (a : LtImpl g) : aevalIdentity_2 a a = 0 := by have := aevalIdentityIdentity_26 a a; omega
@[simp] lemma aevalIdentityIdentity_12 (a b c : LtImpl g) : aevalIdentity_2 (a + b) c = aevalIdentity_2 a c + aevalIdentity_2 b c := by simp [aevalIdentity_2, add_dotProduct]
@[simp] lemma aevalIdentityIdentity_10 (a b c : LtImpl g) : aevalIdentity_2 a (b + c) = aevalIdentity_2 a b + aevalIdentity_2 a c := by
  simp [aevalIdentity_2, mulVec_add, dotProduct_add]
@[simp] lemma aevalIdentityIdentity_9 (k : ℤ) (a b : LtImpl g) : aevalIdentity_2 (k • a) b = k * aevalIdentity_2 a b := by
  rw [aevalIdentity_2, aevalIdentity_2, smul_dotProduct, smul_eq_mul]
@[simp] lemma aevalIdentityIdentity_13 (k : ℤ) (a b : LtImpl g) : aevalIdentity_2 a (k • b) = k * aevalIdentity_2 a b := by
  rw [aevalIdentity_2, aevalIdentity_2, mulVec_smul, dotProduct_smul, smul_eq_mul]
@[simp] lemma aevalIdentityIdentity_40 (a b : LtImpl g) : aevalIdentity_2 (-a) b = -aevalIdentity_2 a b := by simp [aevalIdentity_2]
@[simp] lemma aevalIdentityIdentity_95 (a b : LtImpl g) : aevalIdentity_2 a (-b) = -aevalIdentity_2 a b := by simp [aevalIdentity_2, mulVec_neg]
@[simp] lemma aevalIdentityIdentity_20 (a b c : LtImpl g) : aevalIdentity_2 (a - b) c = aevalIdentity_2 a c - aevalIdentity_2 b c := by
  rw [sub_eq_add_neg, aevalIdentityIdentity_12, aevalIdentityIdentity_40]; ring
@[simp] lemma aevalIdentityIdentity_44 (a b c : LtImpl g) : aevalIdentity_2 a (b - c) = aevalIdentity_2 a b - aevalIdentity_2 a c := by
  rw [sub_eq_add_neg, aevalIdentityIdentity_10, aevalIdentityIdentity_95]; ring
@[simp] lemma aevalIdentityEqZero_7 (a : LtImpl g) : aevalIdentity_2 0 a = 0 := by simp [aevalIdentity_2]
@[simp] lemma aevalIdentityEqZero_4 (a : LtImpl g) : aevalIdentity_2 a 0 = 0 := by simp [aevalIdentity_2]
lemma powIdentity_23 (k : ℤ) (n : LtImpl g) : mvPolynomialPolynomial_3 (k • n) = k ^ 2 * mvPolynomialPolynomial_3 n := by
  rw [mvPolynomialPolynomial_3, mvPolynomialPolynomial_3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : LtImpl g → F}

lemma mulEqOne_39 (S : EvenAevalIdentityValuationData h ζ u) (a : ℤ) : ζ a * ζ (-a) = 1 := by rw [← S.addLePow_4, add_neg_cancel, S.z0]
lemma isUnitInProof_23 (S : EvenAevalIdentityValuationData h ζ u) (a : ℤ) : IsUnit (ζ a) := IsUnit.of_mul_eq_one _ (mulEqOne_39 S a)
lemma mulEqPow_5 (S : EvenAevalIdentityValuationData h ζ u) (a : ℤ) (n : ℕ) : ζ (n * a) = ζ a ^ n := by
  induction n with
  | zero => simp [S.z0]
  | succ n ih => rw [pow_succ, ← ih, ← S.addLePow_4]; congr 1; push_cast; ring
lemma castMatrix_2 (S : EvenAevalIdentityValuationData h ζ u) {t : ℤ} (ht : ζ t = 1) (n : ℤ) : ζ (t * n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [mul_comm, mulEqPow_5 S, ht, one_pow]
  · have := mulEqOne_39 S (k * t)
    rw [mulEqPow_5 S, ht, one_pow, one_mul] at this
    rw [← this]; congr 1; ring
lemma powEqOne_7 (S : EvenAevalIdentityValuationData h ζ u) (n : ℤ) : ζ (8 * h ^ 2 * n) = 1 := by
  refine castMatrix_2 S ?_ n
  have : 8 * h ^ 2 = 4 * h ^ 2 + 4 * h ^ 2 := by ring
  rw [this, S.addLePow_4, S.hPowIdentity_5]; ring
lemma mulOneMatrixIdentityEq (S : EvenAevalIdentityValuationData h ζ u) {a b : ℤ} (n : ℤ) (e : a = b + 8 * h ^ 2 * n) : ζ a = ζ b := by
  rw [e, S.addLePow_4, powEqOne_7 S, mul_one]
lemma matrixIdentity_160 (S : EvenAevalIdentityValuationData h ζ u) (a n : LtImpl g) : u (a + (4 * h) • n) = ζ (4 * h * aevalIdentity_2 n a) * u a := by
  have : (4 * h) • n = (2 * h) • ((2 : ℤ) • n) := by module
  rw [this, S.mapsToIdentity, powIdentity_23, aevalIdentityIdentity_9]
  congr 1
  exact mulOneMatrixIdentityEq S (2 * mvPolynomialPolynomial_3 n) (by ring)

lemma evenMapMulGt {F' : Type} [CommRing F'] (S : EvenAevalIdentityValuationData h ζ u) (f : F →+* F') :
    EvenAevalIdentityValuationData h (fun n => f (ζ n)) (fun a => f (u a)) where
  z0 := by simp [S.z0]
  addLePow_4 a b := by simp [S.addLePow_4]
  hPowIdentity_5 := by simp [S.hPowIdentity_5]
  even a := by simp [S.even]
  mapsToIdentity a n := by simp only [S.mapsToIdentity, map_mul]
  cardEqSum := S.cardEqSum.imp fun s R a b c d y e => by
    have := congrArg f (R a b c d y e)
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using this
lemma evenMapMul {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : EvenAevalIdentityValuationData h (fun n => f (ζ n)) (fun a => f (u a))) : EvenAevalIdentityValuationData h ζ u where
  z0 := hf (by simpa using S.z0)
  addLePow_4 a b := hf (by simpa using S.addLePow_4 a b)
  hPowIdentity_5 := hf (by simpa using S.hPowIdentity_5)
  even a := hf (S.even a)
  mapsToIdentity a n := hf (by simpa only [map_mul] using S.mapsToIdentity a n)
  cardEqSum := S.cardEqSum.imp fun s R a b c d y e => hf (by
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)
lemma mulGt_6 (S : EvenAevalIdentityValuationData h ζ u) (κ : F) : EvenAevalIdentityValuationData h ζ (fun a => κ * u a) where
  z0 := S.z0
  addLePow_4 := S.addLePow_4
  hPowIdentity_5 := S.hPowIdentity_5
  even a := by simp [S.even]
  mapsToIdentity a n := by simp only [S.mapsToIdentity]; ring
  cardEqSum := S.cardEqSum.imp fun s R a b c d y e => by
    have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
    simp only [Finset.mul_sum] at this
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))
lemma powGt_100 (k : ℤ) (S : EvenAevalIdentityValuationData (k * h) ζ u) :
    EvenAevalIdentityValuationData h (fun n => ζ (k ^ 2 * n)) (fun a => u (k • a)) where
  z0 := by simp [S.z0]
  addLePow_4 a b := by rw [mul_add, S.addLePow_4]
  hPowIdentity_5 := by rw [← S.hPowIdentity_5]; congr 1; ring
  even a := by rw [smul_neg, S.even]
  mapsToIdentity a n := by
    have : k • (a + (2 * h) • n) = k • a + (2 * (k * h)) • n := by module
    rw [this, S.mapsToIdentity, aevalIdentityIdentity_13]; congr 2; ring
  cardEqSum := S.cardEqSum.imp fun s R a b c d y e => by
    have e' : k • a + k • b + k • c + k • d + (2 : ℤ) • (k • y) = 0 := by
      have := congrArg (fun t => k • t) e
      simp only [smul_zero] at this
      rw [← this]; module
    rw [R _ _ _ _ _ e']
    refine Finset.sum_congr rfl fun m _ => ?_
    have q : ∀ x : LtImpl g, k • x + k • y + (k * h) • relIndexIdentity m = k • (x + y + h • relIndexIdentity m) := fun x => by module
    rw [q, q, q, q, aevalIdentityIdentity_9]; congr 2; ring
lemma subgroupGt_3 (k : ℤ) (H : subgroupInProof_19 (k * h) u) : subgroupInProof_19 h (fun a => u (k • a)) := fun a => by
  obtain ⟨m, hm⟩ := H (k • a)
  refine ⟨m, ?_⟩
  have : k • (a + h • m) = k • a + (k * h) • m := by module
  simpa only [this] using hm
end ring

lemma rangeInProof_31 {α : Type} (f : LtImpl g → α) {N : ℤ} (hN : N ≠ 0) (hf : ∀ a n, f (a + N • n) = f a) :
    (Set.range f).Finite := by
  refine ((Set.finite_Icc (0 : LtImpl g) fun _ => |N|).image f).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun i => a i % N, ⟨fun i => Int.emod_nonneg _ hN, fun i => (Int.emod_lt_abs _ hN).le⟩, ?_⟩
  rw [← hf _ fun i => a i / N]
  congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.emod_add_mul_ediv _ _
lemma finrankIdentityBound {α : Type} [LinearOrder α] (f : LtImpl g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id (rangeInProof_31 f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩
lemma existsExistsMinImageRange {α : Type} [LinearOrder α] (f : LtImpl g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ id (rangeInProof_31 f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩

lemma subtypeIdentity_2 {Q ι : Type} [AddCommGroup Q] (p : ι → Q) (hf : (Set.range p).Finite)
    (h : ∀ a, ∃ b c, p a = (2 : ℤ) • (p b + p c)) : ∃ D : ℕ, Odd D ∧ ∀ a, D • p a = 0 := by
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (Submodule.span ℤ (Set.range p)) (Submodule.fg_span hf) (by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, c, e⟩ := h a
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
        (add_mem (Submodule.subset_span ⟨b, rfl⟩) (Submodule.subset_span ⟨c, rfl⟩)))
  rw [Ideal.mem_span_singleton] at hr
  refine ⟨r.natAbs, ?_, fun a => ?_⟩
  · rw [Int.natAbs_odd]; obtain ⟨k, hk⟩ := hr; exact ⟨k, by omega⟩
  · have := h0 _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq r with e | e
    · rw [← e]; exact this
    · rw [← neg_eq_zero, ← neg_smul, ← e]; exact this

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure EvenEvenData (h : ℤ) (φ ψ : LtImpl g → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  cardEqSum : ∀ a b c d y : LtImpl g, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : LtImpl g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • m) * φ (b + y + h • m) * φ (c + y + h • m) * φ (d + y + h • m)
  le : ∀ a m, φ (a + h • m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • m) = ψ a
variable {h l : ℤ} {φ ψ : LtImpl g → Γ}

lemma EvenEvenData.le1Impl (T : EvenEvenData h φ ψ) (a b m : LtImpl g) (e : b = a + h • m) : φ b ≤ ψ a := e ▸ T.le a m
lemma EvenEvenData.le2Impl (T : EvenEvenData h φ ψ) (a b m : LtImpl g) (e : b = -(a + h • m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma EvenEvenData.mapsToIdentity (T : EvenEvenData h φ ψ) (a n : LtImpl g) : ψ (a + h • n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • n)
    rw [← hm]; exact T.le1Impl _ _ (n + m) (by module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.le1Impl _ _ (m - n) (by module)

lemma EvenEvenData.addLePow_189 (T : EvenEvenData (2 * l) φ ψ) (X Y : LtImpl g) :
    ∃ s : LtImpl g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 ≤ (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨prodEqMul, h2⟩ := T.ex (X - Y)
  obtain ⟨maxLeMaxRightMap, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + prodEqMul + (2 : ℤ) • maxLeMaxRightMap := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.cardEqSum (X + Y + (2 * l) • m1) (X - Y + (2 * l) • prodEqMul) (0 + (2 * l) • maxLeMaxRightMap)
    (0 + (2 * l) • maxLeMaxRightMap) (-X - l • s) (by rw [hs]; module)
  rw [h1, h2, h3] at hm
  refine ⟨s, hm.trans ?_⟩
  have e1 := T.le1Impl (Y + l • s) (X + Y + (2 * l) • m1 + (-X - l • s) + (2 * l) • m) (m1 + m - s) (by module)
  have e2 := T.le2Impl (Y + l • s) (X - Y + (2 * l) • prodEqMul + (-X - l • s) + (2 * l) • m) (-prodEqMul - m) (by module)
  have e3Impl := T.le2Impl (X + l • s) (0 + (2 * l) • maxLeMaxRightMap + (-X - l • s) + (2 * l) • m) (-maxLeMaxRightMap - m) (by module)
  calc _ ≤ ψ (Y + l • s) * ψ (Y + l • s) * ψ (X + l • s) * ψ (X + l • s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) e3Impl) e3Impl
    _ = _ := by rw [sq]; ac_rfl
lemma EvenEvenData.powLeAdd_22 (T : EvenEvenData (2 * l) φ ψ) (X Y s : LtImpl g) :
    (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • s)
  obtain ⟨n2Impl, h2⟩ := T.ex (Y + l • s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • s + (2 * l) • n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • s + (2 * l) • n2Impl := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.cardEqSum p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.le1Impl 0 (p + -p + (2 * l) • m) m (by module)
  have e2 := T.le2Impl (X - Y) (q + -p + (2 * l) • m) (n1 - n2Impl - m) (by rw [hp, hq]; module)
  have e3Impl := T.le2Impl (X + Y) (-q + -p + (2 * l) • m) (s + n1 + n2Impl - m) (by rw [hp, hq]; module)
  calc _ = ψ (X + l • s) * ψ (X + l • s) * ψ (Y + l • s) * ψ (Y + l • s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2) e3Impl
    _ = _ := by ac_rfl
lemma EvenEvenData.logBound_4 (T : EvenEvenData (2 * l) φ ψ) (X Y : LtImpl g) :
    ∃ s : LtImpl g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨s, hs⟩ := T.addLePow_189 X Y
  exact ⟨s, le_antisymm hs (T.powLeAdd_22 X Y s)⟩

lemma EvenEvenData.zMemSubmodule (T : EvenEvenData (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) (H : Subgroup Γˣ)
    (hc : ∀ c, Units.mk0 _ (h0 (l • c)) ∈ H) : ∃ D : ℕ, Odd D ∧ ∀ a, Units.mk0 _ (h0 a) ^ D ∈ H := by
  obtain ⟨k, hk⟩ := hl
  let p : LtImpl g → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (h0 a))
  have p1 : ∀ c, p (l • c) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (hc c)
  have p0 : p 0 = 1 := by simpa using p1 0
  obtain ⟨D, hD, hp⟩ := subtypeIdentity_2 (fun a => Additive.ofMul (p a))
    (rangeInProof_31 _ (N := 2 * l) (by omega) fun a n => by simp only [p, T.mapsToIdentity]) fun a => by
      obtain ⟨s, hs⟩ := T.logBound_4 ((-k) • a + l • a) ((-k) • a)
      have e1 : (-k) • a + l • a + (-k) • a = a := by rw [hk]; module
      have e2 : (-k) • a + l • a - (-k) • a = l • a := by module
      rw [e1, e2] at hs
      refine ⟨(-k) • a + l • a + l • s, (-k) • a + l • s, ?_⟩
      have : p a * p (l • a) * p 0 * p 0 = (p ((-k) • a + l • a + l • s) * p ((-k) • a + l • s)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext; simpa using hs
      rw [p1, p0, mul_one, mul_one, mul_one] at this
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul]
  refine ⟨D, hD, fun a => ?_⟩
  have := hp a
  rw [← ofMul_pow, ofMul_eq_zero] at this
  exact (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)

lemma EvenEvenData.isUnitGtElim (T : EvenEvenData (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, ∃ n : ℤ, ψ (l • c) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, ∃ k : ℤ, ψ a ^ (D * e) = t ^ k := by
  obtain ⟨D, hD, hp⟩ := T.zMemSubmodule hl h0 ((Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)) fun c => by
    obtain ⟨n, hn⟩ := hc c
    exact ⟨n, by ext; simpa using hn.symm⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]; simpa using this.symm

lemma EvenEvenData.algebIdentity (T : EvenEvenData (2 * l) φ ψ) (hl : l ≠ 0) (h0 : ∀ a, ψ a ≠ 0) (hc : ∀ c, ψ (l • c) = 1)
    (a : LtImpl g) : ψ a = 1 := by
  have z : ψ 0 = 1 := by simpa using hc 0
  have up : ∀ a, ψ a ≤ 1 := by
    obtain ⟨b, hb⟩ := finrankIdentityBound ψ (N := 2 * l) (by omega) T.mapsToIdentity
    have := T.powLeAdd_22 b b 0
    rw [smul_zero, add_zero, sub_self, z, mul_one, mul_one, mul_one] at this
    have h3 : ψ b ^ 3 * ψ b ≤ 1 * ψ b := by
      rw [one_mul]; refine le_trans (le_of_eq ?_) (this.trans (hb _)); rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 b))
    exact fun a => (hb a).trans ((pow_le_one_iff_of_nonneg zero_le' (by norm_num)).1 h4)
  have key : ∀ a, ∃ s, ∀ s', ψ (a + l • s') ≤ ψ (a + l • s) := fun a =>
    finrankIdentityBound (fun s => ψ (a + l • s)) (N := 2) (by norm_num) fun s n => by
      have : a + l • (s + (2 : ℤ) • n) = a + l • s + (2 * l) • n := by module
      rw [this, T.mapsToIdentity]
  choose s hs using key
  obtain ⟨b, hb⟩ := existsExistsMinImageRange (fun a => ψ (a + l • s a)) hl fun a n => by
    apply le_antisymm
    · refine le_trans (le_of_eq ?_) (hs a (n + s (a + l • n))); congr 1; module
    · refine le_trans (le_of_eq ?_) (hs (a + l • n) (s a - n)); congr 1; module
  have hb1 : 1 ≤ ψ (b + l • s b) := by
    obtain ⟨r, hr⟩ := T.addLePow_189 (b + l • s (b + b)) b
    have e1 : b + l • s (b + b) + b = b + b + l • s (b + b) := by module
    have e2 : b + l • s (b + b) - b = l • s (b + b) := by module
    have e3Impl : b + l • s (b + b) + l • r = b + l • (s (b + b) + r) := by module
    rw [e1, e2, e3Impl, hc, z, mul_one, mul_one, mul_one] at hr
    have h3 : 1 * ψ (b + l • s b) ≤ ψ (b + l • s b) ^ 3 * ψ (b + l • s b) := by
      rw [one_mul]
      refine ((hb _).trans hr).trans (le_trans (pow_le_pow_left₀ zero_le' (mul_le_mul' (hs _ _) (hs _ _)) 2)
        (le_of_eq ?_))
      rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 _))
    exact (one_le_pow_iff_of_nonneg zero_le' (by norm_num)).1 h4
  have h1 : ψ (a + l • s a) = 1 := le_antisymm (up _) (hb1.trans (hb a))
  have := T.powLeAdd_22 (a + l • s a) (l • s a) 0
  rw [smul_zero, add_zero, add_zero, h1, hc, z, add_sub_cancel_right] at this
  refine le_antisymm (up a) ?_
  simp only [mul_one, one_pow] at this
  exact this.trans (mul_le_of_le_one_left' (up _))
end trop

end SiegelModularVarieties.hPowIdentity_8
