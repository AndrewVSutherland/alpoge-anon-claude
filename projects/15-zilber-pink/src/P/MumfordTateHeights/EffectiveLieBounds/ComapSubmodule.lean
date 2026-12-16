import P.SiegelThetaBounds.ThetaNullValues.OddIsLeft
import P.MumfordTateHeights.EffectiveLieBounds.NsmulNonnegEven
import P.MumfordTateHeights.EffectiveLieBounds.AlgebraicIndependentAlgebraMap

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8 OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity EvenAevalIdentityValuationData)
variable {g r : ℕ}

def pp : LtImpl (g + r) →ₗ[ℤ] LtImpl g := LinearMap.funLeft ℤ ℤ fun i => e3Impl g r (.inl i)
def prodIdentity_5 : LtImpl (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => e3Impl g r (.inr (.inl j))
def wt : LtImpl (g + r) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.funLeft ℤ ℤ fun j => e3Impl g r (.inr (.inr j))
def vAddRingChar (g : ℕ) (w : Fin r → ℤ) : LtImpl (g + r) := Sum.elim 0 (Sum.elim 0 w) ∘ (e3Impl g r).symm
lemma aEqB_11 {x y : LtImpl (g + r)} (h1 : pp x = pp y) (h2 : prodIdentity_5 x = prodIdentity_5 y) (h3 : wt x = wt y) : x = y := by
  ext i
  obtain ⟨i | j | j, rfl⟩ := (e3Impl g r).surjective i
  exacts [congrFun h1 i, congrFun h2 j, congrFun h3 j]
@[simp] lemma addEqA (a : LtImpl g) : pp (inrGtEqMatrix a : LtImpl (g + r)) = a := by ext i; simp [pp, inrGtEqMatrix]
@[simp] lemma prodIdentityEqZero_3 (a : LtImpl g) : prodIdentity_5 (inrGtEqMatrix a : LtImpl (g + r)) = 0 := by ext i; simp [prodIdentity_5, inrGtEqMatrix]
@[simp] lemma addEqZero_7 (a : LtImpl g) : wt (inrGtEqMatrix a : LtImpl (g + r)) = 0 := by ext i; simp [wt, inrGtEqMatrix]
@[simp] lemma valueEqZero_707 (w : Fin r → ℤ) : pp (vAddRingChar g w) = 0 := by ext i; simp [pp, vAddRingChar]
@[simp] lemma prodIdentityEqZero_2 (w : Fin r → ℤ) : prodIdentity_5 (vAddRingChar g w) = 0 := by ext i; simp [prodIdentity_5, vAddRingChar]
@[simp] lemma wIdentity_11 (w : Fin r → ℤ) : wt (vAddRingChar g w) = w := by ext i; simp [wt, vAddRingChar]
lemma lowEqSingle (j : Fin r) : low ℤ g j = Pi.single (e3Impl g r (.inr (.inl j))) 1 := rfl
@[simp] lemma lowEqZero_2 (j : Fin r) : pp (low ℤ g j) = 0 := by ext i; simp [pp, lowEqSingle]
@[simp] lemma lowEqZero_3 (j : Fin r) : wt (low ℤ g j) = 0 := by ext i; simp [wt, lowEqSingle]
@[simp] lemma prodIdentityEqSingle (j : Fin r) : prodIdentity_5 (low ℤ g j) = Pi.single j 1 := by ext i; simp [prodIdentity_5, lowEqSingle, Pi.single_apply]
lemma inrGtIdentity (a b : LtImpl g) : (inrGtEqMatrix (a + b) : LtImpl (g + r)) = inrGtEqMatrix a + inrGtEqMatrix b := aEqB_11 (by simp) (by simp) (by simp)
lemma addEqSub_4 (a b : LtImpl g) : (inrGtEqMatrix (a - b) : LtImpl (g + r)) = inrGtEqMatrix a - inrGtEqMatrix b := aEqB_11 (by simp) (by simp) (by simp)
lemma addIdentity_299 (a : LtImpl g) : (inrGtEqMatrix (-a) : LtImpl (g + r)) = -inrGtEqMatrix a := aEqB_11 (by simp) (by simp) (by simp)
lemma oneIdentity_58 : (inrGtEqMatrix 0 : LtImpl (g + r)) = 0 := aEqB_11 (by simp) (by simp) (by simp)
lemma mapSmulElim (k : ℤ) (a : LtImpl g) : (inrGtEqMatrix (k • a) : LtImpl (g + r)) = k • inrGtEqMatrix a :=
  aEqB_11 (by rw [map_smul, addEqA, addEqA]) (by rw [map_smul, prodIdentityEqZero_3, prodIdentityEqZero_3, smul_zero])
    (by rw [map_smul, addEqZero_7, addEqZero_7, smul_zero])
lemma uniformBounds_28 (x y : LtImpl (g + r)) : aevalIdentity_2 x y = aevalIdentity_2 (pp x) (pp y) + (wt x ⬝ᵥ prodIdentity_5 y - prodIdentity_5 x ⬝ᵥ wt y) := by
  rw [rangeEqAeval, rangeEqAeval, Fin.sum_univ_add, dotProduct, dotProduct, ← Finset.sum_sub_distrib]; rfl
lemma aevalIdentityIdentity_107 (a : LtImpl g) (y : LtImpl (g + r)) : aevalIdentity_2 (inrGtEqMatrix a) y = aevalIdentity_2 a (pp y) := by simp [uniformBounds_28]
lemma aevalIdentityIdentity_55 (a : LtImpl g) (y : LtImpl (g + r)) : aevalIdentity_2 y (inrGtEqMatrix a) = aevalIdentity_2 (pp y) a := by simp [uniformBounds_28]

structure subringInProof_5 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : LtImpl (g + r) → F) : Prop where
  pure : EvenAevalIdentityValuationData h ζ fun a => u (inrGtEqMatrix a)
  even : ∀ a, u (-a) = u a
  mapsToIdentity : ∀ a n, u (a + (2 * h) • inrGtEqMatrix n) = ζ (4 * h ^ 2 * mvPolynomialPolynomial_3 n + 2 * h * aevalIdentity_2 (inrGtEqMatrix n) a) * u a
  low : ∀ a d, pp d = 0 → wt d = 0 → u (a + d) = ζ (aevalIdentity_2 d a) * u a
  cardEqSum : ∃ s : (idealMvPowerSeries_2 g → Fin 2) → ℤ, ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ e : idealMvPowerSeries_2 g → Fin 2, ζ (4 * h ^ 2 * s e + 2 * h * aevalIdentity_2 y (inrGtEqMatrix (relIndexIdentity e))) *
      (u (a + y + h • inrGtEqMatrix (relIndexIdentity e)) * u (b + y + h • inrGtEqMatrix (relIndexIdentity e)) * u (c + y + h • inrGtEqMatrix (relIndexIdentity e)) * u (d + y + h • inrGtEqMatrix (relIndexIdentity e)))
def rootsInProof {F : Type} [CommRing F] (h : ℤ) (u : LtImpl (g + r) → F) : Prop := ∀ a, ∃ e, u (a + h • inrGtEqMatrix e) ≠ 0

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : LtImpl (g + r) → F}
lemma subringTotalDegree (S : PureEvenAevalIdentityOddData h ζ u) : subringInProof_5 h ζ u := by
  refine ⟨S.pure, S.even, S.mapsToIdentity, fun a d h1 h2 => ?_, 0, by simpa using S.cardEqSum⟩
  have z : ∀ x y : LtImpl (g + r), pp x = 0 → wt x = 0 → wt y = 0 → aevalIdentity_2 x y = 0 := fun x y a b c => by simp [uniformBounds_28, a, b, c]
  let H : AddSubgroup (LtImpl (g + r)) :=
    { carrier := {d | pp d = 0 ∧ wt d = 0 ∧ ∀ a, u (a + d) = ζ (aevalIdentity_2 d a) * u a}
      zero_mem' := ⟨by simp, by simp, fun a => by simp [S.pure.z0]⟩
      add_mem' := by
        rintro x y ⟨x1, x2Impl, powBoundInProof_2⟩ ⟨y1Impl, y2, hRLeY⟩
        refine ⟨by simp [x1, y1Impl], by simp [x2Impl, y2], fun a => ?_⟩
        rw [← add_assoc, hRLeY, powBoundInProof_2, aevalIdentityIdentity_10, z y x y1Impl y2 x2Impl, add_zero, aevalIdentityIdentity_12, S.pure.addLePow_4]; ring
      neg_mem' := by
        rintro x ⟨x1, x2Impl, powBoundInProof_2⟩
        refine ⟨by simp [x1], by simp [x2Impl], fun a => ?_⟩
        rw [← S.even, neg_add, neg_neg, powBoundInProof_2, S.even, aevalIdentityIdentity_95, aevalIdentityIdentity_40] }
  have e : d = ∑ j, prodIdentity_5 d j • low ℤ g j := aEqB_11
    (by simp only [map_sum, map_smul, lowEqZero_2, smul_zero, Finset.sum_const_zero, h1])
    (by simp only [map_sum, map_smul, prodIdentityEqSingle]; exact pi_eq_sum_univ' _)
    (by simp only [map_sum, map_smul, lowEqZero_3, smul_zero, Finset.sum_const_zero, h2])
  have : d ∈ H := e ▸ sum_mem fun j _ => zsmul_mem (⟨lowEqZero_2 j, lowEqZero_3 j, fun a => S.low a j⟩ : low ℤ g j ∈ H) _
  exact this.2.2 a
lemma subringInProof_5.centerInvariant (S : subringInProof_5 h ζ u) (a : LtImpl (g + r)) {d : LtImpl (g + r)} (n : LtImpl g) (h1 : pp d = (4 * h) • n) (h2 : wt d = 0) :
    u (a + d) = ζ (aevalIdentity_2 d a) * u a := by
  have e : a + d = a + (d - (4 * h) • inrGtEqMatrix n) + (2 * h) • inrGtEqMatrix ((2 : ℤ) • n) := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
  have p : pp (d - (4 * h) • inrGtEqMatrix n) = 0 := by rw [map_sub, map_smul, addEqA, h1, sub_self]
  rw [e, S.mapsToIdentity, S.low _ _ p (by rw [map_sub, map_smul, addEqZero_7, h2, smul_zero, sub_zero]), ← mul_assoc, ← S.pure.addLePow_4,
    powIdentity_23, aevalIdentityIdentity_10, aevalIdentityIdentity_107 _ (_ - _), p]
  congr 1
  refine mulOneMatrixIdentityEq S.pure (2 * mvPolynomialPolynomial_3 n) ?_
  simp only [mapSmulElim, aevalIdentityIdentity_20, aevalIdentityIdentity_9, aevalIdentityEqZero_4]; ring
lemma subringInProof_5.map {F' : Type} [CommRing F'] (S : subringInProof_5 h ζ u) (f : F →+* F') : subringInProof_5 h (fun n => f (ζ n)) fun a => f (u a) :=
  ⟨evenMapMulGt S.pure f, fun a => by simp only [S.even], fun a n => by simp only [S.mapsToIdentity, map_mul],
    fun a d h1 h2 => by simp only [S.low a d h1 h2, map_mul], S.cardEqSum.imp fun s R a b c d y e => by
      simpa only [map_mul, map_pow, map_sum, map_ofNat] using congrArg f (R a b c d y e)⟩
lemma subringInProof_5.comapSubmodule {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : subringInProof_5 h (fun n => f (ζ n)) fun a => f (u a)) : subringInProof_5 h ζ u :=
  ⟨evenMapMul f hf S.pure, fun a => hf (S.even a), fun a n => hf (by simpa only [map_mul] using S.mapsToIdentity a n),
    fun a d h1 h2 => hf (by simpa only [map_mul] using S.low a d h1 h2), S.cardEqSum.imp fun s R a b c d y e =>
      hf (by simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)⟩
lemma subringInProof_5.smul (S : subringInProof_5 h ζ u) (κ : F) : subringInProof_5 h ζ fun a => κ * u a :=
  ⟨mulGt_6 S.pure κ, fun a => by simp only [S.even], fun a n => by simp only [S.mapsToIdentity]; ring,
    fun a d h1 h2 => by simp only [S.low a d h1 h2]; ring, S.cardEqSum.imp fun s R a b c d y e => by
      have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
      simp only [Finset.mul_sum] at this
      exact Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))⟩
lemma rootsInProof.appIdentity_4 (H : rootsInProof h u) : SiegelModularVarieties.GaloisOrbitLemmas.subgroupInProof_19 h fun a => u (inrGtEqMatrix a) := fun a => (H (inrGtEqMatrix a)).imp fun m hm => by
  simpa only [inrGtIdentity, mapSmulElim] using hm
end ring

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
structure matrixInProof_24 (h : ℤ) (φ ψ : LtImpl (g + r) → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  low : ∀ a d, pp d = 0 → wt d = 0 → φ (a + d) = φ a
  cardEqSum : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : LtImpl g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • inrGtEqMatrix m) * φ (b + y + h • inrGtEqMatrix m) * φ (c + y + h • inrGtEqMatrix m) * φ (d + y + h • inrGtEqMatrix m)
  le : ∀ a m, φ (a + h • inrGtEqMatrix m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • inrGtEqMatrix m) = ψ a
  ne : ∀ a, ψ a ≠ 0
variable {h l : ℤ} {φ ψ : LtImpl (g + r) → Γ}
lemma matrixInProof_24.le1Impl (T : matrixInProof_24 h φ ψ) (a b : LtImpl (g + r)) (m : LtImpl g) (e : b = a + h • inrGtEqMatrix m) : φ b ≤ ψ a := e ▸ T.le a m
lemma matrixInProof_24.le2Impl (T : matrixInProof_24 h φ ψ) (a b : LtImpl (g + r)) (m : LtImpl g) (e : b = -(a + h • inrGtEqMatrix m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma matrixInProof_24.mapsToIdentity (T : matrixInProof_24 h φ ψ) (a : LtImpl (g + r)) (n : LtImpl g) : ψ (a + h • inrGtEqMatrix n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • inrGtEqMatrix n)
    rw [← hm]; exact T.le1Impl _ _ (n + m) (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.le1Impl _ _ (m - n) (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
lemma matrixInProof_24.existsCharZeroIsAlgClosed (T : matrixInProof_24 h φ ψ) (a : LtImpl (g + r)) : ψ (-a) = ψ a := by
  have : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨m, hm⟩ := T.ex (-a)
    rw [← hm]; exact T.le2Impl _ _ (-m) (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  exact le_antisymm (this a) (by simpa using this (-a))
lemma matrixInProof_24.congr (T : matrixInProof_24 h φ ψ) {a b : LtImpl (g + r)} (h1 : pp a = pp b) (h2 : wt a = wt b) : ψ a = ψ b := by
  have : ∀ a b, pp a = pp b → wt a = wt b → ψ a ≤ ψ b := fun a b h1 h2 => by
    obtain ⟨m, hm⟩ := T.ex a
    rw [← hm, ← T.low _ (b - a) (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self])]
    exact T.le1Impl _ _ m (by module)
  exact le_antisymm (this a b h1 h2) (this b a h1.symm h2.symm)
lemma matrixInProof_24.powLeAdd_22 (T : matrixInProof_24 (2 * l) φ ψ) (X Y : LtImpl (g + r)) (s : LtImpl g) :
    (ψ (X + l • inrGtEqMatrix s) * ψ (Y + l • inrGtEqMatrix s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • inrGtEqMatrix s)
  obtain ⟨n2Impl, h2⟩ := T.ex (Y + l • inrGtEqMatrix s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • inrGtEqMatrix s + (2 * l) • inrGtEqMatrix n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • inrGtEqMatrix s + (2 * l) • inrGtEqMatrix n2Impl := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.cardEqSum p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.le1Impl 0 (p + -p + (2 * l) • inrGtEqMatrix m) m (by module)
  have e2 := T.le2Impl (X - Y) (q + -p + (2 * l) • inrGtEqMatrix m) (n1 - n2Impl - m) (by rw [hp, hq]; (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  have e3Impl := T.le2Impl (X + Y) (-q + -p + (2 * l) • inrGtEqMatrix m) (s + n1 + n2Impl - m) (by rw [hp, hq]; (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  calc _ = ψ (X + l • inrGtEqMatrix s) * ψ (X + l • inrGtEqMatrix s) * ψ (Y + l • inrGtEqMatrix s) * ψ (Y + l • inrGtEqMatrix s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2)                   e3Impl
    _ = _ := by ac_rfl
lemma matrixInProof_24.logBound_4 (T : matrixInProof_24 (2 * l) φ ψ) (X Y : LtImpl (g + r)) :
    ∃ s : LtImpl g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • inrGtEqMatrix s) * ψ (Y + l • inrGtEqMatrix s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨prodEqMul, h2⟩ := T.ex (X - Y)
  obtain ⟨maxLeMaxRightMap, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + prodEqMul + (2 : ℤ) • maxLeMaxRightMap := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.cardEqSum (X + Y + (2 * l) • inrGtEqMatrix m1) (X - Y + (2 * l) • inrGtEqMatrix prodEqMul) (0 + (2 * l) • inrGtEqMatrix maxLeMaxRightMap)
    (0 + (2 * l) • inrGtEqMatrix maxLeMaxRightMap) (-X - l • inrGtEqMatrix s) (by rw [hs]; (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  rw [h1, h2, h3] at hm
  refine ⟨s, le_antisymm (hm.trans ?_) (T.powLeAdd_22 X Y s)⟩
  have e1 := T.le1Impl (Y + l • inrGtEqMatrix s) (X + Y + (2 * l) • inrGtEqMatrix m1 + (-X - l • inrGtEqMatrix s) + (2 * l) • inrGtEqMatrix m) (m1 + m - s) (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  have e2 := T.le2Impl (Y + l • inrGtEqMatrix s) (X - Y + (2 * l) • inrGtEqMatrix prodEqMul + (-X - l • inrGtEqMatrix s) + (2 * l) • inrGtEqMatrix m) (-prodEqMul - m) (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  have e3Impl := T.le2Impl (X + l • inrGtEqMatrix s) (0 + (2 * l) • inrGtEqMatrix maxLeMaxRightMap + (-X - l • inrGtEqMatrix s) + (2 * l) • inrGtEqMatrix m) (-maxLeMaxRightMap - m) (by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module)
  calc _ ≤ ψ (Y + l • inrGtEqMatrix s) * ψ (Y + l • inrGtEqMatrix s) * ψ (X + l • inrGtEqMatrix s) * ψ (X + l • inrGtEqMatrix s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) e3Impl) e3Impl
    _ = _ := by rw [sq]; ac_rfl

lemma matrixInProof_24.isUnitGtElim (T : matrixInProof_24 (2 * l) φ ψ) (hl : Odd l) (analyticAtInProof : 0 < l) (q : LtImpl (g + r)) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, (∃ n : ℤ, ψ (l • inrGtEqMatrix c) ^ e = t ^ n) ∧ ∃ n : ℤ, ψ (l • inrGtEqMatrix c + l • q) ^ e = t ^ n) :
    ∃ D : ℕ, 0 < D ∧ ∀ a (μ : ℤ), |μ| ≤ l → ∃ k : ℤ, ψ (inrGtEqMatrix a + μ • q) ^ (D * e) = t ^ k := by
  obtain ⟨k, hk⟩ := hl
  let H := (Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)
  let p : LtImpl (g + r) → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (T.ne a))
  have p1 : ∀ a, (∃ n : ℤ, ψ a ^ e = t ^ n) → p a = 1 := fun a ⟨n, hn⟩ =>
    (QuotientGroup.eq_one_iff _).2 ⟨n, by ext; simpa using hn.symm⟩
  have p0 : p 0 = 1 := p1 0 (by simpa [oneIdentity_58] using (hc 0).1)
  obtain ⟨D, hD, hp⟩ := subtypeIdentity_2 (fun a : LtImpl g × Set.Icc (-l) l => Additive.ofMul (p (inrGtEqMatrix a.1 + a.2.1 • q)))
    ((Set.finite_iUnion fun μ : Set.Icc (-l) l => rangeInProof_31 (fun a => Additive.ofMul (p (inrGtEqMatrix a + μ.1 • q)))
      (N := 2 * l) (by omega) fun a n => by
        have : inrGtEqMatrix (a + (2 * l) • n) + μ.1 • q = inrGtEqMatrix a + μ.1 • q + (2 * l) • inrGtEqMatrix n := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
        simp only [p, this, T.mapsToIdentity]).subset (by rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.2 ⟨a.2, a.1, rfl⟩)) (by
      rintro ⟨a, μ, h1, h2⟩
      obtain ⟨ν, δ, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow, mulLePow_4⟩ : ∃ ν δ : ℤ, μ = 2 * ν + δ ∧ -l ≤ ν ∧ ν ≤ l ∧ -l ≤ ν + δ ∧ ν + δ ≤ l ∧
          p (l • inrGtEqMatrix a + δ • q) = 1 := by
        obtain ⟨ν, e | e⟩ := Int.even_or_odd' μ
        · exact ⟨ν, 0, by omega, by omega, by omega, by omega, by omega, p1 _ (by simpa using (hc a).1)⟩
        · exact ⟨ν - k, l, by omega, by omega, by omega, by omega, by omega, p1 _ (hc a).2⟩
      obtain ⟨s, hs⟩ := T.logBound_4 ((l - k) • inrGtEqMatrix a + (ν + δ) • q) ((-k) • inrGtEqMatrix a + ν • q)
      have e1 : (l - k) • inrGtEqMatrix a + (ν + δ) • q + ((-k) • inrGtEqMatrix a + ν • q) = inrGtEqMatrix a + μ • q := by rw [n1, hk]; module
      have e2 : (l - k) • inrGtEqMatrix a + (ν + δ) • q - ((-k) • inrGtEqMatrix a + ν • q) = l • inrGtEqMatrix a + δ • q := by module
      have e3Impl : (l - k) • inrGtEqMatrix a + (ν + δ) • q + l • inrGtEqMatrix s = inrGtEqMatrix ((l - k) • a + l • s) + (ν + δ) • q := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
      have e4 : (-k) • inrGtEqMatrix a + ν • q + l • inrGtEqMatrix s = inrGtEqMatrix ((-k) • a + l • s) + ν • q := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
      rw [e1, e2, e3Impl, e4] at hs
      refine ⟨⟨(l - k) • a + l • s, ν + δ, powBoundInProof_3, addLePow⟩, ⟨(-k) • a + l • s, ν, n2Impl, toNNRealSubmodule⟩, ?_⟩
      have : p (inrGtEqMatrix a + μ • q) * p (l • inrGtEqMatrix a + δ • q) * p 0 * p 0 =
          (p (inrGtEqMatrix ((l - k) • a + l • s) + (ν + δ) • q) * p (inrGtEqMatrix ((-k) • a + l • s) + ν • q)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext
        simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using hs
      rw [mulLePow_4, p0, mul_one, mul_one, mul_one] at this
      change Additive.ofMul (p (inrGtEqMatrix a + μ • q)) = _
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul])
  refine ⟨D, hD.pos, fun a μ hμ => ?_⟩
  have := hp ⟨a, μ, abs_le.1 hμ⟩
  rw [← ofMul_pow, ofMul_eq_zero] at this
  obtain ⟨k, hk⟩ : Units.mk0 _ (T.ne (inrGtEqMatrix a + μ • q)) ^ D ∈ H :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]
  simpa only [Units.val_zpow_eq_zpow_val, powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] using this.symm

lemma matrixInProof_24.shift (T : matrixInProof_24 (2 * l) φ ψ) (analyticAtInProof : l ≠ 0) (G : ∀ a, ψ (inrGtEqMatrix a) = 1) (P : LtImpl (g + r)) (a : LtImpl g) :
    ψ (P + inrGtEqMatrix a) = ψ P := by
  have z : ψ 0 = 1 := oneIdentity_58 (g := g) (r := r) ▸ G 0
  obtain ⟨b, hb⟩ := finrankIdentityBound (fun a => ψ (P + inrGtEqMatrix a)) (N := 2 * l) (by omega) fun a n => by
    rw [inrGtIdentity, mapSmulElim, ← add_assoc, T.mapsToIdentity]
  have k : ∀ a, ψ (P + inrGtEqMatrix a) = ψ (P + inrGtEqMatrix b) := fun a => by
    have := T.powLeAdd_22 (P + inrGtEqMatrix b) (inrGtEqMatrix (a - b)) 0
    rw [oneIdentity_58, smul_zero, add_zero, add_zero, G, z, mul_one, mul_one, mul_one, sq,
      show P + inrGtEqMatrix b + inrGtEqMatrix (a - b) = P + inrGtEqMatrix a by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module, show P + inrGtEqMatrix b - inrGtEqMatrix (a - b) = P + inrGtEqMatrix (b - (a - b)) by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module] at this
    exact le_antisymm (hb a) (le_of_mul_le_mul_right (this.trans (mul_le_mul' le_rfl (hb _))) (zero_lt_iff.2 (T.ne _)))
  rw [k a, ← k 0, oneIdentity_58, add_zero]
lemma matrixInProof_24.finsuppEqSum (T : matrixInProof_24 (2 * l) φ ψ) (analyticAtInProof : l ≠ 0) (G : ∀ a, ψ (inrGtEqMatrix a) = 1) {a b : LtImpl (g + r)} (h : wt a = wt b) :
    ψ a = ψ b := by
  rw [← T.shift analyticAtInProof G b (pp a - pp b)]
  exact T.congr (by simp) (by simp [h])
lemma matrixInProof_24.matrixInProof_17 (T : matrixInProof_24 (2 * l) φ ψ) (analyticAtInProof : l ≠ 0) (G : ∀ a, ψ (inrGtEqMatrix a) = 1) : matrixInProof_56 (fun a => logLeNatAbs (ψ a)) 0 := by
  have z : ψ 0 = 1 := oneIdentity_58 (g := g) (r := r) ▸ G 0
  have k : ∀ P Q, logLeNatAbs (ψ (P + Q)) + logLeNatAbs (ψ (P - Q)) = logLeNatAbs (ψ P) + logLeNatAbs (ψ P) + logLeNatAbs (ψ Q) + logLeNatAbs (ψ Q) := fun P Q => by
    obtain ⟨s, hs⟩ := T.logBound_4 P Q
    rw [← mapSmulElim, T.shift analyticAtInProof G, T.shift analyticAtInProof G, z, mul_one, mul_one] at hs
    rw [← mulBoundInProof_5 (T.ne _) (T.ne _), hs, subEqCard_2 (mul_ne_zero (T.ne _) (T.ne _)), mulBoundInProof_5 (T.ne _) (T.ne _)]; module
  exact ⟨le_rfl, fun a => by rw [T.existsCharZeroIsAlgClosed], fun P Q => by rw [k, zero_add], fun P Q => by rw [k, zero_add]⟩
lemma matrixInProof_24.pow (T : matrixInProof_24 (2 * l) φ ψ) (analyticAtInProof : l ≠ 0) (G : ∀ a, ψ (inrGtEqMatrix a) = 1) (P : LtImpl (g + r)) (n : ℕ) :
    ψ ((n : ℤ) • P) = ψ P ^ n ^ 2 := by
  have n0 := pow_ne_zero (n ^ 2) (T.ne P)
  rw [natCast_zsmul]
  apply le_antisymm
  · rw [← logLePow (T.ne _) n0, subEqCard_2 (T.ne P)]; simpa using (T.matrixInProof_17 analyticAtInProof G).mul P n
  · rw [← logLePow n0 (T.ne _), subEqCard_2 (T.ne P)]; simpa using (T.matrixInProof_17 analyticAtInProof G).existsCharZeroIsAlgClosed.mul P n
def evalIff_4 (o : Ox r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
lemma evalIffEqInlIdentity (o : Ox r) (j : Fin r) : (evalIff_4 o j : ℚ) = inlIdentity o j := by
  rcases o with _ | p <;> simp [evalIff_4, inlIdentity]
lemma evalIffEqSingle_2 (i : Fin r) : ∃ o, evalIff_4 o = Pi.single i 1 := ⟨some ⟨(i, i), le_rfl⟩, by ext j; simp [evalIff_4, Pi.single_apply]⟩
lemma evalIffEqSingle {i i' : Fin r} (h : i ≠ i') : ∃ o, evalIff_4 o = Pi.single i 1 + Pi.single i' 1 := by
  wlog c : i ≤ i' generalizing i i'
  · rw [add_comm]; exact this h.symm (le_of_not_ge c)
  refine ⟨some ⟨(i, i'), c⟩, ?_⟩
  ext j
  by_cases a : j = i <;> by_cases b : j = i' <;> simp_all [evalIff_4, Pi.single_apply]
lemma matrixInProof_24.all (T : matrixInProof_24 (2 * l) φ ψ) (analyticAtInProof : l ≠ 0) (G : ∀ a, ψ (inrGtEqMatrix a) = 1) (G' : ∀ o, ψ (vAddRingChar g (evalIff_4 o)) = 1)
    (a : LtImpl (g + r)) : ψ a = 1 := by
  have Q := T.matrixInProof_17 analyticAtInProof G
  have h1 : ∀ i, logLeNatAbs (ψ (vAddRingChar g (Pi.single i 1))) = 0 := fun i => by
    obtain ⟨o, e⟩ := evalIffEqSingle_2 i; rw [← e, G', valueEqZero_15]
  have h2 : ∀ i i', i ≠ i' → logLeNatAbs (ψ (vAddRingChar g (Pi.single i 1) + vAddRingChar g (Pi.single i' 1))) = 0 := fun i i' c => by
    obtain ⟨o, e⟩ := evalIffEqSingle c
    rw [T.finsuppEqSum analyticAtInProof G (b := vAddRingChar g (evalIff_4 o)) (by simp [e]), G', valueEqZero_15]
  rw [T.finsuppEqSum analyticAtInProof G (b := ∑ i, wt a i • vAddRingChar g (Pi.single i 1)) (by
    simp only [map_sum, map_smul, wIdentity_11]; exact pi_eq_sum_univ' _)]
  apply le_antisymm
  · rw [← logLePow (T.ne _) one_ne_zero, valueEqZero_15]
    simpa only [add_zero, smul_zero] using Q.mprInProof _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)
  · rw [← logLePow one_ne_zero (T.ne _), valueEqZero_15, ← neg_nonpos]
    simpa only [add_zero, smul_zero] using Q.existsCharZeroIsAlgClosed.mprInProof _ le_rfl (fun i => by simp [h1]) (fun i i' c => by simp [h2 i i' c])
      _ (wt a) (Int.self_le_toNat _)

variable {F : Type} [Field F] (v : Valuation F Γ) {ζ : ℤ → F} {u : LtImpl (g + r) → F}
lemma subringInProof_5.matrixGtEval (S : subringInProof_5 h ζ u) (H : rootsInProof h u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, matrixInProof_24 h (fun a => v (u a)) ψ := by
  have z := oneIdentity_31 v S.pure h0
  choose m hm using fun a => finrankIdentityBound (fun m => v (u (a + h • inrGtEqMatrix m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • inrGtEqMatrix (m + (2 : ℤ) • n) = a + h • inrGtEqMatrix m + (2 * h) • inrGtEqMatrix n := by (try simp only [inrGtIdentity, addEqSub_4, addIdentity_299, mapSmulElim, oneIdentity_58]); module
    rw [this, S.mapsToIdentity, map_mul, z, one_mul]
  refine ⟨fun a => v (u (a + h • inrGtEqMatrix (m a))), fun a => by rw [S.even], fun a d h1 h2 => by
    rw [S.low a d h1 h2, map_mul, z, one_mul], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩, fun a e => ?_⟩
  · obtain ⟨m, hm⟩ := Finite.exists_max fun m : idealMvPowerSeries_2 g → Fin 2 => v (u (a + y + h • inrGtEqMatrix (relIndexIdentity m))) *
      v (u (b + y + h • inrGtEqMatrix (relIndexIdentity m))) * v (u (c + y + h • inrGtEqMatrix (relIndexIdentity m))) * v (u (d + y + h • inrGtEqMatrix (relIndexIdentity m)))
    refine ⟨relIndexIdentity m, ?_⟩
    have := congrArg v (S.cardEqSum.choose_spec a b c d y e)
    simp only [map_mul, map_pow, h2, one_pow, one_mul] at this
    rw [this]
    refine v.map_sum_le fun i _ => ?_
    simp only [map_mul, z, one_mul]
    exact hm i
  · obtain ⟨k, hk⟩ := H a
    exact hk (by simpa using (hm a k).trans e.le)
end trop

end OptimalSubvarieties.hPowIdentity_8
