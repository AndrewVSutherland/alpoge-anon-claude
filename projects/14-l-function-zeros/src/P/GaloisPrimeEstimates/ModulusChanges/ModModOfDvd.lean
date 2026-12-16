module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisPrimeEstimates.ModulusChanges.MulEqAdd

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

section Digits
variable {D : Type} [Fintype D]

def zModQ (adjoinMembership : ℕ) {q : ℕ} (x : expIdentity D q) : expIdentity D adjoinMembership := fun j => (((x j).val : ℕ) : ZMod adjoinMembership)

def zMod_18 (adjoinMembership v' : ℕ) {q : ℕ} (x : expIdentity D q) : D → ZMod v' := fun j => (((x j).val / adjoinMembership : ℕ) : ZMod v')

def expIdentity_13 (m0 M : ℕ) {q : ℕ} (x : expIdentity D q) : expIdentity D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

def zModExpIdentity (m0 M v : ℕ) {q : ℕ} (x : expIdentity D q) : (D → ZMod v) × expIdentity D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

def zModExpIdentity_2 (m0 M v₁ adjoinMembership : ℕ) {q : ℕ} (x : expIdentity D q) : (D → ZMod v₁) × expIdentity D m0 :=
  (fun j => ((((zModQ adjoinMembership x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def subalgebraEnd_5 (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × expIdentity D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

def modModOfDvd (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × expIdentity D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace ModModOfDvdValNatCastTheory

theorem bijectiveGtAdjoinMembership (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (adjoinMembership v' : ℕ) [NeZero q] [NeZero adjoinMembership] [NeZero v']
    (hq : q = adjoinMembership * v') : Function.Bijective (fun x : expIdentity D q => (zModQ adjoinMembership x, zMod_18 adjoinMembership v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hqA : 0 < adjoinMembership := Nat.pos_of_ne_zero (NeZero.ne adjoinMembership)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod adjoinMembership) = (((y j).val : ℕ) : ZMod adjoinMembership) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / adjoinMembership : ℕ) : ZMod v') = (((y j).val / adjoinMembership : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := zModValNatCastEq h1
    have e2 := zModValNatCastEq h2
    have hl : ∀ z : ZMod q, z.val < adjoinMembership * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (nStrictBound_3 hqA (hl (x j))),
      Nat.mod_eq_of_lt (nStrictBound_3 hqA (hl (y j)))] at e2
    exact aEqB_26 e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

theorem bijectiveGtExpIdentity_5 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : expIdentity D q => (expIdentity_13 m0 M x, zModExpIdentity m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have mvPowerSeriesPderiv : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => nStrictBound_3 hm0 (Nat.mod_lt a mvPowerSeriesPderiv)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => nStrictBound_3 mvPowerSeriesPderiv (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := zModValNatCastEq h1
    have e2 := zModValNatCastEq h2
    have e3Impl := zModValNatCastEq h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine aEqB_26 (k := m0 * M) (aEqB_26 (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact e3Impl
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

theorem bijectiveGtExpIdentity_3 (D : Type) [Fintype D] [DecidableEq D] {q adjoinMembership : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero adjoinMembership]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') :
    Function.Bijective (fun x : expIdentity D q => (expIdentity_13 m0 M x, zModExpIdentity_2 m0 M v₁ adjoinMembership x, zMod_18 adjoinMembership v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have mvPowerSeriesPderiv : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hqA : 0 < m0 * M * v₁ := Nat.mul_pos mvPowerSeriesPderiv (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => nStrictBound_3 hm0 (Nat.mod_lt a mvPowerSeriesPderiv)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => nStrictBound_3 mvPowerSeriesPderiv (Nat.mod_lt a hqA)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    nStrictBound_3 hqA (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := zModValNatCastEq h1
    have e2 := zModValNatCastEq h2
    have e3Impl := zModValNatCastEq h3
    have e4 := zModValNatCastEq h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at e4
    have hd1Impl : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have hd2Impl : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have e5 : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine aEqB_26 (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ hd1Impl, Nat.mod_mod_of_dvd _ hd1Impl]
      exact e3Impl
    have e6 : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine aEqB_26 (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ hd2Impl, Nat.mod_mod_of_dvd _ hd2Impl]
      exact e5
    exact aEqB_26 e6 e4
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end ModModOfDvdValNatCastTheory

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' adjoinMembership q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero adjoinMembership] [NeZero q]

theorem setoidIdentity_7 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') :
    Setoid.ker (zModExpIdentity m0 M (v₁ * v') : expIdentity D q → _) =
      Setoid.ker (fun x : expIdentity D q => (zModExpIdentity_2 m0 M v₁ adjoinMembership x, zMod_18 adjoinMembership v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have mvPowerSeriesPderiv : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hqA : 0 < m0 * M * v₁ := Nat.mul_pos mvPowerSeriesPderiv (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      ModModOfDvdValNatCastTheory.nStrictBound_3 mvPowerSeriesPderiv (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact ModModOfDvdValNatCastTheory.nStrictBound_3 hqA hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ModModOfDvdValNatCastTheory.aEqB_26 h.1 h.2⟩
  have polynomialMvPolynomial_3 : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (polynomialMvPolynomial_3 (x j)) (polynomialMvPolynomial_3 (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (polynomialMvPolynomial_3 (x j)) (polynomialMvPolynomial_3 (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (polynomialMvPolynomial_3 (x j)) (polynomialMvPolynomial_3 (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

theorem adjoinMembershipGt (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') {X : MixedSampleSpace → expIdentity D q} (hX : IsUniformLocal X) :
    IsUniformLocal (pairVariables (fun ω => zModQ adjoinMembership (X ω)) (fun ω => zMod_18 adjoinMembership v' (X ω))) := by
  exact ModModOfDvdValNatCastTheory.equivOfBijective_2 hX (ModModOfDvdValNatCastTheory.bijectiveGtAdjoinMembership D adjoinMembership v' hq)

theorem expIdentityGt_5 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') {X : MixedSampleSpace → expIdentity D q} (hX : IsUniformLocal X) :
    IsUniformLocal (pairVariables (fun ω => expIdentity_13 m0 M (X ω)) (fun ω => zModExpIdentity m0 M (v₁ * v') (X ω))) := by
  exact ModModOfDvdValNatCastTheory.equivOfBijective_2 hX (ModModOfDvdValNatCastTheory.bijectiveGtExpIdentity_5 D m0 M (v₁ * v') (by rw [hq, hA]; ring))

theorem expIdentityGt_4 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') {X : MixedSampleSpace → expIdentity D q} (hX : IsUniformLocal X) :
    IsUniformLocal (pairVariables (fun ω => expIdentity_13 m0 M (X ω)) (fun ω => zModExpIdentity_2 m0 M v₁ adjoinMembership (X ω))) := by
  have h3 := ModModOfDvdValNatCastTheory.equivOfBijective_2 hX (ModModOfDvdValNatCastTheory.bijectiveGtExpIdentity_3 D m0 M v₁ v' hA hq)
  exact ExportDependsOnTheory.submoduleSubmoduleHA (ModModOfDvdValNatCastTheory.equivOfBijective_2 h3 (Equiv.prodAssoc _ _ _).symm.bijective)

theorem expIdentityGt_12 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') {X : MixedSampleSpace → expIdentity D q} (hX : IsUniformLocal X) :
    IsUniformLocal (fun ω => (expIdentity_13 m0 M (X ω), zModExpIdentity_2 m0 M v₁ adjoinMembership (X ω), zMod_18 adjoinMembership v' (X ω))) := by
  exact ModModOfDvdValNatCastTheory.equivOfBijective_2 hX (ModModOfDvdValNatCastTheory.bijectiveGtExpIdentity_3 D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

theorem expIdentityIdentity_12 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (b : Module.Basis D ℤ O) (x : expIdentity D q) :
    lieLeNorm b x = (m0 : O) * lieLeNorm b (expIdentity_13 m0 M x) + subalgebraEnd_5 b m0 M (zModExpIdentity m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have mvPowerSeriesPderiv : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold lieLeNorm subalgebraEnd_5
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (expIdentity_13 m0 M x j).val +
      (((zModExpIdentity m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((zModExpIdentity m0 M (v₁ * v') x).2 j).val) := by
    simp only [expIdentity_13, zModExpIdentity, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (ModModOfDvdValNatCastTheory.nStrictBound_3 hm0 (Nat.mod_lt _ mvPowerSeriesPderiv)),
      Nat.mod_eq_of_lt (ModModOfDvdValNatCastTheory.nStrictBound_3 mvPowerSeriesPderiv (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact ModModOfDvdValNatCastTheory.aEqAdd_4 m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem adjoinMembershipEqExpIdentity_2 (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (b : Module.Basis D ℤ O) (x : expIdentity D q) :
    lieLeNorm b (zModQ adjoinMembership x) = (m0 : O) * lieLeNorm b (expIdentity_13 m0 M x) + modModOfDvd b m0 M v₁ (zModExpIdentity m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have mvPowerSeriesPderiv : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold lieLeNorm modModOfDvd
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (zModQ (m0 * M * v₁) x j).val = m0 * (expIdentity_13 m0 M x j).val +
      (((zModExpIdentity m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((zModExpIdentity m0 M (v₁ * v') x).2 j).val) := by
    simp only [zModQ, expIdentity_13, zModExpIdentity, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (ModModOfDvdValNatCastTheory.nStrictBound_3 hm0 (Nat.mod_lt _ mvPowerSeriesPderiv)),
      Nat.mod_eq_of_lt (ModModOfDvdValNatCastTheory.nStrictBound_3 mvPowerSeriesPderiv (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact ModModOfDvdValNatCastTheory.mulEqAdd_41 m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem adjoinMembershipEqExpIdentity (hA : adjoinMembership = m0 * M * v₁) (hq : q = adjoinMembership * v') (b : Module.Basis D ℤ O) (x : expIdentity D q) :
    lieLeNorm b (zModQ adjoinMembership x) = (m0 : O) * lieLeNorm b (expIdentity_13 m0 M x) + subalgebraEnd_5 b m0 M (zModExpIdentity_2 m0 M v₁ adjoinMembership x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have mvPowerSeriesPderiv : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hqA : 0 < m0 * M * v₁ := Nat.mul_pos mvPowerSeriesPderiv (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold lieLeNorm subalgebraEnd_5
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (zModQ (m0 * M * v₁) x j).val = m0 * (expIdentity_13 m0 M x j).val +
      (((zModExpIdentity_2 m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((zModExpIdentity_2 m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [zModQ, expIdentity_13, zModExpIdentity_2, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (ModModOfDvdValNatCastTheory.nStrictBound_3 hm0 (Nat.mod_lt _ mvPowerSeriesPderiv)),
      Nat.mod_eq_of_lt (ModModOfDvdValNatCastTheory.nStrictBound_3 mvPowerSeriesPderiv (Nat.mod_lt _ hqA))]
    have h := ModModOfDvdValNatCastTheory.aEqAdd_4 m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section MvPolynomialNumberFieldCondition
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' adjoinMembership : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (adjoinMembership k)]
  [NeZero q]

theorem adjoinMembershipZMod_2 (hA : ∀ k, adjoinMembership k = m0 * M k * v₁) (hq : ∀ k, q = adjoinMembership k * v' k) {X : ι → MixedSampleSpace → expIdentity D q}
    (hX : IsUniformLocal (fun ω k => X k ω)) :
    IsUniformLocal (fun ω (k : ι) => ((zModQ (adjoinMembership k) (X k ω), zMod_18 (adjoinMembership k) (v' k) (X k ω)) :
      expIdentity D (adjoinMembership k) × (D → ZMod (v' k)))) := by
  exact ModModOfDvdValNatCastTheory.equivOfBijective_2 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (ModModOfDvdValNatCastTheory.bijectiveGtAdjoinMembership D (adjoinMembership k) (v' k) (hq k))).bijective

theorem expIdentityZMod (hA : ∀ k, adjoinMembership k = m0 * M k * v₁) (hq : ∀ k, q = adjoinMembership k * v' k) {X : ι → MixedSampleSpace → expIdentity D q}
    (hX : IsUniformLocal (fun ω k => X k ω)) :
    IsUniformLocal (fun ω (k : ι) => ((expIdentity_13 m0 (M k) (X k ω), zModExpIdentity m0 (M k) (v₁ * v' k) (X k ω)) :
      expIdentity D (M k) × ((D → ZMod (v₁ * v' k)) × expIdentity D m0))) := by
  exact ModModOfDvdValNatCastTheory.equivOfBijective_2 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (ModModOfDvdValNatCastTheory.bijectiveGtExpIdentity_5 D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end MvPolynomialNumberFieldCondition

end ZeroFreeHalfPlane.Field
