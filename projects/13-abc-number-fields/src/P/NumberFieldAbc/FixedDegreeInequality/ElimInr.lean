import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax
import P.NumberFieldAbc.FixedDegreeInequality.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

section Truncated
variable {R : Type} [CommRing R]

private structure HindepCondition (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)

variable {P : R → Prop} {h : R}

private lemma HindepCondition.aevalIff (hP : HindepCondition P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)

private lemma HindepCondition.intermediateFieldGt (hP : HindepCondition P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)

private lemma HindepCondition.natAbsMvPolynomial (hP : HindepCondition P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.aevalIff
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.intermediateFieldGt hi hP.one

private lemma HindepCondition.pow (hP : HindepCondition P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha

private lemma HindepCondition.powIdentity_223 (hP : HindepCondition P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.aevalIff, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.powIdentity_223 hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.natAbsMvPolynomial a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.natAbsMvPolynomial _))
        (hP.mul _ _ (hP.mul _ _ (hP.natAbsMvPolynomial _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring

private lemma HindepCondition.rangeEqPow_5 (hP : HindepCondition P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.aevalIff, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.rangeEqPow_5 hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring

private lemma HindepCondition.toNatEqPow_4 (hP : HindepCondition P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, hDLeG⟩ := hP.rangeEqPow_5 hh k
  rw [hDLeG]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.powIdentity_223 hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.powIdentity_223 hh 1 hP.aevalIff (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring

end Truncated

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def IsLocalRingIdealCondition (Φ : ℤ → Submodule K S) (ω : (elimInr fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

variable {Φ : ℤ → Submodule K S} {ω : (elimInr fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}

private lemma wittVectorGtAdd_2 (γ : ℤ) : IsLocalRingIdealCondition (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma IsLocalRingIdealCondition.mono (hΦ : Monotone Φ) (ha : IsLocalRingIdealCondition Φ ω γ a) (h : γ' ≤ γ) :
    IsLocalRingIdealCondition Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma aevalIdentityEqZero {o : κ} {j : ℕ} (hj : j < m + 1) :
    (aevalIdentity p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : elimInr fun _ : κ => m + 1) := by
  simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma aevalIdentityGtAdd (honeImpl : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : IsLocalRingIdealCondition Φ ω γ (aevalIdentity p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [aevalIdentityEqZero hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : elimInr fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using honeImpl
  · exact zero_mem _

private lemma wittVectorGtAdd {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    IsLocalRingIdealCondition Φ ω γ (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

private lemma eqZeroOrPosWittVector (hΦ : Monotone Φ) (honeImpl : (1 : S) ∈ Φ 0)
    (haddImpl : ∀ γ (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), IsLocalRingIdealCondition Φ ω γ a → IsLocalRingIdealCondition Φ ω γ b →
      IsLocalRingIdealCondition Φ ω γ (a + b) ∧ IsLocalRingIdealCondition Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)), IsLocalRingIdealCondition Φ ω γ a →
      IsLocalRingIdealCondition Φ ω γ' b → IsLocalRingIdealCondition Φ ω (γ + γ') (a * b)) :
    HindepCondition (IsLocalRingIdealCondition (p := p) Φ ω 0) where
  one := by
    have h := wittVectorGtAdd (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using honeImpl
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (haddImpl 0 a b ha hb).1
  neg := fun a ha => (haddImpl 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma finsuppEqIndex {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : elimInr (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvImpl : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section ArithmeticCardConditionCarrier
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def submoduleInProof_58 (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (submoduleInProof_17 p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end ArithmeticCardConditionCarrier

theorem hmonoOut : ArithmeticFixedDegreeCondition_27 := by
  intro hSLImpl hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, honeImpl, hHmono_16, hgen, -⟩ := hSLImpl p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hCoeffEqBy_5 : u.coeff 0 ∈ submoduleInProof_17 p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt hpmImpl)]
    push_cast
    ring
  have hpowImpl : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      submoduleInProof_17 p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) honeImpl
    · rw [one_mul]
      induction k with
      | zero => simpa using honeImpl
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (hHmono_16 _ _ _ _ ih hCoeffEqBy_5)
        push_cast
        ring
  let Φ := submoduleInProof_58 p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, submoduleInProof_58]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (hHmono_16 _ _ _ _ (hpowImpl _) hs)
      rw [Nat.cast_sub hle]
      ring
  have hone' : (1 : S) ∈ Φ 0 := by
    simp only [Φ, submoduleInProof_58, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using honeImpl
  have hAddEqBy_25 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, submoduleInProof_58] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := hHmono_16 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨haddImpl, hmulN, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ hone' hAddEqBy_25
  have hP := eqZeroOrPosWittVector (p := p) hΦ hone' haddImpl hmulN
  have hY : ∀ o, IsLocalRingIdealCondition (p := p) Φ (fun v : elimInr (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (aevalIdentity p (fun _ : Option ι => m + 1) S o) :=
    fun o => aevalIdentityGtAdd hone' (fun _ => rfl) o
  set h : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Option ι => m + 1) u₁ *
      aevalIdentity p (fun _ : Option ι => m + 1) S none with hHEqSum
  have hh : IsLocalRingIdealCondition (p := p) Φ (fun v : elimInr (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [hHEqSum, Nat.cast_zero, zero_mul, zero_mul]
      exact wittVectorGtAdd_2 _
    · rw [hHEqSum, Nat.cast_one, one_mul]
      have hu₁ : IsLocalRingIdealCondition (p := p) Φ (fun v : elimInr (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Option ι => m + 1) u₁) :=
        wittVectorGtAdd fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold submoduleInProof_58
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact IsLocalRingIdealCondition.mono hΦ (hmulN _ _ _ _ hu₁ (hY none)) (by linarith)
  have listHeightLog := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, IsLocalRingIdealCondition (p := p) Φ (fun v : elimInr (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (aevalIdentityWittVector p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.toNatEqPow_4 listHeightLog (e l) hn
      have hdefImpl : aevalIdentityWittVector p m u₁ e δ n (some l) =
          (1 + aevalIdentity p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) * h) *
            wittVector_24 p h (-e l) n - 1 := rfl
      rw [hdefImpl, wittVector_24, neg_neg, hW]
      set E : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have numInProof_6 := hP.natAbsMvPolynomial (e l)
      rw [← hE] at numInProof_6
      rw [show (1 + aevalIdentity p (fun _ : Option ι => m + 1) S (some l) + E * h) *
          (1 - E * h + h ^ 2 * c) - 1 =
        aevalIdentity p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.intermediateFieldGt hP.one (hP.mul _ _ numInProof_6 listHeightLog)) (hP.mul _ _ (hP.pow listHeightLog 2) hc)
      have hc' := hP.add _ _ (hP.intermediateFieldGt hc (hP.mul _ _ numInProof_6 numInProof_6)) (hP.mul _ _ (hP.mul _ _ numInProof_6 listHeightLog) hc)
      have h1 := hmulN _ _ _ _ (hY (some l)) hT
      have h2 := hmulN _ _ _ _ (hmulN _ _ _ _ hh hh) hc'
      exact (haddImpl _ _ _ (IsLocalRingIdealCondition.mono hΦ h1 (by linarith)) (IsLocalRingIdealCondition.mono hΦ h2 (by linarith))).1
  have hvImpl := hsub (Option ι) (fun _ => (Γ : ℤ)) (aevalIdentityWittVector p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [finsuppEqIndex (by omega) I, finsuppEqIndex (by omega) J]
    exact hvImpl
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, submoduleInProof_58] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, submoduleInProof_58] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree.PrimeCondition_8
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.FixedDegree

variable {p : ℕ} [Fact p.Prime]

def elimInr_11 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : elimInr fun _ : κ' => n) : elimInr fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem finsuppIdentity_5 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : ProjectiveVarietiesCondition fun _ : κ' => n) :
    asIdealEqP p (1 : κ → ℝ) (Finsupp.mapDomain (elimInr_11 n f) a) = asIdealEqP p 1 a := by
  unfold asIdealEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h :=
      fun (i : elimInr fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * natDegreeBound p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem renameMembership {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : idealMvPowerSeries R fun _ : κ' => n} (hP : P ∈ submoduleDep p (fun _ : κ' => n) R 1 γ) :
    rename (elimInr_11 n f) P ∈ submoduleDep p (fun _ : κ => n) R 1 γ' := by
  rw [depIffSupport] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [finsuppIdentity_5]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem renameMemDep {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ}
    {P : idealMvPowerSeries R fun _ : κ' => n}
    (hP : P ∈ submoduleDep_3 p (fun _ : κ' => n) R 1 γ) :
        rename (elimInr_11 n f) P ∈ submoduleDep_3 p (fun _ : κ => n) R 1 γ := by
  rw [depIffSupport_3] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [finsuppIdentity_5]
  exact hP u (mem_support_iff.2 hu)

end PrimeCondition_8

open MvPolynomial

theorem primeCondition_4 : PrimeCondition_8 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (PrimeCondition_8.elimInr_11 n e) P,
    ⟨PrimeCondition_8.renameMemDep e hP.1, PrimeCondition_8.renameMembership e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeConditionCondition_3

theorem gcongrInProof (bGt : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : OfEquivEquivCondition p K n w c a) : OfEquivEquivCondition p K n w c' a := fun j hj =>
  (bGt p K n η S w).1 (by gcongr) (ha j hj)

theorem fieldIdentity_14 (bGt : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type}
    (P : ShapeKindData s r φ)
    (z : IterateClass s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, OfEquivEquivCondition p K n w g (z.ν l a))
    (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : OfEquivEquivCondition p K n w g (P.fieldIdentity z j l a) := by
  have hint := (bGt p K n η S w).2.2.2.2.1
  have h0 : OfEquivEquivCondition p K n w g (0 : WittVector p S) :=
    gcongrInProof bGt (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : OfEquivEquivCondition p K n w g (1 : WittVector p S) :=
    gcongrInProof bGt (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold ShapeKindData.fieldIdentity
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end PrimeConditionCondition_3

theorem bGtNormal : PrimeConditionCondition_3 := by
  intro bGt normal strictMonotoneLe_3 weight primeCondition_28 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w
      𝔅 I hC hΓ hk
    finrankLog_3 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x
      (P.matrixInProof_75 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ finrankLog_3 hI ?_
  · have hrel : submoduleInProof_57 p K (m + 1) k (fun i : Fin r × Option A =>
        i.2.elim (mvPolynomialWittVector p K z.x (ρ i.1))
          fun a => ∑ l, mvPolynomialWittVector p K z.x (pderiv l (ρ i.1)) * P.matrixInProof_75 z s l a) ≤
              submoduleInProof_161 p m k ρ z := by
      have h := primeCondition_28 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold submoduleInProof_161
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [evalEqZero_4, mvPolynomialWittVector, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, evalEqZero_4, ShapeKindData.matrixInProof_75, ShapeKindData.fieldIdentity,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.primeCharP_3.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact strictMonotoneLe_3 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.valuationIff_16
  · intro l
    have hx : OfEquivEquivCondition p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨PrimeConditionCondition_3.gcongrInProof bGt hle hx, fun a => ?_⟩
    have h := (bGt p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (PrimeConditionCondition_3.fieldIdentity_14 bGt P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show OfEquivEquivCondition p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.fieldIdentity z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.matrixDependent_2
    exact ⟨PrimeConditionCondition_3.gcongrInProof bGt hle h1, a', ha', PrimeConditionCondition_3.gcongrInProof bGt hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.addLtCard.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end Arithmetic.FixedDegree

end
