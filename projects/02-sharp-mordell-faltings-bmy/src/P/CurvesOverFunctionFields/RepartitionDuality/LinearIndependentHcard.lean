import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open Polynomial

section MvPolynomialPolynomialConstBallData

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem oneLeValuationIdentity_3 (hM : PlaceValuationIdentityCondition_2) (hR : PlaceCondition_3) (P : PlaceImpl k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) (hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R) :
    1 ≤ P.valuationIdentity a := by
  by_contra h
  have h0 : 0 ≤ P.valuationIdentity a := by
    unfold PlaceImpl.valuationIdentity
    simp only [ha, ↓reduceIte]
    exact Int.natCast_nonneg _
  have hinv : P.valuationIdentity a⁻¹ = 0 := by rw [P.orderIdentity hM ha0]; omega
  have hmem : a⁻¹ ∈ P.R := (hR k F P _).2 (Or.inr (by rw [hinv]))
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
  exact hm (IsUnit.of_mul_eq_one (⟨a⁻¹, hmem⟩ : P.R) (Subtype.ext (by simp [ha0])))

private theorem isLocalRingMembership_4 (hM : PlaceValuationIdentityCondition_2) (hR : PlaceCondition_3) (P : PlaceImpl k F) {a : F}
    (ha : a ∈ P.R) (ha0 : a ≠ 0) :
    (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ P.sSupIsLocalRing a := by
  have hNeInProof : {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n}.Nonempty :=
    ⟨0, ha, by simp⟩
  have hbdd : BddAbove {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n} := by
    by_contra hb
    have hb' := hb
    rw [not_bddAbove_iff] at hb'
    obtain ⟨n, ⟨h', hn⟩, hn1⟩ := hb' 0
    have hm : (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R :=
      Ideal.pow_le_self (by omega) hn
    have h1 := oneLeValuationIdentity_3 hM hR P ha ha0 hm
    have h2 : P.sSupIsLocalRing a = 0 := Nat.sSup_of_not_bddAbove hb
    unfold PlaceImpl.valuationIdentity at h1
    simp only [ha, ↓reduceIte, h2] at h1
    omega
  obtain ⟨_, h⟩ := Nat.sSup_mem hNeInProof hbdd
  exact h

private theorem PlaceImpl.valuationIdentityEqOne_3 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hR : PlaceCondition_3) (P : PlaceImpl k F) :
    ∃ π : F, P.valuationIdentity π = 1 := by
  have hex : ∃ d : ℕ, ∃ a : F, a ≠ 0 ∧ P.valuationIdentity a = d ∧ 1 ≤ d := by
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ P.R.zero_mem)
    have hi : x⁻¹ ∈ P.R := (P.R.mem_or_inv_mem x).resolve_left hx
    have hm : (⟨x⁻¹, hi⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : x⁻¹ * (b : F) = 1 := congrArg Subtype.val hb
      rw [inv_mul_eq_one₀ hx0] at hb'
      exact hx (hb' ▸ b.2)
    have h1 := oneLeValuationIdentity_3 hM hR P hi (inv_ne_zero hx0) hm
    exact ⟨(P.valuationIdentity x⁻¹).toNat, x⁻¹, inv_ne_zero hx0, by omega, by omega⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, ha0, sumBound, hd1Impl⟩ := Nat.find_spec hex
  have hd2Impl : 2 ≤ Nat.find hex := by
    rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact absurd (by rw [sumBound]; omega) (hno a)
    · exact h
  have hminImpl : ∀ x : P.R, x ∈ IsLocalRing.maximalIdeal P.R → P.oneLeFinrank (Nat.find hex) (x : F) := by
    intro x hx
    by_cases hx0 : (x : F) = 0
    · exact Or.inl hx0
    have h1 := oneLeValuationIdentity_3 hM hR P x.2 hx0 hx
    have := Nat.find_min' hex ⟨(x : F), hx0, (Int.toNat_of_nonneg (by omega)).symm,
      by omega⟩
    exact Or.inr (by omega)
  have haR : a ∈ P.R := (hR k F P a).2 (Or.inr (by omega))
  have ha2Impl : (⟨a, haR⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ 2 := by
    have h := isLocalRingMembership_4 hM hR P haR ha0
    have hn : P.sSupIsLocalRing a = Nat.find hex := by
      have : P.valuationIdentity a = P.sSupIsLocalRing a := by unfold PlaceImpl.valuationIdentity; simp only [haR, ↓reduceIte]
      omega
    rw [hn] at h
    exact Ideal.pow_le_pow_right hd2Impl h
  rw [pow_two] at ha2Impl
  have key : ∀ y : P.R, y ∈ IsLocalRing.maximalIdeal P.R * IsLocalRing.maximalIdeal P.R →
      P.oneLeFinrank (2 * Nat.find hex) (y : F) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx y hy
      have := P.algebraMapInProof_3 hM (hminImpl x hx) (hminImpl y hy)
      rw [two_mul]
      exact this
    · intro x y hx hy
      exact hA k F P _ _ _ hx hy
  rcases key _ ha2Impl with h | h
  · exact ha0 h
  · simp only at h
    omega

private theorem notAddSubCancelRight (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (P : PlaceImpl k F) {r : ℤ} {a b : F}
    (ha0 : a ≠ 0) (ha : P.valuationIdentity a = r) (hb : P.oneLeFinrank (r + 1) b) : ¬P.oneLeFinrank (r + 1) (a + b) := by
  intro h
  have h' : P.oneLeFinrank (r + 1) (a + b - b) := P.subEqAddNeg hM hA h hb
  rw [add_sub_cancel_right] at h'
  rcases h' with h' | h'
  · exact ha0 h'
  · omega

end MvPolynomialPolynomialConstBallData

private theorem charpolyEqProd {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (key : ι → ℕ ×ₗ ℕ) (hkeyImpl : Function.Injective key)
    (h : ∀ i j, key j < key i → M i j = 0) : M.charpoly = ∏ i, (X - C (M i i)) := by
  let _ : LinearOrder ι := LinearOrder.lift' key hkeyImpl
  convert Matrix.charpoly_of_isUpperTriangular M (fun i j hij => h i j hij)

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]

variable (F) in
private abbrev ArithmeticCarrier_7 (S : Finset (PlaceImpl k E)) : Type := Σ Q : S, Fin (Q.1.hasDerivAtEqEta F)

private theorem algebraMapInProof_68 (hAintInProof : FiniteDimensionalPlaceCondition) {P : PlaceImpl k F} {Q : PlaceImpl k E} (hQ : Q.finitePlaceEqFinrank F = P)
    {n : ℤ} {d : F} (hd : P.oneLeFinrank n d) : Q.oneLeFinrank (Q.hasDerivAtEqEta F * n) (algebraMap F E d) := by
  rcases hd with hd | hd
  · exact Or.inl (by simp [hd])
  by_cases hd0Impl : d = 0
  · exact Or.inl (by simp [hd0Impl])
  right
  rw [hAintInProof k F E Q d hd0Impl, hQ]
  exact mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _)

omit [IrreducibleSubmoduleCondition k F] in
private theorem existsValuationIdentity_2 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hR : PlaceCondition_3) (hW : PlaceCondition_5)
    (S : Finset (PlaceImpl k E)) :
    ∃ w : ArithmeticCarrier_7 F S → E, ∀ i, w i ≠ 0 ∧ i.1.1.valuationIdentity (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) (w i) := by
  have h : ∀ i : ArithmeticCarrier_7 F S, ∃ g : E, g ≠ 0 ∧ i.1.1.valuationIdentity g = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) g := by
    rintro ⟨⟨Q, hAddLeS⟩, j⟩
    obtain ⟨π, hπ⟩ := Q.valuationIdentityEqOne_3 hM hA hR
    have hValueNeZero : π ≠ 0 := by
      intro h
      rw [h, Q.valuationEqWithZero] at hπ
      omega
    obtain ⟨g, hg⟩ := hW k E S (fun Q' => if Q' = Q then π ^ (j : ℕ) else 0)
      (fun Q' => if Q' = Q then (j : ℤ) + 1 else (Q'.hasDerivAtEqEta F : ℤ))
    have hgQImpl := hg Q hAddLeS
    simp only [↓reduceIte] at hgQImpl
    have hordImpl : Q.valuationIdentity (π ^ (j : ℕ)) = (j : ℤ) := by rw [Q.orderIdentity_3 hM hValueNeZero, hπ, mul_one]
    have hsplit : g = π ^ (j : ℕ) + (g - π ^ (j : ℕ)) := by ring
    have hnot := notAddSubCancelRight hM hA Q (pow_ne_zero _ hValueNeZero) hordImpl hgQImpl
    rw [← hsplit] at hnot
    have hgeImpl : Q.oneLeFinrank (j : ℤ) g := by
      rw [hsplit]
      exact hA k E Q _ _ _ (Or.inr hordImpl.ge) (Q.leTransInProof (by omega) hgQImpl)
    have hg0 : g ≠ 0 := fun h0 => hnot (Or.inl h0)
    refine ⟨g, hg0, ?_, ?_⟩
    · rcases hgeImpl with h0 | h0
      · exact absurd h0 hg0
      · have : ¬((j : ℤ) + 1 ≤ Q.valuationIdentity g) := fun h1 => hnot (Or.inr h1)
        simp only
        omega
    · intro Q' hQ' hNeInProof
      have := hg Q' hQ'
      simp only [hNeInProof, ↓reduceIte, sub_zero] at this
      exact this
  choose w hw using h
  exact ⟨w, hw⟩

variable {P : PlaceImpl k F} {S : Finset (PlaceImpl k E)} {w : ArithmeticCarrier_7 F S → E}

omit [IrreducibleSubmoduleCondition k F] in
private theorem inrNatCastNonneg (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuationIdentity (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) (w i)) (i : ArithmeticCarrier_7 F S) (Q : PlaceImpl k E)
    (hQ : Q ∈ S) : Q.oneLeFinrank 0 (w i) := by
  by_cases h : Q = i.1.1
  · subst h
    exact Or.inr (by rw [(hw i).2.1]; exact Int.natCast_nonneg _)
  · exact Q.leTransInProof (Int.natCast_nonneg _) ((hw i).2.2 Q hQ h)

omit [IrreducibleSubmoduleCondition k F] in
private theorem valueEqZero_1465 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuationIdentity (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) (w i))
    (c : ArithmeticCarrier_7 F S → k) (Q : S) (m : ℕ) (hm : m ≤ Q.1.hasDerivAtEqEta F)
    (h : Q.1.oneLeFinrank m (∑ i, algebraMap k E (c i) * w i)) (j : Fin (Q.1.hasDerivAtEqEta F)) (hj : (j : ℕ) < m) :
    c ⟨Q, j⟩ = 0 := by
  by_contra hc
  have hex : ∃ n : ℕ, ∃ hn : n < Q.1.hasDerivAtEqEta F, c ⟨Q, ⟨n, hn⟩⟩ ≠ 0 ∧ n < m := ⟨j, j.2, hc, hj⟩
  obtain ⟨hnlt, hcnImpl, hnm⟩ := Nat.find_spec hex
  set n := Nat.find hex with denInProof_13
  set i0 : ArithmeticCarrier_7 F S := ⟨Q, ⟨n, hnlt⟩⟩ with hi0Impl
  have hrestImpl : Q.1.oneLeFinrank ((n : ℤ) + 1)
      (∑ i ∈ Finset.univ.erase i0, algebraMap k E (c i) * w i) := by
    apply Q.1.sumMembership hA
    intro i hi
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    obtain ⟨Q', j'⟩ := i
    by_cases hQ : Q' = Q
    · subst hQ
      by_cases hc' : c ⟨Q', j'⟩ = 0
      · rw [hc', map_zero, zero_mul]
        exact Or.inl rfl
      · have hj' : n < (j' : ℕ) := by
          have hNeInProof : (j' : ℕ) ≠ n := fun h => hii (by rw [hi0Impl, show j' = ⟨n, hnlt⟩ from Fin.ext h])
          by_contra hlt
          have := Nat.find_min' hex ⟨j'.2, hc', by omega⟩
          omega
        right
        rw [Q'.1.valuationIdentityIdentity_7 hM hC hc', (hw ⟨Q', j'⟩).2.1]
        simp only
        omega
    · have hgeImpl := (hw ⟨Q', j'⟩).2.2 Q.1 Q.2 (fun h => hQ (Subtype.ext h.symm))
      have := Q.1.algebraMapInProof_3 hM (Q.1.algebraMapInProof_4 hC (c ⟨Q', j'⟩)) hgeImpl
      rw [zero_add] at this
      exact Q.1.leTransInProof (by omega) this
  have hlead : Q.1.valuationIdentity (algebraMap k E (c i0) * w i0) = (n : ℤ) := by
    rw [Q.1.valuationIdentityIdentity_7 hM hC hcnImpl, (hw i0).2.1]
  have coeffInProof_52 : Q.1.oneLeFinrank ((n : ℤ) + 1) (∑ i, algebraMap k E (c i) * w i) :=
    Q.1.leTransInProof (by omega) h
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at coeffInProof_52
  exact notAddSubCancelRight hM hA Q.1
    (mul_ne_zero ((_root_.map_ne_zero _).2 hcnImpl) (hw i0).1) hlead hrestImpl coeffInProof_52

private theorem valueEqZero_1177 (hAintInProof : FiniteDimensionalPlaceCondition) (hV : PlaceAlgebraMapCondition) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) (hS : ∀ Q, Q.finitePlaceEqFinrank F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuationIdentity (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) (w i))
    (b : ArithmeticCarrier_7 F S → F) (hb : ∀ i, P.oneLeFinrank 0 (b i)) (Q : S) (m : ℕ) (hm : m ≤ Q.1.hasDerivAtEqEta F)
    (h : Q.1.oneLeFinrank m (∑ i, algebraMap F E (b i) * w i)) (j : Fin (Q.1.hasDerivAtEqEta F)) (hj : (j : ℕ) < m) :
    P.val (b ⟨Q, j⟩) = 0 := by
  refine valueEqZero_1465 hM hA hC hw (fun i => P.val (b i)) Q m hm ?_ j hj
  have hsplit : ∑ i, algebraMap k E (P.val (b i)) * w i = ∑ i, algebraMap F E (b i) * w i -
      ∑ i, algebraMap F E (b i - algebraMap k F (P.val (b i))) * w i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [hsplit]
  refine Q.1.subEqAddNeg hM hA h (Q.1.leTransInProof (by omega : (m : ℤ) ≤ Q.1.hasDerivAtEqEta F)
    (Q.1.sumMembership hA _ _ _ fun i _ => ?_))
  have h1 := algebraMapInProof_68 hAintInProof ((hS Q.1).2 Q.2) (P.algebraMapInProof_8 hV (hb i))
  have h2 := inrNatCastNonneg hw i Q.1 Q.2
  have := Q.1.algebraMapInProof_3 hM h1 h2
  rwa [mul_one, add_zero] at this

private theorem valuationIdentityExistsMinImage (hAintInProof : FiniteDimensionalPlaceCondition) (hV : PlaceAlgebraMapCondition) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) (hS : ∀ Q, Q.finitePlaceEqFinrank F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuationIdentity (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) (w i))
    {z : F} (hz : P.valuationIdentity z = 1) (a : ArithmeticCarrier_7 F S → F)
    (ha : ∀ Q ∈ S, Q.oneLeFinrank 0 (∑ i, algebraMap F E (a i) * w i)) (i : ArithmeticCarrier_7 F S) :
    P.oneLeFinrank 0 (a i) := by
  by_contra hneg
  let g : ArithmeticCarrier_7 F S → ℤ := fun i => if a i = 0 then 0 else P.valuationIdentity (a i)
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_min_image Finset.univ g ⟨i, Finset.mem_univ i⟩
  have hai : a i ≠ 0 := fun h => hneg (Or.inl h)
  have hgi : g i < 0 := by
    simp only [g, hai, ↓reduceIte]
    exact lt_of_not_ge fun h => hneg (Or.inr h)
  have hr : g i0 < 0 := lt_of_le_of_lt (hi0Impl i (Finset.mem_univ _)) hgi
  have ha0 : a i0 ≠ 0 := by
    intro h
    simp [g, h] at hr
  have hValuationIdentityIdentity_3 : g i0 = P.valuationIdentity (a i0) := by simp only [g, ha0, ↓reduceIte]
  have hz0Impl : z ≠ 0 := by
    intro h
    rw [h, P.valuationEqWithZero] at hz
    omega
  set N := (-(g i0)).toNat with denInProof_14
  have hN : (N : ℤ) = -(g i0) := Int.toNat_of_nonneg (by omega)
  let b : ArithmeticCarrier_7 F S → F := fun i => z ^ N * a i
  have hb : ∀ i, P.oneLeFinrank 0 (b i) := by
    intro i'
    by_cases h : a i' = 0
    · exact Or.inl (by simp [b, h])
    · right
      simp only [b]
      rw [hM k F P _ _ (pow_ne_zero _ hz0Impl) h, P.orderIdentity_3 hM hz0Impl, hz]
      have := hi0Impl i' (Finset.mem_univ _)
      simp only [g, h, ↓reduceIte] at this
      omega
  have hsum : ∀ Q ∈ S, Q.oneLeFinrank (Q.hasDerivAtEqEta F) (∑ i, algebraMap F E (b i) * w i) := by
    intro Q hQ
    have heq : ∑ i, algebraMap F E (b i) * w i =
        algebraMap F E (z ^ N) * ∑ i, algebraMap F E (a i) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, map_mul]
      ring
    rw [heq]
    have integerInProof_16 : P.oneLeFinrank (N : ℤ) (z ^ N) := Or.inr (by rw [P.orderIdentity_3 hM hz0Impl, hz, mul_one])
    have h1 := algebraMapInProof_68 hAintInProof ((hS Q).2 hQ) integerInProof_16
    have := Q.algebraMapInProof_3 hM h1 (ha Q hQ)
    rw [add_zero] at this
    refine Q.leTransInProof ?_ this
    have : (1 : ℤ) ≤ N := by omega
    nlinarith [Int.natCast_nonneg (Q.hasDerivAtEqEta F)]
  have hvalImpl : P.val (b i0) = 0 :=
    valueEqZero_1177 hAintInProof hV hM hA hC hS hw b hb i0.1 (i0.1.1.hasDerivAtEqEta F) le_rfl
      (hsum _ i0.1.2) i0.2 i0.2.2
  have h1 : P.oneLeFinrank 1 (b i0) := by
    have := P.algebraMapInProof_8 hV (hb i0)
    rwa [hvalImpl, map_zero, sub_zero] at this
  rcases h1 with h | h
  · exact ha0 (by simpa [b, pow_ne_zero _ hz0Impl] using h)
  · simp only [b] at h
    rw [hM k F P _ _ (pow_ne_zero _ hz0Impl) ha0, P.orderIdentity_3 hM hz0Impl, hz] at h
    omega

private theorem linearIndependentInProof_38 (hAintInProof : FiniteDimensionalPlaceCondition) (hV : PlaceAlgebraMapCondition) (hM : PlaceValuationIdentityCondition_2)
    (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hS : ∀ Q, Q.finitePlaceEqFinrank F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuationIdentity (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) (w i))
    {z : F} (hz : P.valuationIdentity z = 1) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  by_contra hNeInProof
  have hz0Impl : z ≠ 0 := by
    intro h
    rw [h, P.valuationEqWithZero] at hz
    omega
  let a : ArithmeticCarrier_7 F S → F := fun i => (g i0 * z)⁻¹ * g i
  have ha : ∀ Q ∈ S, Q.oneLeFinrank 0 (∑ i, algebraMap F E (a i) * w i) := by
    intro Q _
    left
    have heq : ∑ i, algebraMap F E (a i) * w i =
        algebraMap F E ((g i0 * z)⁻¹) * ∑ i, g i • w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, map_mul, Algebra.smul_def]
      ring
    rw [heq, hg, mul_zero]
  have h := valuationIdentityExistsMinImage hAintInProof hV hM hA hC hS hw hz a ha i0
  have hai : a i0 = z⁻¹ := by
    simp only [a]
    field_simp
  rw [hai] at h
  rcases h with h | h
  · exact inv_ne_zero hz0Impl h
  · rw [P.orderIdentity hM hz0Impl, hz] at h
    omega

private theorem linearMapEqProd_3 (hAintInProof : FiniteDimensionalPlaceCondition) (hV : PlaceAlgebraMapCondition) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3) (hS : ∀ Q, Q.finitePlaceEqFinrank F = P ↔ Q ∈ S)
    (hw : ∀ i, w i ≠ 0 ∧ i.1.1.valuationIdentity (w i) = ((i.2 : ℕ) : ℤ) ∧
      ∀ Q ∈ S, Q ≠ i.1.1 → Q.oneLeFinrank (Q.hasDerivAtEqEta F) (w i))
    {z : F} (hz : P.valuationIdentity z = 1) (B : Module.Basis (ArithmeticCarrier_7 F S) F E) (hB : ∀ i, B i = w i)
    (f : E) (hf : ∀ Q ∈ S, Q.oneLeFinrank 0 f) :
    (∀ i, P.oneLeFinrank 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.hasDerivAtEqEta F := by
  set A := LinearMap.toMatrix B B (LinearMap.mulLeft F f) with hAEqAdd
  have hχ : A.charpoly = (LinearMap.mulLeft F f).charpoly := LinearMap.charpoly_toMatrix _ B
  have hcol : ∀ j, f * w j = ∑ i, algebraMap F E (A i j) * w i := by
    intro j
    calc f * w j = ∑ i, B.repr (f * w j) i • B i := (B.sum_repr _).symm
      _ = ∑ i, algebraMap F E (A i j) * w i := by
        simp [A, hB, Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul]
  have hAint : ∀ i j, P.oneLeFinrank 0 (A i j) := by
    intro i j
    refine valuationIdentityExistsMinImage hAintInProof hV hM hA hC hS hw hz (fun i => A i j) (fun Q hQ => ?_) i
    rw [← hcol j]
    have := Q.algebraMapInProof_3 hM (hf Q hQ) (inrNatCastNonneg hw j Q hQ)
    rwa [add_zero] at this
  let A' : Matrix (ArithmeticCarrier_7 F S) (ArithmeticCarrier_7 F S) P.R :=
    Matrix.of fun i j => ⟨A i j, (hR k F P _).2 (hAint i j)⟩
  have hIntegrableGtMul_2 : A'.map P.R.subtype = A := by
    ext i j
    rfl
  let φ : P.R →+* k :=
    { toFun := fun x => P.val (x : F)
      map_one' := by simpa using P.algebraMapEqC hM hA hC hV 1
      map_mul' := fun x y => by
        show P.val ((x : F) * y) = P.val x * P.val y
        exact P.algebraMapInProof_2 hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2)
      map_zero' := by simpa using P.algebraMapEqC hM hA hC hV 0
      map_add' := fun x y => by
        show P.val ((x : F) + y) = P.val x + P.val y
        exact P.addNePadicValRat hM hA hC hV ((hR k F P x).1 x.2) ((hR k F P y).1 y.2) }
  have hcoeff : ∀ i, (LinearMap.mulLeft F f).charpoly.coeff i = ((A'.charpoly.coeff i : P.R) : F) := by
    intro i
    rw [← hχ, ← hIntegrableGtMul_2, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  refine ⟨fun i => by rw [hcoeff]; exact (hR k F P _).1 (Subtype.mem _), ?_⟩
  have hdegImpl : (LinearMap.mulLeft F f).charpoly.natDegree = Fintype.card (ArithmeticCarrier_7 F S) := by
    rw [← hχ]
    exact Matrix.charpoly_natDegree_eq_dim A
  have h1 : ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
      C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i = (A'.map φ).charpoly := by
    rw [Matrix.charpoly_map]
    rw [Polynomial.as_sum_range_C_mul_X_pow' (A'.charpoly.map φ)
      (n := (LinearMap.mulLeft F f).charpoly.natDegree + 1) ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, hcoeff]
      rfl
    · calc (A'.charpoly.map φ).natDegree ≤ A'.charpoly.natDegree := natDegree_map_le
        _ = Fintype.card (ArithmeticCarrier_7 F S) := Matrix.charpoly_natDegree_eq_dim A'
        _ < _ := by omega
  have hentry : ∀ r i, (A'.map φ) r i = P.val (A r i) := fun r i => rfl
  have hoff : ∀ r i : ArithmeticCarrier_7 F S, r.1 ≠ i.1 → P.val (A r i) = 0 := by
    intro r i hri
    refine valueEqZero_1177 hAintInProof hV hM hA hC hS hw (fun r => A r i) (fun r => hAint r i) r.1
      (r.1.1.hasDerivAtEqEta F) le_rfl ?_ r.2 r.2.2
    rw [← hcol i]
    have := r.1.1.algebraMapInProof_3 hM (hf r.1.1 r.1.2)
      ((hw i).2.2 r.1.1 r.1.2 (fun h => hri (Subtype.ext h)))
    rwa [zero_add] at this
  have hSumEqZero : ∀ (Q : S) (l j : Fin (Q.1.hasDerivAtEqEta F)), (j : ℕ) ≤ l →
      P.val (A ⟨Q, j⟩ ⟨Q, l⟩ - if j = l then algebraMap k F (Q.1.val f) else 0) = 0 := by
    intro Q l j hjl
    let c := Q.1.val f
    let i : ArithmeticCarrier_7 F S := ⟨Q, l⟩
    let b : ArithmeticCarrier_7 F S → F := fun r => A r i - if r = i then algebraMap k F c else 0
    have hb : ∀ r, P.oneLeFinrank 0 (b r) := fun r => by
      refine P.subEqAddNeg hM hA (hAint r i) ?_
      split_ifs
      · exact P.algebraMapInProof_4 hC c
      · exact Or.inl rfl
    have hsum : ∑ r, algebraMap F E (b r) * w r = (f - algebraMap k E c) * w i := by
      simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib, ← hcol i, apply_ite (algebraMap F E),
        map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← IsScalarTower.algebraMap_apply]
    have hgeImpl : Q.1.oneLeFinrank ((l : ℕ) + 1 : ℕ) (∑ r, algebraMap F E (b r) * w r) := by
      rw [hsum]
      have h1 := Q.1.algebraMapInProof_8 hV (hf Q.1 Q.2)
      have h2 : Q.1.oneLeFinrank ((l : ℕ) : ℤ) (w i) := Or.inr (hw i).2.1.ge
      have := Q.1.algebraMapInProof_3 hM h1 h2
      push_cast
      rwa [add_comm] at this
    have := valueEqZero_1177 hAintInProof hV hM hA hC hS hw b hb Q ((l : ℕ) + 1) l.2 hgeImpl j
      (by omega)
    simpa [b, i, Sigma.mk.injEq] using this
  have hlowImpl : ∀ (Q : S) (l j : Fin (Q.1.hasDerivAtEqEta F)), (j : ℕ) < l → P.val (A ⟨Q, j⟩ ⟨Q, l⟩) = 0 := by
    intro Q l j hjl
    have := hSumEqZero Q l j hjl.le
    have hNeInProof : j ≠ l := fun h => by rw [h] at hjl; exact lt_irrefl _ hjl
    simpa [hNeInProof] using this
  have hdiag : ∀ i : ArithmeticCarrier_7 F S, P.val (A i i) = i.1.1.val f := by
    rintro ⟨Q, l⟩
    have h0 := hSumEqZero Q l l le_rfl
    simp only [↓reduceIte] at h0
    have hsub : A ⟨Q, l⟩ ⟨Q, l⟩ = (A ⟨Q, l⟩ ⟨Q, l⟩ - algebraMap k F (Q.1.val f)) +
        algebraMap k F (Q.1.val f) := by ring
    rw [hsub, P.addNePadicValRat hM hA hC hV (P.subEqAddNeg hM hA (hAint _ _) (P.algebraMapInProof_4 hC _))
      (P.algebraMapInProof_4 hC _), h0, P.algebraMapEqC hM hA hC hV, zero_add]
  let key : ArithmeticCarrier_7 F S → ℕ ×ₗ ℕ := fun i => toLex ((S.equivFin i.1 : ℕ), (i.2 : ℕ))
  have hkeyImpl : Function.Injective key := by
    rintro ⟨Q, j⟩ ⟨Q', j'⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    obtain rfl : Q = Q' := S.equivFin.injective (Fin.ext h.1)
    obtain rfl : j = j' := Fin.ext h.2
    rfl
  have htriImpl : ∀ i r, key r < key i → (A'.map φ).transpose i r = 0 := by
    rintro ⟨Q, l⟩ ⟨Q', j⟩ hlt
    rw [Matrix.transpose_apply, hentry]
    by_cases hQ : Q' = Q
    · subst hQ
      apply hlowImpl
      simpa only [key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using hlt
    · exact hoff _ _ hQ
  rw [h1, ← Matrix.charpoly_transpose, charpolyEqProd _ key hkeyImpl htriImpl]
  simp only [Matrix.transpose_apply, hentry, hdiag]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort S (fun Q => (X - C (Q.val f)) ^ Q.hasDerivAtEqEta F)

end Ext

theorem linearIndependentHcard : PlaceConditionCondition_31 := by
  intro hSR hAintInProof _ _ hV hM hA hC hR hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  obtain ⟨z, hz⟩ := P.valuationIdentityEqOne_3 hM hA hR
  obtain ⟨w, hw⟩ := existsValuationIdentity_2 (F := F) hM hA hR hW S
  have hli := linearIndependentInProof_38 hAintInProof hV hM hA hC hS hw hz
  have hcard : Fintype.card (ArithmeticCarrier_7 F S) = Module.finrank F E := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort S (fun Q => Q.hasDerivAtEqEta F)]
    exact hsum
  exact ⟨S, hS, linearMapEqProd_3 hAintInProof hV hM hA hC hR hS hw hz
    (basisOfLinearIndependentOfCardEqFinrank' w hli hcard) (fun i => by simp) f
    (fun Q hQ => hf Q ((hS Q).2 hQ))⟩

end Arithmetic.FunctionFieldCurves
