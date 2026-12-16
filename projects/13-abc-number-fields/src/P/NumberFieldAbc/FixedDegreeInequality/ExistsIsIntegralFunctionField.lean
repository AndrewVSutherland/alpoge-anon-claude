import P.NumberFieldAbc.FixedDegreeInequality.Chart
import P.NumberFieldAbc.FixedDegreeInequality.Matrix2
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax
import P.NumberFieldAbc.FixedDegreeInequality.First
import P.NumberFieldAbc.FixedDegreeInequality.EmptyElimEmpty
import P.NumberFieldAbc.FixedDegreeInequality.SupportFilter
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorIndex2
import P.NumberFieldAbc.FixedDegreeInequality.ElimInr
import P.NumberFieldAbc.FixedDegreeInequality.CastGtHsize
import P.NumberFieldAbc.FixedDegreeInequality.UnitsElements
import P.NumberFieldAbc.FixedDegreeInequality.HclosureHkill
import P.NumberFieldAbc.FixedDegreeInequality.Hkill
import P.NumberFieldAbc.FixedDegreeInequality.SuccMaxLe

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeConditionCondition_4

theorem indexLeSum (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, mapDomainEqDegree p I l := by
  simp only [index, mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem comapLinearMap (bGt : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ submoduleInProof_17 p K n x a) : ∀ N : ℕ, y ^ N ∈ submoduleInProof_17 p K n x (N * a)
  | 0 => by simpa using (bGt p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (bGt p K n η S x).2.2.1 _ _ _ _ (comapLinearMap bGt p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem coeffIdentity_4 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, coeffIdentity_4 a n, pow_succ]

end PrimeConditionCondition_4

open PrimeConditionCondition_4

theorem bGtDom : PrimeConditionCondition_4 := by
  intro bGt dom G midCells m D
  obtain ⟨e, he, hend⟩ := midCells m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk hlowImpl
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.hGLtP
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := hend p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.primeCharP_3.1 hc.primeCharP_3.2.1 fun I
      hI => by
    refine hlowImpl I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, mapDomainEqDegree p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have hpmImpl : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (wittVector_39 m D (s + r)) I
        ≤ wittVector_39 m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (indexLeSum p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (wittVector_36 m D (s + r) + 1) * p ^ m := by
          rw [wittVector_36, ← mul_assoc, add_mul, one_mul]; omega
  have lw := bGt p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.completionIdentityGt.2 f
    have le := bGt p K (m + 1) _ S (P.evalIdentity_2 z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeffIdentity_4, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.addLtCard.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have hWittVectorIdentity_3 : OfEquivEquivCondition p K (m + 1) (P.evalIdentity_2 z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, coeffIdentity_4]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (comapLinearMap bGt p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : submoduleInProof_17 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => hWittVectorIdentity_3).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : submoduleInProof_17 p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤
          submoduleInProof_17 p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [coeffIdentity_4, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
          ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', hinImpl⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := comapLinearMap bGt p K (m + 1) w _ _ (hinImpl 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
          (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans
          (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition PrimeCharPCondition_2)
open Arithmetic.FixedDegree.TeichmullerCoeffPosOneCoeffZeroTheory

namespace PrimeConditionCondition_5

theorem xLeK {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) :
    x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem powBoundInProof_801 {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + wittVector_39 m D n + wittVector_36 m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold wittVector_36 wittVector_39
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
        (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤
      (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem lastBound {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem finBound {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (wittVector_36 m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold wittVector_36 wittVector_39
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith

theorem addBound_358 (m D n : ℕ) : 2 * m + 2 ≤ wittVector_39 m D n := by
  unfold wittVector_39
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem mulLePow_48 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem mulLePow_60 {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem powBoundInProof_586 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤
    (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 :=
      Nat.pow_le_pow_left (by have := lastBound hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have pointsInProof_13 : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem powBoundInProof_653 {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (lastBound hw) 11
  rwa [← pow_mul] at h

def finsuppMembership (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def existsIsIntegralFunctionField {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : ShapeKindData s r φ) (z : IterateClass s r φ (WittVector p S))
        (Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then submoduleInProof_89 p m Γ T (a / L) (s - a % L) P z Q else
      {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem submoduleInclusion_4 {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type}
    [Field K]
    [CommRing S] [Algebra K S] {P : ShapeKindData s r φ} {z : IterateClass s r φ (WittVector p S)}
    {Q : MatrixCoeffCarrier K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (hjL : s < j + L) (ha : θ' * L + (s - j) < a) :
    submoduleInProof_89 p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, existsIsIntegralFunctionField p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have hdivImpl : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have hmodImpl : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold existsIsIntegralFunctionField
  simp only [hc, ↓reduceIte, hdivImpl, hmodImpl, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem unfoldWittVectorLe (primeCondition_23 : PrimeCondition_8) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : IterateClass s r φ (WittVector p S))
    (h : k ≤ k') :
    submoduleInProof_161 p m k ρ z ≤ submoduleInProof_161 p m k' ρ z := by
  unfold submoduleInProof_161
  exact primeCondition_23 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem coeffLeCard (hL : PrimeCharPCondition_2) (primeCondition_23 : PrimeCondition_8) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : IterateClass s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k)
    (hk : k' ≤ k) :
    Submodule.span K {b} * submoduleInProof_17 p K (m + 1) y c ⊔ (𝔄 ⊔ submoduleInProof_161 p m k' ρ z) * submoduleInProof_17 p K
        (m + 1) w c ≤
      Submodule.span K {b} * submoduleInProof_17 p K (m + 1) y k ⊔ (𝔄 ⊔ submoduleInProof_161 p m k ρ z) * submoduleInProof_17 p K
          (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (monotoneInProof_3 hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (unfoldWittVectorLe primeCondition_23 ρ z hk) _)
        (monotoneInProof_3 hL w (by exact_mod_cast hc)))

theorem submoduleBound_8 (hL : PrimeCharPCondition_2) {n diagonalInProof_6 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S)
    (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : diagonalInProof_6 + c₄ ≤ k) :
    Submodule.span K {b} * submoduleInProof_17 p K n y c₄ ⊔ 𝔄 * submoduleInProof_17 p K n w diagonalInProof_6 * submoduleInProof_17 p K n w c₄ ≤
      Submodule.span K {b} * submoduleInProof_17 p K n y k ⊔ (𝔄 ⊔ 𝓡) * submoduleInProof_17 p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (monotoneInProof_3 hL _
      (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact monotoneInProof_3 hL w (show (diagonalInProof_6 : ℝ) + c₄ ≤ k by exact_mod_cast hc)
      (mulMemAdd hL w hy hy')

end Spaces

end PrimeConditionCondition_5

theorem hbalanced_2 : PrimeConditionCondition_5 := by
  intro orderInProof_33 hL hWD hASImpl primeCondition_23 _ stepsInProof dualInProof_77 G schemeInProof_22 m D
  obtain ⟨e, he, hE⟩ := schemeInProof_22 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN hbalanced hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := wittVector_39 m D (s + r)
  set Θ := wittVector_36 m D (s + r)
  set L := s + 1 - P.j₁
  have hL0Impl : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, PrimeConditionCondition_5.finBound (by omega) (by omega),
      PrimeConditionCondition_5.finsuppMembership s L Θ, ?_, ?_⟩
  · intro a j h
    unfold PrimeConditionCondition_5.finsuppMembership at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a hL0Impl
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ naturalInProof_51 hEvalConditionDen spacesInProof hScEqBy finrankInProof_26 reflInProof_10 spacesInProof_2 k hk
  have hC : P.PrimeCharPMvPolynomialWittVectorData p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, hbalanced, hB, by omega, hp, hρ, naturalInProof_51, hEvalConditionDen, spacesInProof, hScEqBy, finrankInProof_26, reflInProof_10, spacesInProof_2⟩
  have hEx : ∀ l, OfEquivEquivCondition p K (m + 1) w g (z.x l) ∧ ∀ kkImpl,
      OfEquivEquivCondition p K (m + 1) w g (z.ν l kkImpl) := spacesInProof_2.1
  obtain ⟨-, hdegImpl, -⟩ := naturalInProof_51
  set kw := m + Γ + Θ + (g + 1) ^ 3 with complexInProof_8
  have hPowEqPowBound_25 : kw ≤ (g + 2) ^ 6 := PrimeConditionCondition_5.powBoundInProof_801 (by omega) (by omega) (by omega)
  have hAddEqAddBound_2 : 2 * m + 2 ≤ Γ := PrimeConditionCondition_5.addBound_358 m D (s + r)
  set gen := PrimeConditionCondition_5.existsIsIntegralFunctionField p m Γ T Θ L e P z Q with hgen
  set GcdCondition_2 := submoduleInProof_17 p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have finrankLog_3 : ∀ a realInProof_3, realInProof_3 ≤ Θ → realInProof_3 * L + (s - P.j₁) < a →
      SubmoduleCondition p m Γ (realInProof_3 + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * GcdCondition_2) := fun a realInProof_3 hθ hlt =>
    dualInProof_77 p m D W T θ B e t g Γ realInProof_3 kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (PrimeConditionCondition_5.submoduleInclusion_4 hθ hjs (by omega) hlt)
  have honeImpl : (1 : S) ∈ submoduleInProof_17 p K (m + 1) w k :=
    monotoneInProof_3 hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := hWD p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hdegImpl b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l kkImpl, OfEquivEquivCondition p K (m + 1) w (2 * g : ℕ) (P.matrixInProof_75 z j l kkImpl) := by
    intro j l kkImpl
    have hf : OfEquivEquivCondition p K (m + 1) w g (P.fieldIdentity z j l kkImpl) := by
      unfold ShapeKindData.fieldIdentity
      split_ifs
      · exact (hEx l).2 _
      · exact wittVector_62 hL w g
      · exact wittVector_12 hL w g
    rw [two_mul]
    exact lenInProof hL w (hEx l).1 hf
  have hSubmoduleEqBy_29 : ∀ θ' j, submoduleInProof_89 p m Γ T θ' j P z Q ⊆ (submoduleInProof_17 p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, OfEquivEquivCondition p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      gcongrInProof hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (hEx l).1
    refine monotoneInProof_3 hL w ?_ (hASImpl p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x
        (P.matrixInProof_75 z j) w Q I hQ hx
      fun l kkImpl => hcols j l kkImpl)
    exact_mod_cast PrimeConditionCondition_5.xLeK
        (PrimeConditionCondition_5.mulLePow_48 (by omega) (by omega)) (by norm_num) hk
  have hpowImpl : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ submoduleInProof_17 p K (m + 1) w k := by
    have h0 := powMemMul hL w ((hEx P.l₁).1 0 (by omega)) (e * p ^ m)
    refine monotoneInProof_3 hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
        ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast PrimeConditionCondition_5.xLeK (PrimeConditionCondition_5.mulLePow_60 (by omega))
        (by norm_num) hk
  have extInProof_18 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    PrimeConditionCondition_5.xLeK (PrimeConditionCondition_5.powBoundInProof_586 hPowEqPowBound_25) (by norm_num) hk
  refine orderInProof_33 K S φ (submoduleInProof_17 p K (m + 1) w k) (submoduleInProof_161 p m k ρ z) _ _ gen honeImpl ?_ ?_
  · intro a ha y hy
    by_cases hALeL : a < (Θ + 1) * L
    · have hy' : y ∈ submoduleInProof_89 p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, PrimeConditionCondition_5.existsIsIntegralFunctionField, hALeL, ↓reduceIte] using hy
      refine ⟨hSubmoduleEqBy_29 _ _ hy', fun f => ?_⟩
      have hmodImpl := Nat.mod_lt a hL0Impl
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hALeL))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have hfam : PrimeConditionCondition_5.finsuppMembership s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [PrimeConditionCondition_5.finsuppMembership, hALeL]
      have hSubmoduleEqBy_5 : SubmoduleCondition p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * GcdCondition_2) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact finrankLog_3 a q (by omega) (by omega)
      have hst := stepsInProof p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC hAddEqAddBound_2
        (by rw [complexInProof_8]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) hSubmoduleEqBy_5
        (by simp only; omega)
        (fun j' hj' hjInProof_3 => by
          simp only at hj'
          exact PrimeConditionCondition_5.submoduleInclusion_4 hθ hjInProof_3 (by omega) (by omega)) hy'
      have hPowIdentity_189 : (2 * g + kw + 2) ^ 11 ≤ k :=
        PrimeConditionCondition_5.xLeK (PrimeConditionCondition_5.powBoundInProof_653 hPowEqPowBound_25) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (PrimeConditionCondition_5.finsuppMembership s L Θ a) f).coeff 0 ^ p ^ m} *
          submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z (PrimeConditionCondition_5.finsuppMembership s L Θ a) f) k ⊔ _
      rw [hfam]
      exact PrimeConditionCondition_5.coeffLeCard hL primeCondition_23 ρ z w _ _ _ hPowIdentity_189
        (PrimeConditionCondition_5.xLeK hPowEqPowBound_25 (by norm_num) hk) hst
    · have hAEqAeval : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, PrimeConditionCondition_5.existsIsIntegralFunctionField,  hALeL, ↓reduceIte, Set.mem_singleton_iff]
            using hy
      subst hy'
      refine ⟨hpowImpl, fun f => ?_⟩
      have hfam : PrimeConditionCondition_5.finsuppMembership s      L Θ a = none := by simp [PrimeConditionCondition_5.finsuppMembership, hALeL]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * GcdCondition_2) hC (by omega) le_rfl
        (finrankLog_3 a Θ le_rfl (by rw [hAEqAeval, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (PrimeConditionCondition_5.finsuppMembership s L Θ a) f).coeff 0 ^ p ^ m} *
          submoduleInProof_17 p K (m + 1) (P.evalIdentity_2 z  (PrimeConditionCondition_5.finsuppMembership s L Θ a) f) k ⊔ _
      rw [hfam]
      exact PrimeConditionCondition_5.submoduleBound_8 hL w _          _ _ _ extInProof_18 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * GcdCondition_2) hC (by omega) le_rfl
      (finrankLog_3 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_))
        (monotoneInProof_3 hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, PrimeConditionCondition_5.existsIsIntegralFunctionField, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast PrimeConditionCondition_5.xLeK le_rfl (by norm_num) hk

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

theorem lenHlastPrimeCondition : LenConditionCardConditionCondition :=
  spanLinear lenHlast mulLeMulDepBound wittVectorMatrix matrixInProof_252 memRestrictSupportIffPowPos
      primeCondition_6 primeCondition_3 wittVectorCoeffCondition primeCondition_4 bGtNormal castGtHsize linUnits
          linAevalIdentity unitsElements hclosureHkill hkill_2 hcomapEqSubmodule bGtDom
              hbalanced_2

end Arithmetic.FixedDegree
