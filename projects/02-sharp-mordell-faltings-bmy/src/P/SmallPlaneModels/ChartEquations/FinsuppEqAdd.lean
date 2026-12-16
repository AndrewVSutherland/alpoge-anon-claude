module
public import P.SmallPlaneModels.ChartEquations.DerivIdealSheafIteratePowLe

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace ProjectiveVarietiesCondition_2

variable {R S : Type*} [CommRing R] [CommRing S] (ν : ProjectiveVarietiesCondition_2 R)

def SizeMonomialCondition (N : ℕ) (p : R[X]) : Prop :=
  ∃ l : List (ℕ × R), l.length ≤ 2 ^ N ∧ (∀ t ∈ l, ν.size t.2 + t.1 ≤ N) ∧
    p = (l.map fun t => monomial t.1 t.2).sum

def supportCoeff_21 (p : R[X]) : ℕ := sInf {N | ν.SizeMonomialCondition N p}

private theorem powLePowRight_2 {N M : ℕ} {p : R[X]} (h : ν.SizeMonomialCondition N p) (hNM : N ≤ M) :
    ν.SizeMonomialCondition M p := by
  obtain ⟨l, hl, hs, e⟩ := h
  exact ⟨l, hl.trans (Nat.pow_le_pow_right (by norm_num) hNM), fun t ht => (hs t ht).trans hNM, e⟩

private theorem rangeIdentity_241 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem rangeCoeff_21 {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a)
    (hc : ∀ k, ν.size (p.coeff k) ≤ c) : ν.SizeMonomialCondition (a + c) p := by
  refine ⟨(List.range (a + 1)).map fun k => (k, p.coeff k), ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_range]
    calc a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    have h₁ := List.mem_range.1 hk
    have h₂ := hc k
    dsimp only
    omega
  · rw [List.map_map, ← rangeIdentity_241]
    exact p.as_sum_range' (a + 1) (by omega)

private theorem existsRangeCoeffRange (p : R[X]) : ∃ N, ν.SizeMonomialCondition N p :=
  ⟨_, rangeCoeff_21 ν (c := ∑ k ∈ Finset.range (p.natDegree + 1), ν.size (p.coeff k)) le_rfl fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact Finset.single_le_sum (f := fun k => ν.size (p.coeff k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ν.size_zero]; exact Nat.zero_le _⟩

private theorem monomialIdentity_74 (l : List (ℕ × R)) :
    ((l.map fun t => (t.1, -t.2)).map fun t => monomial t.1 t.2).sum =
      -(l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, neg_add, map_neg]

private theorem monomialIdentity_50 (s : ℕ × R) (l : List (ℕ × R)) :
    ((l.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      monomial s.1 s.2 * (l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, mul_add, monomial_mul_monomial]

private theorem flatMapEqMonomial (l₁ l₂ : List (ℕ × R)) :
    ((l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      (l₁.map fun t => monomial t.1 t.2).sum * (l₂.map fun t => monomial t.1 t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, monomialIdentity_50, List.map_cons,
      List.sum_cons, add_mul]

private theorem flatMapEqMul (l₁ l₂ : List (ℕ × R)) :
    (l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring

private theorem supportEqCoeff (l : List (ℕ × R)) (k : ℕ) :
    (l.map fun t => monomial t.1 t.2).sum.coeff k = (l.map fun t => if t.1 = k then t.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_monomial, ih]

private theorem sizeLeAdd_2 (μ : ProjectiveVarietiesCondition_2 S) {a : ℕ} (l : List S) (h : ∀ x ∈ l, μ.size x ≤ a) :
    μ.size l.sum ≤ l.length * (a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, add_one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    have := μ.sizeLeMax x l.sum
    omega

private theorem polynomialIdentity_54 (f : R →+* S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.map f =
      ((l.map fun t => (t.1, f t.2)).map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Polynomial.map_add, map_monomial, ih]

private theorem monomialEqSum_3 (f : R →+* S) (y : S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.eval₂ f y = (l.map fun t => f t.2 * y ^ t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, eval₂_add, eval₂_monomial, ih]

theorem supportCoeffIff {N : ℕ} {p : R[X]} : ν.supportCoeff_21 p ≤ N ↔ ν.SizeMonomialCondition N p := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := ν.existsRangeCoeffRange p
    exact powLePowRight_2 ν (Nat.sInf_mem (s := {N | ν.SizeMonomialCondition N p}) ⟨M, hM⟩) h
  · exact fun h => Nat.sInf_le h

theorem supportCoeffEqZero_4 : ν.supportCoeff_21 0 = 0 := by
  exact Nat.le_zero.1 (ν.supportCoeffIff.2 ⟨[], by simp, by simp, by simp⟩)

theorem supportCoeffEqZero_5 : ν.supportCoeff_21 1 = 0 := by
  exact Nat.le_zero.1 (ν.supportCoeffIff.2 ⟨[(0, 1)], by simp, by simp, by simp⟩)

private theorem supportCoeffBound_59 (p : R[X]) : ν.supportCoeff_21 (-p) ≤ ν.supportCoeff_21 p := by
  obtain ⟨l, hl, hs, e⟩ := ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 p))
  refine ν.supportCoeffIff.2 ⟨l.map fun t => (t.1, -t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simpa using hs u hu
  · rw [monomialIdentity_74, e]

theorem supportCoeffIdentity_8 (p : R[X]) : ν.supportCoeff_21 (-p) = ν.supportCoeff_21 p := by
  exact le_antisymm (ν.supportCoeffBound_59 p) (by simpa using ν.supportCoeffBound_59 (-p))

theorem supportCoeffBound_31 (p q : R[X]) : ν.supportCoeff_21 (p * q) ≤ ν.supportCoeff_21 p + ν.supportCoeff_21 q := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ := ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 p))
  obtain ⟨l₂, h₂, s₂, e₂⟩ := ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 q))
  refine ν.supportCoeffIff.2 ⟨l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2), ?_, ?_, ?_⟩
  · rw [flatMapEqMul, pow_add]; exact Nat.mul_le_mul h₁ h₂
  · intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := ν.sizeIdentity s.2 u.2
    have := s₁ s hs
    have := s₂ u hu
    dsimp only
    omega
  · rw [flatMapEqMonomial, ← e₁, ← e₂]

theorem supportCoeffBound_39 (p q : R[X]) : ν.supportCoeff_21 (p + q) ≤ max (ν.supportCoeff_21 p) (ν.supportCoeff_21 q) + 1 := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ :=
    powLePowRight_2 ν (ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 p))) (le_max_left _ (ν.supportCoeff_21 q))
  obtain ⟨l₂, h₂, s₂, e₂⟩ :=
    powLePowRight_2 ν (ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 q))) (le_max_right (ν.supportCoeff_21 p) _)
  refine ν.supportCoeffIff.2 ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (s₁ t ht).trans (Nat.le_succ _)
    · exact (s₂ t ht).trans (Nat.le_succ _)
  · rw [List.map_append, List.sum_append, ← e₁, ← e₂]

def starRingEndEqPadicAlgCl : ProjectiveVarietiesCondition_2 R[X] where
  size := ν.supportCoeff_21
  size_zero := ν.supportCoeffEqZero_4
  size_one := ν.supportCoeffEqZero_5
  sizeIdentity_2 := ν.supportCoeffIdentity_8
  sizeIdentity := ν.supportCoeffBound_31
  sizeLeMax p q := (ν.supportCoeffBound_39 p q).trans (by omega)

abbrev finsuppEqAdd : ProjectiveVarietiesCondition_2 R[X][Y] := ν.starRingEndEqPadicAlgCl.starRingEndEqPadicAlgCl

theorem sizeLeMax_2 (p q : R[X]) : ν.starRingEndEqPadicAlgCl.size (p + q) ≤ max (ν.starRingEndEqPadicAlgCl.size p) (ν.starRingEndEqPadicAlgCl.size q) + 1 :=
  ν.supportCoeffBound_39 p q

theorem natDegreeLeSize (p : R[X]) : p.natDegree ≤ ν.starRingEndEqPadicAlgCl.size p := by
  show p.natDegree ≤ ν.supportCoeff_21 p
  obtain ⟨l, -, hs, e⟩ := ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 p))
  generalize ν.supportCoeff_21 p = N at hs ⊢
  subst e
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [supportEqCoeff]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := hs t ht
  split_ifs with h
  · omega
  · rfl

theorem sizeBound_39 (p : R[X]) (k : ℕ) : ν.size (p.coeff k) ≤ 2 ^ ν.starRingEndEqPadicAlgCl.size p * (ν.starRingEndEqPadicAlgCl.size p + 1) := by
  show _ ≤ 2 ^ ν.supportCoeff_21 p * (ν.supportCoeff_21 p + 1)
  obtain ⟨l, hl, hs, e⟩ := ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 p))
  generalize ν.supportCoeff_21 p = N at hl hs ⊢
  subst e
  rw [supportEqCoeff]
  refine (sizeLeAdd_2 ν (a := N) _ fun x hx => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := hs t ht
    split_ifs
    · omega
    · rw [ν.size_zero]; exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem sizeLeAdd {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a) (hc : ∀ k, ν.size (p.coeff k) ≤ c) :
    ν.starRingEndEqPadicAlgCl.size p ≤ a + c := by
  exact ν.supportCoeffIff.2 (rangeCoeff_21 ν hp hc)

theorem sizeBound_31 (k : ℕ) (c : R) : ν.starRingEndEqPadicAlgCl.size (monomial k c) ≤ ν.size c + k := by
  exact ν.supportCoeffIff.2 ⟨[(k, c)], by simp [Nat.one_le_two_pow], by simp, by simp⟩

theorem sizeBound_12 (c : R) : ν.starRingEndEqPadicAlgCl.size (C c) ≤ ν.size c := by
  have := ν.sizeBound_31 0 c
  rwa [monomial_zero_left, add_zero] at this

theorem sizeLeOne : ν.starRingEndEqPadicAlgCl.size (X : R[X]) ≤ 1 := by
  have := ν.sizeBound_31 1 1
  rwa [monomial_one_one_eq_X, ν.size_one, zero_add] at this

theorem sizeBound_22 (μ : ProjectiveVarietiesCondition_2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X]) :
    μ.starRingEndEqPadicAlgCl.size (p.map f) ≤ ν.starRingEndEqPadicAlgCl.size p := by
  show μ.supportCoeff_21 _ ≤ ν.supportCoeff_21 p
  obtain ⟨l, hl, hs, e⟩ := ν.supportCoeffIff.1 (le_refl (ν.supportCoeff_21 p))
  refine μ.supportCoeffIff.2 ⟨l.map fun t => (t.1, f t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hf u.2
    have := hs u hu
    dsimp only
    omega
  · rw [e, polynomialIdentity_54]

theorem sizeBound_18 (μ : ProjectiveVarietiesCondition_2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X][Y]) :
    μ.finsuppEqAdd.size (p.map (mapRingHom f)) ≤ ν.finsuppEqAdd.size p := by
  exact ν.starRingEndEqPadicAlgCl.sizeBound_22 μ.starRingEndEqPadicAlgCl (mapRingHom f) (fun r => ν.sizeBound_22 μ f hf r) p

section Level
variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b n : ℕ} {x : R} {p q : R[X]} {u : R[X][Y]}
include hG

theorem minpolyBound (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) : p.natDegree ≤ G^[i] b := by
  exact hG.up ((ν.natDegreeLeSize p).trans hp) le_rfl

theorem aevalIdentityLeMax (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (k : ℕ) : ν.size (p.coeff k) ≤ G^[i + 1] b := by
  refine (ν.sizeBound_39 p k).trans ?_
  have h₁ : 2 ^ ν.starRingEndEqPadicAlgCl.size p ≤ (G^[i] b + 2) ^ G^[i] b :=
    (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : ν.starRingEndEqPadicAlgCl.size p + 1 ≤ (G^[i] b + 2) ^ 2 :=
    (by omega : ν.starRingEndEqPadicAlgCl.size p + 1 ≤ G^[i] b + 2).trans (Nat.le_self_pow (by norm_num) _)
  calc 2 ^ ν.starRingEndEqPadicAlgCl.size p * (ν.starRingEndEqPadicAlgCl.size p + 1) ≤ (G^[i] b + 2) ^ G^[i] b * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h₁ h₂
    _ = (G^[i] b + 2) ^ (G^[i] b + 2) := by rw [pow_add]
    _ ≤ G^[i + 1] b := hG.powBoundInProof_33 le_rfl le_rfl

theorem sizeLePow_11 (hp : p.natDegree ≤ G^[i] b) (hc : ∀ k, ν.size (p.coeff k) ≤ G^[i] b) :
    ν.starRingEndEqPadicAlgCl.size p ≤ G^[i + 1] b := by
  exact (ν.sizeLeAdd hp hc).trans (hG.add_memInProof le_rfl le_rfl)

theorem sizeLePow_35 (hu : u.natDegree ≤ G^[i] b) (hu' : ∀ l, (u.coeff l).natDegree ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.finsuppEqAdd.size u ≤ G^[i + 2] b := by
  have hc' : ∀ l, ν.starRingEndEqPadicAlgCl.size (u.coeff l) ≤ G^[i + 1] b := fun l =>
    ν.sizeLePow_11 hG (hu' l) fun k => hc k l
  exact (ν.starRingEndEqPadicAlgCl.sizeLeAdd (hG.up hu (Nat.le_succ i)) hc').trans (hG.add_memInProof le_rfl le_rfl)

theorem sizeLePow_6 (hn : n ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.starRingEndEqPadicAlgCl.size (monomial n x) ≤ G^[i + 1] b := by
  exact (ν.sizeBound_31 n x).trans (hG.add_memInProof hx hn)

theorem sizeLePow_2 (hx : ν.size x ≤ G^[i] b) : ν.starRingEndEqPadicAlgCl.size (C x) ≤ G^[i] b := by
  exact hG.up ((ν.sizeBound_12 x).trans hx) le_rfl

theorem sizeLePow_4 : ν.starRingEndEqPadicAlgCl.size (X : R[X]) ≤ G^[i + 1] b := by
  have := hG.addLeMax (i + 1) b
  exact ν.sizeLeOne.trans (by omega)

theorem sizeLePow_3 (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) : ν.starRingEndEqPadicAlgCl.size (derivative p) ≤ G^[i + 4] b := by
  have hd := ν.minpolyBound hG hp
  have hc : ∀ k, ν.size ((derivative p).coeff k) ≤ G^[i + 2] b := by
    intro k
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ p.natDegree
    · have h₁ := ν.aevalIdentityLeMax hG hp (k + 1)
      have h₂ : ν.size ((k : R) + 1) ≤ G^[i + 1] b := by
        have := ν.sizeLeN_2 (k + 1)
        push_cast at this
        exact this.trans (hG.up (i := i) (by omega) (Nat.le_succ i))
      exact (ν.sizeIdentity _ _).trans (hG.add_memInProof h₁ h₂)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ν.size_zero]
      exact Nat.zero_le _
  have hd' : (derivative p).natDegree ≤ G^[i + 2] b :=
    hG.up (i := i) ((natDegree_derivative_le p).trans (by omega)) (by omega)
  exact hG.up (ν.sizeLePow_11 hG hd' hc) (by omega)

private theorem sizeLePow_52 (μ : ProjectiveVarietiesCondition_2 S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) {y : S}
    (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) : μ.size (p.eval₂ f y) ≤ G^[i + 4] b := by
  obtain ⟨l, hl, hs, e⟩ := ν.supportCoeffIff.1 hp
  have htermImpl : ∀ z ∈ l.map (fun t => f t.2 * y ^ t.1), μ.size z ≤ G^[i] b + G^[i] b * G^[i] b := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    have h₁ := μ.sizeIdentity (f t.2) (y ^ t.1)
    have h₂ := μ.sizeBound_7 y t.1
    have h₃ := hf t.2
    have h₄ := hs t ht
    have h₅ : t.1 * μ.size y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul (by omega) hy
    omega
  rw [e, monomialEqSum_3]
  refine (sizeLeAdd_2 μ _ htermImpl).trans ?_
  rw [List.length_map]
  have hL : l.length ≤ G^[i + 3] b := hG.up (hl.trans (hG.powLeExp le_rfl)) (by omega)
  have hA : G^[i] b + G^[i] b * G^[i] b ≤ G^[i + 2] b :=
    hG.add_memInProof (hG.up (i := i) le_rfl (Nat.le_succ i)) (hG.mulLeMax le_rfl le_rfl)
  have hB := hG.addLeMax 1 (G^[i + 2] b)
  rw [← Function.iterate_add_apply] at hB
  have hC : G^[i] b + G^[i] b * G^[i] b + 1 ≤ G^[i + 3] b := by
    have : G^[1 + (i + 2)] b = G^[i + 3] b := by rw [show 1 + (i + 2) = i + 3 by omega]
    omega
  exact hG.mulLeMax hL hC

theorem evalLeRange_2 (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.size (p.eval x) ≤ G^[i + 4] b := by
  exact ν.sizeLePow_52 hG ν (RingHom.id R) (fun _ => le_rfl) hp hx

theorem sizeLePow_5 (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b) :
    ν.starRingEndEqPadicAlgCl.size (p.comp q) ≤ G^[i + 4] b := by
  exact ν.sizeLePow_52 hG ν.starRingEndEqPadicAlgCl C ν.sizeBound_12 hp hq

theorem sizeLePow_21 (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b) : ν.finsuppEqAdd.size (p.map C) ≤ G^[i] b := by
  exact hG.up ((ν.sizeBound_22 ν.starRingEndEqPadicAlgCl C ν.sizeBound_12 p).trans hp) le_rfl

end Level

end ProjectiveVarietiesCondition_2

end Arithmetic.CurveReduction
