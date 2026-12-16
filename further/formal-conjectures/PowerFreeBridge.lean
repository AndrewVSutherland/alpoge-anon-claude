import Mathlib

/-!
# Bridge: the further theorem `PowerFreeValuesDyadic.Statement` implies three Formal Conjectures statements of
# Erdős Problem 978 (power-free values of polynomials)

* `FC.Powerfree`: copy of `Powerfree` from FormalConjecturesForMathlib/Algebra/Powerfree.lean.
* `FC.Erdos978`: copies of the statements of `Erdos978.erdos_978.parts.ii` (`parts_ii_statement`),
  `Erdos978.erdos_978.variants.sub_two` (`sub_two_statement`) and `Erdos978.erdos_978.parts.iii`
  (`parts_iii_statement`) from FormalConjectures/ErdosProblems/978.lean, each sorry'd theorem turned
  into a `def … : Prop` (named hypotheses of `sub_two` turned into `→`). Formal Conjectures commit dafc97c4.
  Adjustment: in `FC.Erdos978` the name `Powerfree` resolves to the copy `FC.Powerfree`; no other change.
* `PowerFreeValuesDyadic`: the standalone statement of
  `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_powerFreeValue_Ioc_two_mul` (project 05), copied
  from further/statements/PowerFreeValuesDyadic.lean (the copy carries the file's sha256).

All three Formal Conjectures statements are marked `research solved` there. The bridge: an irreducible `f ∈ ℤ[X]` of
positive degree is primitive, hence irreducible and so separable over `ℚ`; with `H` the largest absolute
value of a coefficient and the local hypothesis of the Formal Conjectures statement, the statement gives
for every large `N` an `m ∈ (N, 2N]` with `f(m)` nonzero and free of `k`-th powers of primes, which is
`Powerfree k (f m)`; so the set is unbounded.
-/

namespace FC

section Monoid
variable {M : Type*} [Monoid M]

def Powerfree (k : ℕ) (m : M) : Prop :=
  ∀ ⦃x : M⦄, x ^ k ∣ m → IsUnit x

end Monoid

namespace Erdos978

open Polynomial Set

/-- If $k>3$ (and $k \neq 2^l$), and for all primes $p$ there exists $n$ such that $p^{k-2}\nmid f(n)$,
then are there infinitely many $n$ for which $f(n)$ is $(k-2)$-power-free? -/
def parts_ii_statement : Prop :=
    ∀ {f : ℤ[X]}, Irreducible f → f.natDegree > 3 →
    (¬ ∃ l : ℕ, f.natDegree = 2 ^ l) → 0 < f.leadingCoeff →
    (∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ (f.natDegree - 2) ∣ f.eval (n : ℤ)) →
    {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite

/-- If the degree `k` of `f` is larger than or equal to `9`, and `f n` has no fixed `(k - 2)`-th
power divisors other than `1`, then the set of `n` such that `f n` is `(k - 2)`-th power free has
infinitely many elements. This result is proved in [Br11]. -/
def sub_two_statement : Prop :=
    ∀ {f : ℤ[X]}, Irreducible f → 9 ≤ f.natDegree →
    (∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ (f.natDegree - 2) ∣ f.eval (n : ℤ)) →
    {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite

/-- Does `n ^ 4 + 2` represent infinitely many squarefree numbers? -/
def parts_iii_statement : Prop := {n : ℕ | Squarefree (n ^ 4 + 2)}.Infinite

end Erdos978

end FC

section StatementCopy

-- Copy of further/statements/PowerFreeValuesDyadic.lean of the repository (sha256 3cb34dfe951de2fee8e0c34e20cc37b9b22ada6a8e9c2857c84b5d742c65b83f), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Power-free values in dyadic intervals, with an explicit threshold. Let `f ∈ ℤ[X]` be separable over `ℚ`,
with all coefficients of absolute value at most `H`, let `k ≥ 2`, and suppose that for every prime `p` some
integer `m` has `p ^ k ∤ f(m)`. Then for every `N ≥ N₀(deg f, H, k)` there is an integer `m ∈ (N, 2N]` with
`f(m)` nonzero and `k`-free; `N₀ = powerFreeDyadicThreshold arithmeticInProof_131` is an explicit tower-type bound.
Proved in the source as `Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.exists_powerFreeValue_Ioc_two_mul`
(project 05). -/

noncomputable section

namespace PowerFreeValuesDyadic

open Polynomial

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def abcStatementTower_4 (q t : ℕ) : ℕ := tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

def arithmeticExplicitInequalities_5 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

def explicitInequalities_11 : ℕ → ℕ → ℕ := arithmeticExplicitInequalities_5 abcStatementTower_4

def arithmeticInProof_131 (e H n : ℕ) : ℕ := (H + 2) ^ explicitInequalities_11 e n

def corollariesUpdateCondition_3 (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def corollariesUpdateCondition_17 (d H b : ℕ) : ℕ := corollariesUpdateCondition_3 d H + 18 * (d + 1) * (b + 1)

def corollariesUpdateCondition_8 (H : ℕ) : ℕ := 2 * H + 3

def corollariesUpdateCondition_34 (a : ℕ) : ℕ := 4 * (a + 1)

def corollariesUpdateCondition_30 (a b : ℕ) : ℕ := 12 * (corollariesUpdateCondition_34 a + 1) * (b + 1)

def corollariesUpdateCondition_12 (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def corollariesUpdateCondition_18 (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H) * 2 ^ (J * d) *
      K (J * d) (corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H)) 0 +
    corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H)

def corollariesUpdateCondition_32 (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (corollariesUpdateCondition_34 a * corollariesUpdateCondition_8 H + d * corollariesUpdateCondition_30 a b) + corollariesUpdateCondition_17 d H b

def corollariesUpdateCondition_7 (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  corollariesUpdateCondition_32 d H a b ^ (a + 1) + corollariesUpdateCondition_30 a b * corollariesUpdateCondition_8 H +
    9 * corollariesUpdateCondition_18 K d H (corollariesUpdateCondition_30 a b) * corollariesUpdateCondition_17 d H b ^ (4 * a + 5) + 1

def powerFreeShortIntervalThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  corollariesUpdateCondition_7 K d H a b + (3 * (b + 1) * 4 ^ (k * corollariesUpdateCondition_17 d H b)) ^ (a + 1)

def corollariesUpdateCondition_9 (d H : ℕ) : ℕ := corollariesUpdateCondition_3 d H + 2 * d + 2

def powerFreeDyadicThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  powerFreeShortIntervalThreshold K d H k 0 (4 * 4 ^ (k * corollariesUpdateCondition_9 d H))

def IsPowerFree (k : ℕ) (m : ℤ) : Prop := m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ m

def PowerFreeValueInDyadicBound (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ IsPowerFree k (f.eval m)

def Statement : Prop := PowerFreeValueInDyadicBound (powerFreeDyadicThreshold arithmeticInProof_131)

end PowerFreeValuesDyadic
end -- noncomputable section (left open at the end of the statement file)

end StatementCopy

namespace PowerFreeBridge

open Polynomial PowerFreeValuesDyadic

/-- `IsPowerFree k v` (nonzero, no `p ^ k` with `p` prime divides it) gives `Powerfree k v`. -/
theorem powerfree_of_isPowerFree {k : ℕ} (hk : 1 ≤ k) {v : ℤ} (h : IsPowerFree k v) :
    FC.Powerfree k v := by
  intro x hx
  by_contra hu
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega), zero_dvd_iff] at hx
    exact h.1 hx
  · have h1 : x.natAbs ≠ 1 := fun h1 => hu (Int.isUnit_iff_natAbs_eq.2 h1)
    have hp : (Nat.minFac x.natAbs).Prime := Nat.minFac_prime h1
    have hpx : ((Nat.minFac x.natAbs : ℕ) : ℤ) ∣ x := Int.ofNat_dvd_left.2 (Nat.minFac_dvd _)
    exact h.2 _ hp ((pow_dvd_pow_of_dvd hpx k).trans hx)

/-- A coefficient bound for any integer polynomial. -/
theorem exists_coeff_bound (f : ℤ[X]) : ∃ H : ℕ, ∀ i, |f.coeff i| ≤ (H : ℤ) := by
  refine ⟨f.support.sup fun i => (f.coeff i).natAbs, fun i => ?_⟩
  by_cases hi : i ∈ f.support
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi
  · rw [notMem_support_iff.1 hi]; simp

/-- Generic form: for any threshold function, `PowerFreeValueInDyadicBound` makes the set of `n` with
`f(n)` `k`-power-free infinite, for separable `f` with the local condition. -/
theorem infinite_of_dyadicBound {N₀ : ℕ → ℕ → ℕ → ℕ} (hB : PowerFreeValueInDyadicBound N₀)
    {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k)
    (hloc : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ k ∣ f.eval (n : ℤ)) :
    {n : ℕ | FC.Powerfree k (f.eval (n : ℤ))}.Infinite := by
  obtain ⟨H, hH⟩ := exists_coeff_bound f
  have hloc' : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m := fun p hp => by
    obtain ⟨n, hn⟩ := hloc p hp
    exact ⟨n, hn⟩
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨m, hm1, hm2, hm⟩ := hB f hf H hH k hk hloc' (max a (N₀ f.natDegree H k)) (le_max_right _ _)
  have hm0 : 0 ≤ m := le_trans (Int.natCast_nonneg _) hm1.le
  refine ⟨m.toNat, ?_, ?_⟩
  · show FC.Powerfree k (f.eval ((m.toNat : ℕ) : ℤ))
    rw [Int.toNat_of_nonneg hm0]
    exact powerfree_of_isPowerFree (by omega) hm
  · have : ((max a (N₀ f.natDegree H k) : ℕ) : ℤ) < m := hm1
    have : (a : ℤ) < m := lt_of_le_of_lt (by exact_mod_cast le_max_left _ _) this
    omega

/-- An irreducible integer polynomial of positive degree is separable over `ℚ`. -/
theorem separable_of_irreducible {f : ℤ[X]} (hi : Irreducible f) (hd : f.natDegree ≠ 0) :
    (f.map (Int.castRingHom ℚ)).Separable :=
  ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hi.isPrimitive hd)).1 hi).separable

/-- The statement implies `erdos_978.parts.ii`. -/
theorem fc_erdos_978_parts_ii_of_alpoge (h : PowerFreeValuesDyadic.Statement) :
    FC.Erdos978.parts_ii_statement := by
  intro f hi hd _ _ hloc
  exact infinite_of_dyadicBound h (separable_of_irreducible hi (by omega)) (by omega) hloc

/-- The statement implies `erdos_978.variants.sub_two`. -/
theorem fc_erdos_978_sub_two_of_alpoge (h : PowerFreeValuesDyadic.Statement) :
    FC.Erdos978.sub_two_statement := by
  intro f hi hd hloc
  exact infinite_of_dyadicBound h (separable_of_irreducible hi (by omega)) (by omega) hloc

/-- The statement implies `erdos_978.parts.iii` (`n ^ 4 + 2` is squarefree infinitely often). -/
theorem fc_erdos_978_parts_iii_of_alpoge (h : PowerFreeValuesDyadic.Statement) :
    FC.Erdos978.parts_iii_statement := by
  set f : ℤ[X] := X ^ 4 + C 2 with hf
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    -- `X ^ 4 + 2` and its derivative `4 X ^ 3` are coprime: `(1/2)(X^4 + 2) - (X/8)(4 X^3) = 1`
    rw [hf]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, map_C]
    refine ⟨C (1 / 2), -(C (1 / 8) * X), ?_⟩
    rw [derivative_add, derivative_X_pow, derivative_C, add_zero]
    have h1 : C (1 / 2 : ℚ) * C ((Int.castRingHom ℚ) 2) = 1 := by rw [← C_mul]; norm_num
    have h2 : C (1 / 8 : ℚ) * C ((4 : ℕ) : ℚ) = C (1 / 2) := by rw [← C_mul]; norm_num
    linear_combination (-(X ^ 4 : ℚ[X])) * h2 + h1
  have hloc : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
    intro p hp
    refine ⟨0, fun hdvd => ?_⟩
    simp [hf] at hdvd
    have h2 : ((p : ℤ) ^ 2) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  have := infinite_of_dyadicBound h hsep le_rfl hloc
  refine this.mono fun n hn => ?_
  have hn' : FC.Powerfree 2 ((n : ℤ) ^ 4 + 2) := by simpa [hf] using hn
  have hsq : Squarefree ((n : ℤ) ^ 4 + 2) := fun x hx => hn' (by rw [sq]; exact hx)
  have : ((n ^ 4 + 2 : ℕ) : ℤ) = (n : ℤ) ^ 4 + 2 := by push_cast; ring
  rw [← this, Int.squarefree_natCast] at hsq
  exact hsq

end PowerFreeBridge

#print axioms PowerFreeBridge.fc_erdos_978_parts_ii_of_alpoge
#print axioms PowerFreeBridge.fc_erdos_978_sub_two_of_alpoge
#print axioms PowerFreeBridge.fc_erdos_978_parts_iii_of_alpoge
