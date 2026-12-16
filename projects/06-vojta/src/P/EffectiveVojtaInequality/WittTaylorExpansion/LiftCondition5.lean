module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.NatDegreeMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial Arithmetic.V.UniformlyEncardCondition

namespace LiftCondition_78

theorem subsingletonOrNontrivial_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S) (N c n : ℕ)
    (hN : g.natDegree ≤ N) (hg : ∀ k, OfEquivEquivCondition p K n x c (g.coeff k)) (oneLeExpExp : g.eval θ = 0)
    (hu : u * ((derivative g).eval θ).coeff 0 = 1) (hθ : OfEquivEquivCondition p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : OfEquivEquivCondition p K n x c (WittVector.teichmuller p u)) : OfEquivEquivCondition p K n x (natDegreeMvPolynomial N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := monotoneWittVector p K n η S x
  have hByIdentity_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCondition p K n x a z → OfEquivEquivCondition p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have hWittVectorIdentity_9 : ∀ a : ℕ, OfEquivEquivCondition p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hWittVector_4 : ∀ {a : ℕ} {z : WittVector p S}, OfEquivEquivCondition p K n x a z → ∀ m : ℕ,
      OfEquivEquivCondition p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have classDefReducibilityInProof : ∀ {a : ℝ} {y : S}, y ∈ submoduleInProof_17 p K n x a → ∀ m : ℕ, y ^ m ∈ submoduleInProof_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, OfEquivEquivCondition p K n x C (f k)) →
      OfEquivEquivCondition p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCondition p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1) (hWittVectorIdentity_9 C) hf
  have hSubmoduleEqBy_46 : ∀ j < n, u ^ p ^ j ∈ submoduleInProof_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := classDefReducibilityInProof h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submoduleInProof_17 p K n x (natDegreeMvPolynomial N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show natDegreeMvPolynomial N c 0 = c from rfl]
      exact h1
    | succ i =>
      have hlowImpl : OfEquivEquivCondition p K n x (natDegreeMvPolynomial N c i) (mvPowerSeries_5 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, hli, ite_true]
          exact mono (by gcongr; exact_mod_cast monotoneInProof_14 N c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, hli, ite_false]
          exact Submodule.zero_mem _
      have hvalImpl : OfEquivEquivCondition p K n x (c + N * natDegreeMvPolynomial N c i : ℕ) (g.eval (mvPowerSeries_5 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine hWittVectorMembership _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hByIdentity_45 (by gcongr) (mulI _ _ _ _ (hg k) (hWittVector_4 hlowImpl k))
      have hCutEqMin := evalIdentity_46 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hCutEqMin
      simp only [WittVector.zero_coeff] at hCutEqMin
      have hunit : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hcomp : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hCutEqMin.symm - θ.coeff (i + 1) * hunit
      rw [hcomp]
      refine Submodule.neg_mem _ ?_
      have hprodImpl := hMulEqSubmatrix _ _ _ _ (hSubmoduleEqBy_46 (i + 1) hj) (hvalImpl (i + 1) hj)
      refine mono ?_ hprodImpl
      have hb : c + (c + N * natDegreeMvPolynomial N c i) ≤ natDegreeMvPolynomial N c (i + 1) := by
        show _ ≤ 2 * c + (N + 1) * natDegreeMvPolynomial N c i
        nlinarith [Nat.zero_le (natDegreeMvPolynomial N c i)]
      calc _ = ((c + (c + N * natDegreeMvPolynomial N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast monotoneInProof_14 N c hj.le) (main j hj)

theorem addLePow_171 (N c j : ℕ) : natDegreeMvPolynomial N c j + c ≤ 2 * (N + c + 3) ^ (j + 1) := by
  induction j with
  | zero => show c + c ≤ 2 * (N + c + 3) ^ (0 + 1); rw [zero_add, pow_one]; omega
  | succ j ih =>
    show 2 * c + (N + 1) * natDegreeMvPolynomial N c j + c ≤ 2 * (N + c + 3) ^ (j + 1 + 1)
    rw [pow_succ]
    nlinarith [Nat.zero_le (natDegreeMvPolynomial N c j)]

theorem leTransMonotoneLe {G : ℕ → ℕ} (hG : ValuationCondition G) (N c n : ℕ) : natDegreeMvPolynomial N c n ≤ G (N + c + n + 1) := by
  have h1 := addLePow_171 N c n
  have hbase : N + c + 3 ≤ N + c + n + 1 + 2 := by omega
  have h2 : (N + c + 3) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (n + 1) := Nat.pow_le_pow_left hbase _
  have h3 : 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (N + c + n + 1 + 2) := by
    calc 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) * (N + c + n + 1 + 2) ^ (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (N + c + n + 1 + 2) ^ (n + 2) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := hG.2 (N + c + n + 1)
  omega

theorem bStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem monotoneGtPow {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact (bStrictBound hG _).le

theorem xLeJump {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : G (b + 1) ≤ jump G b := by
  have hk : ∀ k, b + k ≤ G^[k] b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; have := bStrictBound hG (G^[k] b); omega
  have h2 : G (b + 1) ≤ G^[2] b := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (bStrictBound hG b)
  exact h2.trans (monotoneGtPow hG b (by have := hk 99; omega))

end LiftCondition_78

open LiftCondition_78 in
theorem liftCondition_30 : LiftCondition_78 := by
  intro G G' hJImpl N c n
  refine ⟨natDegreeMvPolynomial N c n, ?_, ?_⟩
  · calc natDegreeMvPolynomial N c n ≤ G (N + c + n + 1) := leTransMonotoneLe hJImpl.1 N c n
      _ ≤ jump G (N + c + n) := xLeJump hJImpl.1 _
      _ ≤ G' (N + c + n) := by simpa using hJImpl.2 (N + c + n)
  · intro p _ K _ _ η S _ _ x g θ u hN hg oneLeExpExp hu hθ hu'
    exact subsingletonOrNontrivial_6 p K η S x g θ u N c n hN hg oneLeExpExp hu hθ hu'

end Arithmetic.V.EffectiveForm.ModelProximityRelations
