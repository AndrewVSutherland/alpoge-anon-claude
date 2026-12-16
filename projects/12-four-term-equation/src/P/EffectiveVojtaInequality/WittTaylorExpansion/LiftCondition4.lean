module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.NatDegreeMvPolynomial

@[expose] public section

namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.UniformlyEncardCondition Polynomial

private theorem subsingletonOrNontrivial_6 (N c n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
    (θ : WittVector p S) (u : S) (hN : g.natDegree ≤ N) (hg : ∀ k, OfEquivEquivCondition p K n x c (g.coeff k))
    (oneLeExpExp : g.eval θ = 0) (hu : u * ((derivative g).eval θ).coeff 0 = 1)
    (hθ : OfEquivEquivCondition p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : OfEquivEquivCondition p K n x c (WittVector.teichmuller p u)) :
    OfEquivEquivCondition p K n x (natDegreeMvPolynomial N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := monotoneWittVector p K n η S x
  have hByIdentity_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCondition p K n x a z →
      OfEquivEquivCondition p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have hWittVectorIdentity_9 : ∀ a : ℕ, OfEquivEquivCondition p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hWittVector_4 : ∀ {a : ℕ} {z : WittVector p S}, OfEquivEquivCondition p K n x a z → ∀ m : ℕ,
      OfEquivEquivCondition p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih =>
      rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have classDefReducibilityInProof : ∀ {a : ℝ} {y : S}, y ∈ submoduleInProof_17 p K n x a → ∀ m : ℕ,
      y ^ m ∈ submoduleInProof_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, OfEquivEquivCondition p K n x C (f k)) → OfEquivEquivCondition p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCondition p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1)
      (hWittVectorIdentity_9 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submoduleInProof_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    convert classDefReducibilityInProof h1 (p ^ j) using 2
    push_cast; ring
  have main : ∀ j < n,
      θ.coeff j ∈ submoduleInProof_17 p K n x (natDegreeMvPolynomial N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rwa [WittVector.teichmuller_coeff_zero] at h1
    | succ i =>
      have hIcoMembership : OfEquivEquivCondition p K n x (natDegreeMvPolynomial N c i) (mvPowerSeries_5 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, hli, ↓reduceIte]
          exact mono (by gcongr; exact_mod_cast monotoneInProof_14 N c (show l ≤ i by omega))
            (ih l hli hl)
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, hli, ↓reduceIte]
          exact Submodule.zero_mem _
      have logHeightLeFinrank : OfEquivEquivCondition p K n x (c + N * natDegreeMvPolynomial N c i : ℕ) (g.eval (mvPowerSeries_5 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine hWittVectorMembership _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hByIdentity_45 (by gcongr) (mulI _ _ _ _ (hg k) (hWittVector_4 hIcoMembership k))
      have hidImpl := evalIdentity_46 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidImpl
      simp only [WittVector.zero_coeff] at hidImpl
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have naturalInProof_59 : θ.coeff (i + 1) =
          -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidImpl.symm - θ.coeff (i + 1) * hD
      rw [naturalInProof_59]
      refine Submodule.neg_mem _ (mono ?_ (hMulEqSubmatrix _ _ _ _ (hu0 (i + 1) hj) (logHeightLeFinrank (i + 1) hj)))
      have hb : c + (c + N * natDegreeMvPolynomial N c i) ≤ natDegreeMvPolynomial N c (i + 1) := by
        change _ ≤ 2 * c + (N + 1) * natDegreeMvPolynomial N c i
        nlinarith [Nat.zero_le (natDegreeMvPolynomial N c i)]
      calc _ = ((c + (c + N * natDegreeMvPolynomial N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast monotoneInProof_14 N c hj.le) (main j hj)

private theorem powBoundInProof_1572 (N c : ℕ) : ∀ j, natDegreeMvPolynomial N c j ≤ (N + 3) ^ j * c
  | 0 => by simp [natDegreeMvPolynomial]
  | j + 1 => by
    have ih := powBoundInProof_1572 N c j
    have h1 : 1 ≤ (N + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    change 2 * c + (N + 1) * natDegreeMvPolynomial N c j ≤ _
    rw [pow_succ]
    nlinarith [Nat.zero_le c, Nat.zero_le ((N + 1) * natDegreeMvPolynomial N c j)]

private theorem leTransMonotoneLe (N c n : ℕ) :
    natDegreeMvPolynomial N c n ≤ (N + c + n + 2) ^ (N + c + n + 2) := by
  refine (powBoundInProof_1572 N c n).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc (N + 3) ^ n * c ≤ (N + c + n + 2) ^ n * (N + c + n + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by omega)
    _ = (N + c + n + 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem liftCondition_30 : LiftCondition_78 := by
  rintro G G' ⟨⟨-, hG⟩, hJImpl⟩ N c n
  have hidImpl : id ≤ G := fun b =>
    (by omega : b ≤ b + 2).trans ((Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG b))
  refine ⟨natDegreeMvPolynomial N c n, ?_, fun p _ K _ _ η S _ _ x g θ u =>
    subsingletonOrNontrivial_6 N c n p K η S x g θ u⟩
  set b := N + c + n
  have h1 : 1 ≤ G^[99] b :=
    (Nat.one_le_pow _ _ (by omega)).trans ((hG b).trans
      (Function.monotone_iterate_of_id_le hidImpl (by omega : 1 ≤ 99) b))
  calc natDegreeMvPolynomial N c n ≤ G b := (leTransMonotoneLe N c n).trans (hG b)
    _ = G^[1] b := rfl
    _ ≤ jump G b := Function.monotone_iterate_of_id_le hidImpl h1 b
    _ = jump^[1] G b := rfl
    _ ≤ G' b := hJImpl b

end Arithmetic.V.EffectiveForm.ModelProximityRelations
