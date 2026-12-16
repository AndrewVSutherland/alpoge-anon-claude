import P.AbcPolynomialMethod.WittCoordinatePolynomials.JacPar2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.NumberFieldAbc.HasseDerivatives.NatDegreeMvPolynomial

section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.SizedImpl
open Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.UniformlyEncardCondition

def PrimeCharPCondition_157 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, OfEquivEquivCondition p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    OfEquivEquivCondition p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        OfEquivEquivCondition p K n x c (WittVector.teichmuller p u) →
    OfEquivEquivCondition p K n x c' θ

theorem huSubsingletonOrNontrivial (hs : PrimeCharPCondition_2) (G c n : ℕ) : PrimeCharPCondition_157 G c n (natDegreeMvPolynomial G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := hs p K n η S x
  have hByIdentity_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCondition p K n x a z →
      OfEquivEquivCondition p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have hWittVectorIdentity_9 : ∀ a : ℕ, OfEquivEquivCondition p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hWittVector_4 : ∀ {a : ℕ} {z : WittVector p S}, OfEquivEquivCondition p K n x a z → ∀ m : ℕ,
      OfEquivEquivCondition p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have classDefReducibilityInProof : ∀ {a : ℝ} {y : S}, y ∈ submoduleInProof_17 p K n x a → ∀ m : ℕ,
      y ^ m ∈ submoduleInProof_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, OfEquivEquivCondition p K n x C (f k)) →
      OfEquivEquivCondition p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCondition p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1)
        (hWittVectorIdentity_9 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submoduleInProof_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := classDefReducibilityInProof h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submoduleInProof_17 p K n x
      (natDegreeMvPolynomial G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show natDegreeMvPolynomial G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hIcoMembership : OfEquivEquivCondition p K n x (natDegreeMvPolynomial G c i) (mvPowerSeries_5 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast monotoneInProof_14 G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have logHeightLeFinrank : OfEquivEquivCondition p K n x (c + G * natDegreeMvPolynomial G c i : ℕ) (g.eval (mvPowerSeries_5 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hWittVectorMembership _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hByIdentity_45 (by gcongr) (mulI _ _ _ _ (hg k) (hWittVector_4 hIcoMembership k))
      have hidImpl := evalIdentity_46 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidImpl
      simp only [WittVector.zero_coeff] at hidImpl
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have naturalInProof_59 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidImpl.symm - θ.coeff (i + 1) * hD
      rw [naturalInProof_59]
      refine Submodule.neg_mem _ ?_
      have hm := hMulEqSubmatrix _ _ _ _ (hu0 (i + 1) hj) (logHeightLeFinrank (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * natDegreeMvPolynomial G c i) ≤ natDegreeMvPolynomial G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * natDegreeMvPolynomial G c i
        nlinarith [Nat.zero_le (natDegreeMvPolynomial G c i)]
      calc _ = ((c + (c + G * natDegreeMvPolynomial G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast monotoneInProof_14 G c hj.le) (main j hj)

end Arithmetic.WittVectorMethod.Loc.SizedImpl
