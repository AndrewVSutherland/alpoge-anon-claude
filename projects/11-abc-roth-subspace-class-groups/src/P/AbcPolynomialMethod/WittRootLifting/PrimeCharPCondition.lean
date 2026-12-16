import P.AbcPolynomialMethod.WittRootLifting.WittVector
import P.AbcPolynomialMethod.WittRootLifting.WittVectorTeichmullerCoeffPos

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial ExplicitBounds.WittVectorSubfieldCarrier

def natDegreeMvPolynomial (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * natDegreeMvPolynomial G c j

theorem monotoneInProof_14 (G c : ℕ) : Monotone (natDegreeMvPolynomial G c) :=
  monotone_nat_of_le_succ fun j => by simp only [natDegreeMvPolynomial]; nlinarith

def PrimeCharPCondition_203 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, CoeffSubmoduleCondition_2 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p u) → CoeffSubmoduleCondition_2 p K n x c' θ

theorem huSubsingletonOrNontrivial_2 (G c n : ℕ) : PrimeCharPCondition_203 G c n (natDegreeMvPolynomial G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ natDegreeMvPolynomial G c j := by
    exact_mod_cast monotoneInProof_14 G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (mvPowerSeries_5 θ j).coeff i = θ.coeff i := by simp [mvPowerSeries_5, h]
  have hgeImpl {i j : ℕ} (h : j ≤ i) : (mvPowerSeries_5 θ j).coeff i = 0 := by
    simp [mvPowerSeries_5, Nat.not_lt.2 h]
  have key (j : ℕ) : CoeffSubmoduleCondition_2 p K n x (natDegreeMvPolynomial G c j) (mvPowerSeries_5 θ (j + 1)) := by
    induction j with
    | zero =>
      have h : mvPowerSeries_5 θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [mvPowerSeries_5, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact monotoneInProof_3 p K n x
          (by gcongr; exact_mod_cast monotoneInProof_14 G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have hidImpl := evalIdentity_46 (j := j + 1) g θ (by omega)
        rw [oneLeExpExp, WittVector.zero_coeff] at hidImpl
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have naturalInProof_59 : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (mvPowerSeries_5 θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * hidImpl.symm - θ.coeff (j + 1) * hD
        have hunImpl := powMemMul (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at hunImpl
        have logHeightLeFinrank := CoeffSubmoduleCondition_2.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [naturalInProof_59]
        refine Submodule.neg_mem _ (monotoneInProof_3 p K n x ?_ (mulMemAdd hunImpl logHeightLeFinrank))
        calc _ = ((c + (G + 1) * natDegreeMvPolynomial G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [natDegreeMvPolynomial]; omega
      · rw [hgeImpl (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem explicitBounds_83 : PrimeCharPCondition_183 :=
  fun G c n => ⟨natDegreeMvPolynomial G c n, huSubsingletonOrNontrivial_2 G c n⟩

end ExplicitBounds.elimIdentity_128
