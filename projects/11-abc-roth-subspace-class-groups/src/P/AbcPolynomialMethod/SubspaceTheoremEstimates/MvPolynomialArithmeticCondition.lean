import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.NumberFieldHouses.IdealNormBounds.CardCondition

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def MvPolynomialArithmeticCondition_5 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, Arithmetic.intLogHeight (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, Arithmetic.CharZeroCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, Arithmetic.CharZeroCondition k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        Arithmetic.intLogHeight (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (Arithmetic.intLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → Arithmetic.intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ Arithmetic.null p (ResidueGeometry.PrimeFieldClosure p) n k
          (fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F = 0

theorem arithmeticBound_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) (j : ℕ) :
    Arithmetic.null p K n k r τ γ U j ≤
      Arithmetic.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, submoduleDep p (fun _ : ν => n) K 1 k ≤ submoduleDep p (fun _ : ν => n) K 1 k' :=
    fun h => depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      submoduleDep p (fun _ : ι => n) K τ x ≤ submoduleDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupport.2 fun a ha => ?_
    have e : asIdealEqP p (fun l => τ l / c) a = asIdealEqP p τ a / c := by
      simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupport.1 h a ha) hc.le
  have base : Arithmetic.submoduleInProof_15 p K n k r ≤ Arithmetic.submoduleInProof_15 p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem castNonnegOneLeCast {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : Arithmetic.IntegerPrimeVanishingCriterion ι κ φ n s (4 * k ^ 2) J₀ Q) :
    MvPolynomialArithmeticCondition_5 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M hJImpl hz hρ hu hM hMJ
  have hc : (0 : ℝ) < 4 * k := by positivity
  have J0Impl : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJImpl
  have hkkImpl : k ≤ 4 * k ^ 2 := by nlinarith
  have hJJ : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have castNonnegDivNonneg {F : MvPolynomial ι ℤ} (hF : Arithmetic.CharZeroCondition k Q J F) : Arithmetic.CharZeroCondition (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans hkkImpl, fun a => (hF.2 a).trans hJJ⟩
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (hJImpl.trans hJJ)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨castNonnegDivNonneg (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨castNonnegDivNonneg (h₁ f).1, (h₁ f).2.1.trans hkkImpl, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (Arithmetic.intLogHeight (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (Arithmetic.intLogHeight (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (hMJ.trans (mul_le_mul (Nat.cast_le.2 hkkImpl) hJJ J0Impl (Nat.cast_nonneg _)))
  exact ⟨p, hp, hPDvdM, hkkImpl.trans_lt hkp,
    fun F hF' => hF F (arithmeticBound_6 p _ n hkkImpl hc _ τ γ _ s hF')⟩

end ExplicitBounds.SharpInequalityReduction
