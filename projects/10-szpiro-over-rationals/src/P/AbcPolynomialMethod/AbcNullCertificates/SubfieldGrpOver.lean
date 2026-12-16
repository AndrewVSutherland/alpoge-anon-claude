import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n}

theorem submoduleDepBound_4 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    submoduleDep p (fun _ : ι => n) K ω a ≤ submoduleDep p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact depIffSupport.2 fun x hx => (depIffSupport.1 hQ x hx).trans h

theorem mulLeAdd_48 {ω : ι → ℝ} {a b : ℝ} :
    submoduleDep p (fun _ : ι => n) K ω a * submoduleDep p (fun _ : ι => n) K ω b ≤ submoduleDep p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulMemDep hQ hR

theorem mulBoundInProof_241 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem xMemArithmetic_3 {j : ℕ} {x : idealMvPowerSeries K fun _ : ι => n} (h1 : x ∈ submoduleDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ submoduleDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      submoduleDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem arithmeticMembership {d kkImpl : ℕ} (F : ℕ → idealMvPowerSeries K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkImpl ≤ k)
    (h0 : F 0 ∈ (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔
      Submodule.span K {F j}) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ))
    (hdegImpl : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ submoduleDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkImpl : (kkImpl : ℝ) ≤ k := by exact_mod_cast (by omega : kkImpl ≤ k)
  have h2 : (kkImpl : ℝ) + kkImpl ≤ k := by exact_mod_cast (by omega : kkImpl + kkImpl ≤ k)
  have hD : submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤ submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) := submoduleDepBound_4 hkkImpl
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Impl, hd2Impl⟩ := hdegImpl (j + 1) (by omega) hjd
      refine xMemArithmetic_3 hd1Impl hd2Impl fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : submoduleInProof_15 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) *
                  submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) := mulBoundInProof_241 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) * (submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) *
                  submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := mulBoundInProof_241 (sup_le hC hB) (mulLeAdd_48.trans (submoduleDepBound_4 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundInProof_241 hs1 hD
      have hallImpl : (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Submodule.span K {F j}) *
          submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundInProof_241 hA hD) (mulBoundInProof_241 hB hD)) hF
      exact hallImpl (hs j (by omega) f)
  exact key d hd le_rfl
end

theorem subfieldGrpOver : PrimeSubfieldCondition_28 := by
  intro p _ d r m k kkImpl τ γ g F hd hk h0 hs hdegImpl
  exact arithmeticMembership (rr := aevalAevalIdentity_8 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X (mvPolynomialIffValuation r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) hdegImpl

end Arithmetic.A
