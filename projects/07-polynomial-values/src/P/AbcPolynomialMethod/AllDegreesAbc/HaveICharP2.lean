import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section generic
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem qMemDep {Q : idealMvPowerSeries K dep} {γ γ' : ℝ} (h : Q ∈ submoduleDep p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ submoduleDep p dep K 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

private theorem depMembership_8 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  simpa using powMemDep (p := p) (ω := 1) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0

private theorem depEqPow_2 {S T C V : idealMvPowerSeries K dep} (hS : S ∈ submoduleDep p dep K 1 1) (hT : T ∈ submoduleDep p dep K 1 1)
    (hC : C ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : idealMvPowerSeries K dep, α ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ submoduleDep p dep K 1 2 := qMemDep (mulMemDep hS hT) (by norm_num)
  have hCV : C * V ∈ submoduleDep p dep K 1 2 := qMemDep (mulMemDep hC hV) (by norm_num)
  have hx : S * T + C * V ∈ submoduleDep p dep K 1 2 := Submodule.add_mem _ hST hCV
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, qMemDep (powMemDep hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        qMemDep (powMemDep hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G hQuot =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hOneBound_49, e₂⟩ := hQuot
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (qMemDep (mulMemDep hS hα₁) ?_) (qMemDep (mulMemDep hCV hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (qMemDep (mulMemDep hST hβ₁) ?_) (qMemDep (mulMemDep hC hOneBound_49) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem submoduleDepEqAdd {B : idealMvPowerSeries K dep} (hB : B ∈ submoduleDep p dep K 1 2) (N : ℕ) :
    ∃ γ : idealMvPowerSeries K dep, γ ∈ submoduleDep p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ submoduleDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep depMembership_8 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (qMemDep hγ (by push_cast; linarith))
      (qMemDep (powMemDep h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem submoduleDepEqPow {S T C V B : idealMvPowerSeries K dep} (hS : S ∈ submoduleDep p dep K 1 1) (hT : T ∈ submoduleDep p dep K 1 1)
    (hC : C ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : idealMvPowerSeries K dep, α ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ submoduleDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep (mulMemDep hS hT) (by norm_num)) (qMemDep (mulMemDep hC hV) (by norm_num))
  have hB' : B ∈ submoduleDep p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (qMemDep depMembership_8 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := depEqPow_2 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := submoduleDepEqAdd hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (qMemDep hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem depMemSubmoduleDep_20 (v : elimInr dep) (k : ℕ) (hk : (k : ℝ) * natDegreeBound p v ≤ 1) :
    (X v ^ k : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 1 := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold asIdealEqP
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end generic

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem aevalIdentityEqElimInr_7 (hn : 0 < n) (l : ArithmeticCarrier ι φ s) :
    (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : elimInr fun _ : ArithmeticCarrier ι φ s => n) := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  exact dif_pos hn

private theorem elimInrMemSubmoduleDep (hn : 0 < n) (l : ArithmeticCarrier ι φ s) :
    (X (⟨(l, 0), hn⟩ : elimInr fun _ : ArithmeticCarrier ι φ s => n) ^ p ^ (n - 1) : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => n) ∈
      submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine depMemSubmoduleDep_20 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem haveICharP_3 : MvPolynomialPrimeCondition_4 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  haveI : CharP (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (ResidueGeometry.PrimeFieldClosure p)) p
  haveI : ExpChar (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : ArithmeticCarrier ι φ s → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : elimInr fun _ : ArithmeticCarrier ι φ s => n)
  have hEqInProof_34 : grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof j f 0)) = x (inrInProof j f 0) ^ p ^ (n - 1) := by
    rw [grpOver, aeval_X, aevalIdentityEqElimInr_7 p (ResidueGeometry.PrimeFieldClosure p) hn]
    rfl
  have hInrInlEqAevalIff : inrInl_9 p (ResidueGeometry.PrimeFieldClosure p) n hn = x aevalIff_5 ^ p ^ (n - 1) := rfl
  have hInrIdentity_3 : mvPolynomialInProof_53 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1 := rfl
  have hcoeff : (subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (inrInProof j f 2) * x aevalIff_5 + x (inrInProof j f 3) * x (inrInProof j f 0) - 1 := by
    have e : (subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p))
          (X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1 : MvPolynomial (ArithmeticCarrier ι φ s) ℤ)) := by
      rw [subfieldInProof_16, hInrIdentity_3]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) l) = x l :=
      fun l => aevalIdentityEqElimInr_7 p (ResidueGeometry.PrimeFieldClosure p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (inrInProof j f 2) ^ p ^ (n - 1) * inrInl_9 p (ResidueGeometry.PrimeFieldClosure p) n hn +
        x (inrInProof j f 3) ^ p ^ (n - 1) * grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof j f 0)) - 1 := by
    rw [hcoeff, hEqInProof_34, hInrInlEqAevalIff, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 :=
    fun l => elimInrMemSubmoduleDep p (ResidueGeometry.PrimeFieldClosure p) hn l
  have hT : inrInl_9 p (ResidueGeometry.PrimeFieldClosure p) n hn ∈ submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 := hx aevalIff_5
  have hV : grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof j f 0)) ∈ submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 := by
    rw [hEqInProof_34]
    exact hx _
  exact submoduleDepEqPow (hx _) hT (hx _) hV hB a G

end Arithmetic.E.ConstantHAbcStatementCondition
