import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

section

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

private theorem depEqPow_2 {S T C V : idealMvPowerSeries K dep} (hS : S ∈ submoduleDep p dep K 1 1)
    (hT : T ∈ submoduleDep p dep K 1 1)
    (hC : C ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : idealMvPowerSeries K dep, α ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ submoduleDep p dep K 1 2 := qMemDep (mulMemDep hS hT) (by norm_num)
  have hCV : C * V ∈ submoduleDep p dep K 1 2 := qMemDep (mulMemDep hC hV) (by norm_num)
  have hx : S * T + C * V ∈ submoduleDep p dep K 1 2 := Submodule.add_mem _ hST hCV
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, qMemDep (powMemDep hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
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
      · refine Submodule.add_mem _ (qMemDep (mulMemDep hS hα₁) ?_)
            (qMemDep (mulMemDep hCV hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (qMemDep (mulMemDep hST hβ₁) ?_)
            (qMemDep (mulMemDep hC hOneBound_49) ?_) <;>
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

private theorem submoduleDepEqPow {S T C V B : idealMvPowerSeries K dep} (hS : S ∈ submoduleDep p dep K 1 1)
    (hT : T ∈ submoduleDep p dep K 1 1)
    (hC : C ∈ submoduleDep p dep K 1 1) (hV : V ∈ submoduleDep p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : idealMvPowerSeries K dep, α ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ submoduleDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ submoduleDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep (mulMemDep hS hT) (by norm_num))
        (qMemDep (mulMemDep hC hV) (by norm_num))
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
    (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : elimInr fun _ : ArithmeticCarrier ι φ s => n) := by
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
  haveI : ExpChar (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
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
          (X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1 :
              MvPolynomial (ArithmeticCarrier ι φ s) ℤ)) := by
      rw [subfieldInProof_16, hInrIdentity_3]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) l) = x l :=
      fun l => aevalIdentityEqElimInr_7 p (ResidueGeometry.PrimeFieldClosure p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (inrInProof j f 2) ^ p ^ (n - 1) * inrInl_9 p (ResidueGeometry.PrimeFieldClosure p) n hn +
        x (inrInProof j f 3) ^ p ^ (n - 1) * grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof j f 0)) - 1 := by
    rw [hcoeff, hEqInProof_34, hInrInlEqAevalIff, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 :=
    fun l => elimInrMemSubmoduleDep p (ResidueGeometry.PrimeFieldClosure p) hn l
  have hT : inrInl_9 p (ResidueGeometry.PrimeFieldClosure p) n hn ∈ submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n)
      (ResidueGeometry.PrimeFieldClosure p) 1 1 := hx aevalIff_5
  have hV : grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (inrInProof j f 0)) ∈ submoduleDep p (fun _ : ArithmeticCarrier ι φ s => n)
      (ResidueGeometry.PrimeFieldClosure p) 1 1 := by
    rw [hEqInProof_34]
    exact hx _
  exact submoduleDepEqPow (hx _) hT (hx _) hV hB a G

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem depInProof_84 (m : ℕ) :
    depInProof_3 (φ := φ) (s := s) p n k τ (Finsupp.single (tendstoAtTop n hn) m) = m := by
  unfold depInProof_3
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [tendstoAtTop, aevalIff_5, inlInr_14]

theorem depIdentity_64 (a b : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :
    depInProof_3 p n k τ (a + b) = depInProof_3 p n k τ a + depInProof_3 p n k τ b := by
  unfold depInProof_3
  exact map_add _ a b

theorem supportMonomialEqMonomial (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))
    (S : Finset (ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)))
    (hS : F.support ⊆ S) :
    supportMonomial p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a))
        (F.coeff a) := by
  unfold supportMonomial
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem supportMonomialIdentity_2 (F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (F + G) = supportMonomial p K n k hn τ N F + supportMonomial p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [supportMonomialEqMonomial p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    supportMonomialEqMonomial p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    supportMonomialEqMonomial p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem supportMonomialIdentity_10 (c : K) (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (c • F) = c • supportMonomial p K n k hn τ N F := by
  rw [supportMonomialEqMonomial p K n k hn τ N (c • F) F.support support_smul, supportMonomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def supportMonomial.toFunSupportMonomial : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) →ₗ[K] idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n) where
  toFun := supportMonomial p K n k hn τ N
  map_add' := supportMonomialIdentity_2 p K n k hn τ N
  map_smul' := supportMonomialIdentity_10 p K n k hn τ N

theorem sumIdentity_147 {α : Type*} (S : Finset α) (f : α → idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) :
    supportMonomial p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, supportMonomial p K n k hn τ N (f i) :=
  map_sum (supportMonomial.toFunSupportMonomial p K n k hn τ N) f S

theorem monomialIdentity_3 (b : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (c : K) :
    supportMonomial p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ b)) c := by
  classical
  rw [supportMonomialEqMonomial p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem supportMonomialMemRestrictSupport (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n))
    (S : Set (ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a) ∈ S) :
    supportMonomial p K n k hn τ N F ∈ restrictSupport K S := by
  unfold supportMonomial
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem depLeN {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hF : F ∈ submoduleInProof_141 p K n k τ N)
    {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)} (ha : a ∈ F.support) : depInProof_3 p n k τ a ≤ N := by
  unfold submoduleInProof_141 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem supportMonomialIdentity_4 (N' : ℕ) {F G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hF : F ∈ submoduleInProof_141 p K n k τ N)
    (hG : G ∈ submoduleInProof_141 p K n k τ N') :
    supportMonomial p K n k hn τ (N + N') (F * G) = supportMonomial p K n k hn τ N F * supportMonomial p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, supportMonomialEqMonomial p K n k hn τ N F F.support subset_rfl,
    supportMonomialEqMonomial p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [sumIdentity_147, monomialIdentity_3]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := depLeN p K n k τ N hF ha
  have h2 := depLeN p K n k τ N' hG hb
  rw [monomial_mul, depIdentity_64,
    show N + N' - (depInProof_3 p n k τ a + depInProof_3 p n k τ b) =
        (N - depInProof_3 p n k τ a) + (N' - depInProof_3 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem supportMonomial_21 : supportMonomial (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N := by
  rw [← C_1, C_apply, monomialIdentity_3, X_pow_eq_monomial]
  congr 1
  simp [depInProof_3]

theorem subfieldMembership_2 {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hF : F ∈ submoduleInProof_141 p K n k τ N) :
    supportMonomial p K n k hn τ N F ∈ submoduleInProof_111 p K n k τ N := by
  unfold submoduleInProof_111
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  show depInProof_3 p n k τ (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) = N
  rw [depIdentity_64, depInProof_84]
  have := depLeN p K n k τ N hF ha
  omega

theorem finsuppEqAevalIff (ω : ArithmeticCarrier ι φ s → ℝ) (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (m : ℕ) :
    asIdealEqP p ω (a + Finsupp.single (tendstoAtTop n hn) m) =
            asIdealEqP p ω a + m * (ω aevalIff_5 * natDegreeBound p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold asIdealEqP
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem outPrime_32 : natDegreeBound p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [natDegreeBound, tendstoAtTop, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem supportMonomialMemSubmoduleDep {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (d : ℝ) (hF : F ∈ submoduleDep p _ K 1 d) :
    supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold submoduleDep at hF ⊢
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : asIdealEqP p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show asIdealEqP p 1 (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [finsuppEqAevalIff, outPrime_32 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - depInProof_3 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - depInProof_3 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem supportMonomialSubmoduleDep {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (d : ℝ)
    (hF : F ∈ submoduleDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d) :
    supportMonomial p K n k hn τ N F ∈ submoduleDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d := by
  unfold submoduleDep at hF ⊢
  refine supportMonomialMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : asIdealEqP p algebraicIndependent_2 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show asIdealEqP p algebraicIndependent_2 (a + Finsupp.single (tendstoAtTop n hn) (N - depInProof_3 p n k τ a)) ≤ d
  have h0 : algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) aevalIff_5 = 0 := rfl
  rw [finsuppEqAevalIff, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem inlInrEqDep (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :
    asIdealEqP p (inlInr_3 n k τ) a = (depInProof_3 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [asIdealEqP, depInProof_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : inlInr_3 n k τ l = (inlInr_14 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [inlInr_3, inlInr_14]
  simp only [natDegreeBound, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem submoduleDepIffSubmodule (F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) (E : ℕ) :
    F ∈ submoduleDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submoduleInProof_141 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hsetImpl : {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n) | asIdealEqP p (inlInr_3 n k τ) a ≤ (E : ℝ)} =
      {a | depInProof_3 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, inlInrEqDep p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold submoduleDep submoduleInProof_141
  rw [hsetImpl]

theorem monomialIdentity_19 (e : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) (he : e (tendstoAtTop n hn) = 0) (m : ℕ)
    (c : K) :
    pNeTotalDegree K n hn (monomial (e + Finsupp.single (tendstoAtTop n hn) m) c) = monomial e c := by
  have h1 : pNeTotalDegree K n hn (X (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [pNeTotalDegree]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold pNeTotalDegree
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvImpl => ?_
  have hv' : v ≠ tendstoAtTop n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hvImpl) he
  simp [hv']

theorem supportMonomialEqG {G : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} (hG : G ∈ submoduleInProof_111 p K n k τ N) :
    supportMonomial p K n k hn τ N (pNeTotalDegree K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, depInProof_3 p n k τ b = N := fun b hb => by
    unfold submoduleInProof_111 at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, sumIdentity_147]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := depIdentity_64 p n k τ (b.erase (tendstoAtTop n hn)) (Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn)))
  rw [Finsupp.erase_add_single, depInProof_84, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (tendstoAtTop n hn) + Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [monomialIdentity_19 K n hn _ Finsupp.erase_same, monomialIdentity_3,
    show N - depInProof_3 p n k τ (b.erase (tendstoAtTop n hn)) = b (tendstoAtTop n hn) by omega]

end

theorem exa : PrimeSubmoduleCondition := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact supportMonomialIdentity_4 p K n k hn τ N N' hF hG
  · exact supportMonomial_21 p K n k hn τ N'
  · exact supportMonomialIdentity_2 p K n k hn τ N F G
  · exact supportMonomialIdentity_10 p K n k hn τ N c F
  · exact subfieldMembership_2 p K n k hn τ N hF
  · exact supportMonomialMemSubmoduleDep p K n k hn τ N d hF
  · exact supportMonomialSubmoduleDep p K n k hn τ N d hF
  · exact submoduleDepIffSubmodule p K n k hn τ F E
  · exact supportMonomialEqG p K n k hn τ N hG

end Arithmetic.E.ConstantHAbcStatementCondition

end

end
