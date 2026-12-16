module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivMapPowSubMulPow
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework Arithmetic.V Arithmetic.V.UniformlyEncardCondition Arithmetic.V.UniformlyEncardCondition.HasseDerivOneHasseDerivMapTheory MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff supportCoeffBound_2 supportCoeffBound_7 supportCoeffBound_5 supportCoeffBound supportCoeffLeNatAbs
  supportCoeffEqZero supportCoeffIdentity)
open Fintype (card)

namespace LiftCondition_55

variable {κ : Type}

theorem boundedDegree_8 {g g' : ℕ} {P : MvPolynomial κ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem boundedDegree_3 {a b : ℕ} {P Q : MvPolynomial κ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem boundedDegree_4 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded a P) (k : ℕ) : Bounded (k * a) (P ^ k) :=
  ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (supportCoeffBound_7 P k).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hP.2 k)⟩

theorem boundedDegreeMembership_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) (h : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded (h i) (f i)) : Bounded (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact boundedDegree_3 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem boundedDegreeMembership_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded k (f i)) :
    Bounded (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (supportCoeffBound s f).trans ?_⟩
  calc ∑ i ∈ s, supportCoeff (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ k * 2 ^ s.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := (pow_add _ _ _).symm

theorem boundedDegreeMvPolynomial_4 {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded a (C m : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le _), by show supportCoeff (C m : MvPolynomial κ ℤ) ≤ _; rw [C_apply, supportCoeffLeNatAbs]; exact h⟩

theorem boundedDegreeMvPolynomial_3 {a : ℕ} : Bounded a (0 : MvPolynomial κ ℤ) := by
  simpa using boundedDegreeMvPolynomial_4 (κ := κ) (a := a) (m := 0) (by simp)

theorem boundedDegreeMvPolynomial_2 {a : ℕ} : Bounded a (1 : MvPolynomial κ ℤ) := by
  simpa using boundedDegreeMvPolynomial_4 (κ := κ) (a := a) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem boundedDegreeMvPolynomial (i : κ) : Bounded 1 (X i : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_X i).le, by show supportCoeff (X i : MvPolynomial κ ℤ) ≤ _; rw [X, supportCoeffLeNatAbs]; norm_num⟩

theorem boundedDegree_5 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded a P) : Bounded a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, by show supportCoeff (-P) ≤ _; rw [supportCoeffIdentity]; exact hP.2⟩

theorem boundedDegreeRename {τ : Type} (f : κ → τ) {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded a P) :
    Bounded a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show supportCoeff (rename f P) ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, supportCoeffLeNatAbs]


theorem polynomialHasseDeriv_2 {b : ℕ} {a : Polynomial (MvPolynomial κ ℤ)} (ha : NatDegreeBoundedDegreeCondition b a) (j : ℕ) :
    NatDegreeBoundedDegreeCondition (b + b) (Polynomial.hasseDeriv j a) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le a j).trans (by have := ha.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ b
  · have hc : (((k + j).choose j : ℕ) : MvPolynomial κ ℤ) = C (((k + j).choose j : ℕ) : ℤ) := by simp
    rw [hc]
    refine boundedDegree_3 (boundedDegreeMvPolynomial_4 ?_) (ha.2 _)
    rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := ha.1; omega), mul_zero]
    exact boundedDegreeMvPolynomial_3

theorem polynomialInProof_9 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded a P) : NatDegreeBoundedDegreeCondition a (Polynomial.C P) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_C]; split_ifs; exacts [hP, boundedDegreeMvPolynomial_3]⟩

theorem effectiveFormPolynomial {a : ℕ} (ha : 1 ≤ a) : NatDegreeBoundedDegreeCondition a (Polynomial.X : Polynomial (MvPolynomial κ ℤ)) :=
  ⟨Polynomial.natDegree_X_le.trans ha, fun k => by
    rw [Polynomial.coeff_X]; split_ifs; exacts [boundedDegreeMvPolynomial_2, boundedDegreeMvPolynomial_3]⟩

theorem boundedDegree_29 {a a' : ℕ} (h : a ≤ a') {p : Polynomial (MvPolynomial κ ℤ)} (hp : NatDegreeBoundedDegreeCondition a p) :
    NatDegreeBoundedDegreeCondition a' p :=
  ⟨hp.1.trans h, fun k => boundedDegree_8 h (hp.2 k)⟩

theorem boundedDegree_34 {a a' : ℕ} {α ι ω ψ : Type} {𝒞 : UniformlyEncardCondition α ι ω ψ} (h : a ≤ a') (hC : BoundedDegreeCondition_2 a 𝒞) :
    BoundedDegreeCondition_2 a' 𝒞 :=
  ⟨boundedDegree_8 h hC.1, boundedDegree_29 h hC.2.1, fun f i => boundedDegree_29 h (hC.2.2.1 f i),
    fun f => boundedDegree_29 h (hC.2.2.2 f)⟩

variable {γ σ ν : Type}

theorem boundedDegreeMvPolynomial_18 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b d : ℕ} (hd : a.natDegree ≤ d)
    (ha : ∀ k, Bounded b (a.coeff k)) : Bounded (b + d + (d + 1)) (mvPolynomialInProof_212 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) := by
  rw [mvPolynomialInProof_212, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  have h := boundedDegreeMembership_2 (Finset.range (d + 1))
    (fun k => mvPolynomialIdentity_12 γ σ ν (a.coeff k) * (X (.inr (.inr none)) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ k)
    (k := b + d) fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine boundedDegree_8 ?_ (boundedDegree_3 (boundedDegreeRename _ (ha k)) (boundedDegree_4 (boundedDegreeMvPolynomial _) k))
      omega
  simpa using h

theorem boundedDegreeMvPolynomial_68 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : NatDegreeBoundedDegreeCondition b a) :
    Bounded (4 * b + 1) (mvPolynomialInProof_212 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  boundedDegree_8 (by omega) (boundedDegreeMvPolynomial_18 ha.1 fun k => boundedDegree_8 (Nat.le_add_right b b) (ha.2 k))

theorem boundedDegreeMvPolynomial_110 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : NatDegreeBoundedDegreeCondition b a)
    (j : ℕ) : Bounded (4 * b + 1) (mvPolynomialInProof_212 (Polynomial.hasseDeriv j a) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  boundedDegree_8 (by omega) (boundedDegreeMvPolynomial_18 (d := b) ((Polynomial.natDegree_hasseDeriv_le a j).trans
    (by have := ha.1; omega)) (polynomialHasseDeriv_2 ha j).2)

theorem boundedDegreeMvPolynomial_83 {ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) {b : ℕ} (hW : NatDegreeBoundedDegreeCondition b 𝒜.W) :
    Bounded (4 * b + 1) (mvPolynomialInProof_106 𝒜) := by
  have h := boundedDegreeMvPolynomial_110 (γ := γ) (σ := σ) (ν := ν) hW 1
  rwa [Polynomial.hasseDeriv_one'] at h

theorem boundedDegree_32 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded a P) : Bounded a (mvPolynomialIdentity_12 γ σ ν P) :=
  boundedDegreeRename _ hP


theorem mvPolynomialEqSupport_37 {ι : Type} [Fintype ι] (τ : MvPolynomial ι ℤ) (y : ι → MvPolynomial κ ℤ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)) =
      ∑ α ∈ τ.support, Polynomial.C (C (τ.coeff α) * ∏ j, y j ^ α j) * Polynomial.X ^ (∑ j, α j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.C_mul, map_prod]
  simp only [Polynomial.C_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : (algebraMap ℤ (Polynomial (MvPolynomial κ ℤ))) (τ.coeff α) = Polynomial.C (C (τ.coeff α)) := by simp
  rw [h]
  ring

theorem sumLeN {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {b : ℕ} (hτ : Bounded b τ)
    {α : ι →₀ ℕ} (hα : α ∈ τ.support) : ∑ j, α j ≤ b := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hτ.1

theorem mvPolynomialLeB {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} (y : ι → MvPolynomial κ ℤ) {b : ℕ}
    (hτ : Bounded b τ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)).natDegree ≤ b := by
  rw [mvPolynomialEqSupport_37]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (sumLeN hτ hα)

theorem boundedDegreeGtPolynomial {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {y : ι → MvPolynomial κ ℤ} {b Y : ℕ}
    (hτ : Bounded b τ) (hy : ∀ j, Bounded Y (y j)) (k : ℕ) :
    Bounded (b + b * Y) ((MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ :
      Polynomial (MvPolynomial κ ℤ)).coeff k) := by
  have hq : ∀ α ∈ τ.support, Bounded (b * Y) (∏ j, y j ^ α j) := fun α hα => by
    refine boundedDegree_8 ?_ (boundedDegreeMembership_3 Finset.univ _ (fun j => α j * Y) fun j _ => boundedDegree_4 (hy j) _)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (sumLeN hτ hα)
  rw [mvPolynomialEqSupport_37, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_), (supportCoeffBound _ _).trans ?_⟩
  · split_ifs
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hq α hα).1.trans (Nat.le_add_left _ _)
    · simp
  · calc ∑ α ∈ τ.support, supportCoeff (if k = ∑ j, α j then C (τ.coeff α) * ∏ j, y j ^ α j else 0)
        ≤ ∑ α ∈ τ.support, (τ.coeff α).natAbs * 2 ^ (b * Y) := Finset.sum_le_sum fun α hα => by
          split_ifs
          · refine (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul (le_of_eq ?_) (hq α hα).2)
            rw [C_apply, supportCoeffLeNatAbs]
          · simp [supportCoeffEqZero]
      _ = supportCoeff τ * 2 ^ (b * Y) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ b * 2 ^ (b * Y) := Nat.mul_le_mul_right _ hτ.2
      _ = 2 ^ (b + b * Y) := (pow_add _ _ _).symm

variable {ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

theorem boundedDegreeNatDegree_2 {b : ℕ} (hW : NatDegreeBoundedDegreeCondition b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded ((𝒜.W.natDegree - j) * (4 * b + 1)) (mvPolynomialInProof_218 𝒜 j) := by
  have h := boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (boundedDegree_5 (boundedDegreeMvPolynomial_2 (κ := γ ⊕ (σ ⊕ Option ν)) (a := 0)))
    (𝒜.W.natDegree - j)) (boundedDegreeMvPolynomial_110 hW (𝒜.W.natDegree - j)))
    (boundedDegree_4 (boundedDegreeMvPolynomial_68 (ν := ν) hW) (𝒜.W.natDegree - j - 1))
  refine boundedDegree_8 (le_of_eq ?_) h
  have hj := j.isLt
  calc _ = (1 + (𝒜.W.natDegree - j - 1)) * (4 * b + 1) := by ring
    _ = _ := by rw [show 1 + (𝒜.W.natDegree - j - 1) = 𝒜.W.natDegree - j by omega]

theorem boundedDegreeNatDegree {b : ℕ} (hW : NatDegreeBoundedDegreeCondition b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded (𝒜.W.natDegree * (4 * b + 1)) (mvPolynomialInProof_218 𝒜 j * mvPolynomialInProof_106 𝒜 ^ (j : ℕ)) := by
  refine boundedDegree_8 (le_of_eq ?_) (boundedDegree_3 (boundedDegreeNatDegree_2 𝒜 hW j) (boundedDegree_4 (boundedDegreeMvPolynomial_83 𝒜 hW) j))
  have hj := j.isLt
  rw [← add_mul, Nat.sub_add_cancel hj.le]

theorem boundedDegreeNatDegree_4 {b Y A : ℕ} (hτ : Bounded b τ) (hy : ∀ j, Bounded Y (mvPolynomialInProof_218 𝒜 j * mvPolynomialInProof_106 𝒜 ^ (j : ℕ)))
    (hw : Bounded A (mvPolynomialInProof_106 𝒜)) :
    Bounded (b + b * Y + b * (𝒜.W.natDegree * A) + (b + 1)) (mvPolynomialInProof_213 𝒜 τ) := by
  have hm : (mvPolynomialInProof_226 𝒜 τ).natDegree ≤ b := mvPolynomialLeB _ hτ
  have h := boundedDegreeMembership_2 (Finset.range ((mvPolynomialInProof_226 𝒜 τ).natDegree + 1))
    (fun k => (mvPolynomialInProof_226 𝒜 τ).coeff k * (mvPolynomialInProof_106 𝒜 ^ 𝒜.W.natDegree) ^ ((mvPolynomialInProof_226 𝒜 τ).natDegree - k))
    (k := b + b * Y + b * (𝒜.W.natDegree * A)) fun k _ => by
      refine boundedDegree_8 ?_ (boundedDegree_3 (boundedDegreeGtPolynomial hτ hy k) (boundedDegree_4 (boundedDegree_4 hw _) _))
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ k).trans hm)) _
  rw [Finset.card_range] at h
  exact boundedDegree_8 (by omega) h

theorem boundedDegreeMemMvPolynomial_3 {b : ℕ} (hβ : ∀ f, NatDegreeBoundedDegreeCondition b (𝒜.β f)) (s : Finset φ) :
    Bounded (s.card * (4 * b + 1)) (∏ f ∈ s, mvPolynomialInProof_212 (𝒜.β f)) := by
  have h := boundedDegreeMembership_3 s (fun f => mvPolynomialInProof_212 (𝒜.β f)) (fun _ => 4 * b + 1) fun f _ => boundedDegreeMvPolynomial_68 (hβ f)
  simpa using h

theorem sqrtLeExp (g : ℕ) :
    g + (2 * g + 1) * (4 * g + 1) + g * (4 * g + 1) + (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) +
      (4 * g + 1) + g * (4 * g + 1) ≤ 32 * (g + 1) ^ 3 := by
  nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]

variable [Fintype φ]

theorem natDegreeZeroLe {g : ℕ} (hg : M + card φ ≤ g) (hS : BoundedDegreeCondition_2 g 𝒜) (hτ : Bounded g τ) :
    BoundedDegreeCondition_2 (32 * (g + 1) ^ 3) (algebraMapIdentity 𝒜 M τ) := by
  have hN : 𝒜.W.natDegree ≤ g := hS.2.1.1
  have hex : eeInProof 𝒜 M ≤ 2 * g + 1 := by unfold eeInProof; omega
  have hw := boundedDegreeMvPolynomial_83 𝒜 hS.2.1
  have hD : Bounded g (mvPolynomialIdentity_12 γ σ ν 𝒜.D) := boundedDegree_32 hS.1
  have hW : ∀ e ≤ eeInProof 𝒜 M, Bounded ((2 * g + 1) * (4 * g + 1)) (mvPolynomialInProof_106 𝒜 ^ e) := fun e he =>
    boundedDegree_8 (Nat.mul_le_mul_right _ (he.trans hex)) (boundedDegree_4 hw e)
  have hB : ∀ s : Finset φ, Bounded (g * (4 * g + 1)) (∏ f ∈ s, mvPolynomialInProof_212 (𝒜.β f)) := fun s => by
    refine boundedDegree_8 (Nat.mul_le_mul_right _ ?_) (boundedDegreeMemMvPolynomial_3 𝒜 hS.2.2.2 s)
    have := Finset.card_le_univ s
    omega
  have hT : Bounded (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) (mvPolynomialInProof_213 𝒜 τ) := by
    refine boundedDegree_8 ?_ (boundedDegreeNatDegree_4 𝒜 τ hτ (boundedDegreeNatDegree 𝒜 hS.2.1) hw)
    have h1 : 𝒜.W.natDegree * (4 * g + 1) ≤ g * (4 * g + 1) := Nat.mul_le_mul_right _ hN
    have h2 := Nat.mul_le_mul_left g h1
    omega
  have hU : Bounded (g * (g * (4 * g + 1))) ((mvPolynomialInProof_106 𝒜 ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_226 𝒜 τ).natDegree) := by
    refine boundedDegree_8 ?_ (boundedDegree_4 (boundedDegree_4 hw _) _)
    have hm : (mvPolynomialInProof_226 𝒜 τ).natDegree ≤ g := mvPolynomialLeB _ hτ
    exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hN)
  have hV : ∀ j ≤ M, Bounded (g * (4 * g + 1)) ((-mvPolynomialInProof_212 𝒜.W) ^ j) := fun j hj => by
    refine boundedDegree_8 (Nat.mul_le_mul_right _ ?_) (boundedDegree_4 (boundedDegree_5 (boundedDegreeMvPolynomial_68 hS.2.1)) j)
    omega
  have hC : ∀ j, Bounded (g * (4 * g + 1)) (mvPolynomialInProof_218 𝒜 j) := fun j => by
    refine boundedDegree_8 (Nat.mul_le_mul_right _ ?_) (boundedDegreeNatDegree_2 𝒜 hS.2.1 j)
    omega
  refine boundedDegree_34 (sqrtLeExp g) ⟨?_, effectiveFormPolynomial (by omega), fun f w => polynomialInProof_9 ?_,
    fun f => polynomialInProof_9 ?_⟩
  · refine boundedDegree_8 ?_ (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hD (hW _ le_rfl)) (hB _)) hT)
    omega
  · rcases w with j | ⟨_ | i, j⟩ | u
    · refine boundedDegree_8 ?_
        (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hD (hW _ (Nat.sub_le _ _))) (hB _)) hT) (hC j))
      omega
    · refine boundedDegree_8 ?_ (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hD
        (hW _ (Nat.sub_le _ _))) (hB _)) hT) (boundedDegreeMvPolynomial_110 (hS.2.2.2 f) j))
        (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine boundedDegree_8 ?_ (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (hW _ (Nat.sub_le _ _))
        (hB _)) hT) (boundedDegreeMvPolynomial_110 (hS.2.2.1 f i) j)) (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine boundedDegree_8 ?_ (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hD (hW _ le_rfl)) (hB _)) hU)
      omega
  · refine boundedDegree_8 ?_
      (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (hW _ le_rfl) (hB _)) hT) (boundedDegreeMvPolynomial_68 (hS.2.2.2 f)))
    omega


theorem powLeAdd_16 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 32 * (g + 1) ^ 3 ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.valuationStrictBound_2 g) (by norm_num)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have h32 : 32 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.powBoundInProof_7 g)) (by norm_num)
  have hp : (g + 1) ^ 3 ≤ G^[3] g := hG.derivIdealSheafIterate_pow_le h1 h3
  exact hL.le (hG.mulLeMax h32 hp) (by norm_num)

end LiftCondition_55

theorem liftCondition_32 : LiftCondition_55 := by
  intro G G' hL γ σ ν ζ φ _ _ 𝒜 M g τ hg hS hτ
  exact ⟨HasseDerivOneHasseDerivMapTheory.algebraMapIdentity 𝒜 M τ, LiftCondition_55.boundedDegree_34 (LiftCondition_55.powLeAdd_16 hL g)
    (LiftCondition_55.natDegreeZeroLe 𝒜 M τ (by omega) hS hτ), HasseDerivOneHasseDerivMapTheory.valuesDsimp 𝒜 M τ⟩

end Arithmetic.V.EffectiveForm.ModelProximityRelations
