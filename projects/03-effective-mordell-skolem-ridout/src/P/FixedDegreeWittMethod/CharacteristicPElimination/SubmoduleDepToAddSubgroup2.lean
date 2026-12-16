module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem depBound_5 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => n) K ω γ ≤ submoduleDep p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact depIffSupport.2 fun a ha => (depIffSupport.1 hP a ha).trans h

theorem depMemSubmoduleDep_3 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [asIdealEqP]

def submoduleDepToAddSubgroup {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (MatrixCoeffCarrier K n ι) where
  F x := (submoduleDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatrixCoeffCarrier K n ι) ∈ submoduleDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact depMemSubmoduleDep_3 p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ submoduleDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulMemDep ha hb

theorem monotoneInProof_22 {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (submoduleDepToAddSubgroup p K n τ u).F := by
  intro x y hxy P hP
  exact depBound_5 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem algebraMapMembership_13 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (MatrixCoeffCarrier K n ι) r ∈ (submoduleDepToAddSubgroup p K n τ u).F 0 := by
  show algebraMap K (MatrixCoeffCarrier K n ι) r ∈ submoduleDep p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact depMemSubmoduleDep_3 p K τ r

theorem aevalIdentityGt_2 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    WittVectorDegrees.AnalyticAtCondition (submoduleDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (aevalIdentity p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (aevalIdentity p (fun _ : ι => n) K l).coeff j ∈
    submoduleDep p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (aevalIdentity p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : elimInr fun _ : ι => n) by simp [aevalIdentity, hjn]; rfl]
  refine depIffSupport.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : elimInr fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : elimInr fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : elimInr fun _ : ι => n => τ v.1.1 * natDegreeBound p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : elimInr fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem evalWittVector_7 {σ S : Type} [CommRing S] [Algebra K S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    WittVectorDegrees.AnalyticAtCondition Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  have hprodImpl : ∀ s : Finset σ, WittVectorDegrees.AnalyticAtCondition Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).of_eqImpl (by push_cast; ring)
  refine ((WittVectorDegrees.AnalyticAtCondition.coeffEqSupport hK (P.coeff a)).mul (hprodImpl a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem systemInProof : PrimeCharPCondition_16 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := monotoneInProof_22 p K n (ι := α ⊕ β) τ hu
  have hK := algebraMapMembership_13 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, WittVectorDegrees.AnalyticAtCondition (submoduleDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (aevalIdentity p (fun _ : α ⊕ β => n) K l) :=
    fun l => aevalIdentityGt_2 p K n (fun l => (hτ l).2) l hj
  have hD : WittVectorDegrees.AnalyticAtCondition (submoduleDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (wittVector_30 p K n (β := β) den) :=
    evalWittVector_7 p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, WittVectorDegrees.AnalyticAtCondition (submoduleDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => evalWittVector_7 p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (wittVector_30 p K n (β := β) den).coeff j ∈
        submoduleDep p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : WittVectorDegrees.AnalyticAtCondition (submoduleDepToAddSubgroup p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show WittVectorDegrees.AnalyticAtCondition _ _ j (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)) den *
        aevalIdentity p (fun _ : α ⊕ β => n) K (.inr l) -
        mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact WittVectorDegrees.AnalyticAtCondition.add ((hD.mul (huni (.inr l))).of_eqImpl (by ring)) ((hW l).existsCharZeroIsAlgClosed.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        submoduleDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end Arithmetic.WittVectorMethod.CharPElimination
