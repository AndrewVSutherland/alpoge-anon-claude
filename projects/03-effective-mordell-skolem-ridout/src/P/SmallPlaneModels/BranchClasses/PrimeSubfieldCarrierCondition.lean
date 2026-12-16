module
public import P.EffectiveFunctionFields.BirationalPresentations.IdealMvPolynomialCondition
public import P.SmallPlaneModels.BranchClasses.CarrierCoeff

@[expose] public section

noncomputable section

open ArithmeticProofFramework

namespace Arithmetic.CurveReduction

abbrev IsPointWittVectorCondition (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := A →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)

abbrev SubfieldCarrier (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := IsPointWittVectorCondition p A → ResidueGeometry.PrimeFieldClosure p

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

def IsPointWittVectorCondition.existsPresheafStalk (x : IsPointWittVectorCondition p A) : A →+* ResidueGeometry.PrimeFieldClosure p := WittVector.constantCoeff.comp x

variable (p) in
def depthInProof_2 : A →+* SubfieldCarrier p A := RingHom.pi fun x => x.existsPresheafStalk

variable (p) in
def depthInProof_5 (a : A) : SubfieldCarrier p A := fun x => (x a).coeff 1

@[simp] theorem depthEqCoeff (a : A) (x : IsPointWittVectorCondition p A) : depthInProof_2 p a x = (x a).coeff 0 := rfl

variable (p) in
def submoduleInProof_17 (Z : Set A) (n : ℕ) : Submodule (ResidueGeometry.PrimeFieldClosure p) (SubfieldCarrier p A) :=
  Submodule.span _ {r | ∃ s t : Multiset A, (∀ z ∈ s, z ∈ Z) ∧ (∀ z ∈ t, z ∈ Z) ∧ s.card + p * t.card ≤ n ∧
    r = (s.map (depthInProof_2 p)).prod * (t.map (depthInProof_5 p)).prod}

variable {Z Z' : Set A} {m n : ℕ}

theorem monotoneInProof_3 (hZImpl : Z ⊆ Z') (h : m ≤ n) : submoduleInProof_17 p Z m ≤ submoduleInProof_17 p Z' n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, hs, ht, hc, rfl⟩
  exact ⟨s, t, fun z hz => hZImpl (hs z hz), fun z hz => hZImpl (ht z hz), hc.trans h, rfl⟩

theorem submoduleZeroMemMem : (1 : SubfieldCarrier p A) ∈ submoduleInProof_17 p Z 0 := by
  refine Submodule.subset_span ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem mulMemAdd {r s : SubfieldCarrier p A} (hr : r ∈ submoduleInProof_17 p Z m) (hs : s ∈ submoduleInProof_17 p Z n) :
    r * s ∈ submoduleInProof_17 p Z (m + n) := by
  have h := Submodule.mul_mem_mul hr hs
  unfold submoduleInProof_17 at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s₁, t₁, hs₁, ht₁, hc₁, rfl⟩, _, ⟨s₂, t₂, hs₂, ht₂, hc₂, rfl⟩, rfl⟩
  refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [hs₁ z hz, hs₂ z hz]
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [ht₁ z hz, ht₂ z hz]
  · rw [Multiset.card_add, Multiset.card_add, mul_add]
    omega
  · simp only [Multiset.map_add, Multiset.prod_add]
    ring

theorem powMemMul {r : SubfieldCarrier p A} (hr : r ∈ submoduleInProof_17 p Z m) (n : ℕ) : r ^ n ∈ submoduleInProof_17 p Z (n * m) := by
  induction n with
  | zero => simpa using submoduleZeroMemMem
  | succ n ih => simpa [pow_succ, add_mul] using mulMemAdd ih hr

theorem prodCoeff {ι : Type} (s : Finset ι) {r : ι → SubfieldCarrier p A} {m : ι → ℕ}
    (hr : ∀ i ∈ s, r i ∈ submoduleInProof_17 p Z (m i)) : ∏ i ∈ s, r i ∈ submoduleInProof_17 p Z (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submoduleZeroMemMem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemAdd (hr i (Finset.mem_insert_self i s))
      (ih fun j hj => hr j (Finset.mem_insert_of_mem hj))

theorem depthMemSubmodule {z : A} (hz : z ∈ Z) : depthInProof_2 p z ∈ submoduleInProof_17 p Z 1 := by
  refine Submodule.subset_span ⟨{z}, 0, by simpa using hz, by simp, by simp, by simp⟩

theorem depthMemSubmodule_2 {z : A} (hz : z ∈ Z) : depthInProof_5 p z ∈ submoduleInProof_17 p Z p := by
  refine Submodule.subset_span ⟨0, {z}, by simp, by simpa using hz, by simp, by simp⟩

variable (p Z) in
def subfieldCarrier_5 : AddSubgroupMonoEqZeroOfNegEqZeroOf (SubfieldCarrier p A) where
  F a b := if a < 0 then ⊥ else (submoduleInProof_17 p Z (a.toNat + p * b)).toAddSubgroup
  mono := by
    intro a a' b b' ha hb
    by_cases h : a < 0
    · simp [h]
    · have h' : ¬ a' < 0 := by omega
      simp only [h, h', ↓reduceIte]
      refine Submodule.toAddSubgroup_mono (monotoneInProof_3 subset_rfl ?_)
      have := Nat.mul_le_mul_left p hb
      omega
  eq_zero_of_neg := by
    intro a b t ha ht
    simpa [ha] using ht
  one_mem := by simpa using (submoduleZeroMemMem : (1 : SubfieldCarrier p A) ∈ submoduleInProof_17 p Z 0)
  mul_mem := by
    intro a a' b b' s t hs ht
    by_cases ha : a < 0
    · simp [ha] at hs
      simp [hs]
    by_cases ha' : a' < 0
    · simp [ha'] at ht
      simp [ht]
    have h : ¬ a + a' < 0 := by omega
    simp only [ha, ha', h, ↓reduceIte, Submodule.mem_toAddSubgroup] at hs ht ⊢
    refine monotoneInProof_3 subset_rfl ?_ (mulMemAdd hs ht)
    rw [mul_add]
    omega

theorem subfieldCarrierIffSubmodule {a b : ℕ} {r : SubfieldCarrier p A} : r ∈ (subfieldCarrier_5 p Z).F a b ↔ r ∈ submoduleInProof_17 p Z (a + p * b) := by
  simp only [subfieldCarrier_5, show ¬ (a : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast, Submodule.mem_toAddSubgroup]

def PrimeSubfieldCarrierCondition {φ : Type} (Z : φ → Set A) (β : φ → A) : Prop :=
  ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : IsPointWittVectorCondition p A, ∃ Φ : SubfieldCarrier p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ submoduleInProof_17 p (Z f) (k * p), Φ = depthInProof_2 p (β f) ^ p * r

end Arithmetic.CurveReduction
