import P.NumberFieldHouses.FixedDegreeWittVectors.Chart
import P.NumberFieldHouses.WeightedWittVectors.WittPolynomialVerschiebung

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeCharPCondition_71

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem monotoneInProof_3 {r r' : ℝ} (h : r ≤ r') : submoduleInProof_17 p K n w r ≤ submoduleInProof_17 p K n w r' :=
  Submodule.map_mono fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem submoduleZeroMemMem : (1 : S) ∈ submoduleInProof_17 p K n w 0 := by
  have h := powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem mulMemAdd {r r' : ℝ} {y z : S} (hy : y ∈ submoduleInProof_17 p K n w r) (hz : z ∈ submoduleInProof_17 p K n w r') :
    y * z ∈ submoduleInProof_17 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mulMemDep hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def submoduleMvPolynomial_13 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ submoduleInProof_17 p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem monotoneLe_3 {r r' : ℝ} (h : r ≤ r') : submoduleMvPolynomial_13 p K n w σ r ≤ submoduleMvPolynomial_13 p K n w σ r' :=
  fun _ hg I => monotoneInProof_3 h (hg I)

theorem mvPolynomialMembership_50 : (1 : MvPolynomial σ S) ∈ submoduleMvPolynomial_13 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact submoduleZeroMemMem
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem mvPolynomialMembership_37 {r : ℝ} {s : S} (hs : s ∈ submoduleInProof_17 p K n w r) : (C s : MvPolynomial σ S) ∈ submoduleMvPolynomial_13 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem mvPolynomialMembership_38 (v : σ) : (X v : MvPolynomial σ S) ∈ submoduleMvPolynomial_13 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact submoduleZeroMemMem
  · exact Submodule.zero_mem _

theorem mulMemAdd_21 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ submoduleMvPolynomial_13 p K n w σ r)
    (hh : h ∈ submoduleMvPolynomial_13 p K n w σ r') : g * h ∈ submoduleMvPolynomial_13 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulMemAdd (hg x.1) (hh x.2)

theorem powMemMul_10 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ submoduleMvPolynomial_13 p K n w σ r) (k : ℕ) :
    g ^ k ∈ submoduleMvPolynomial_13 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using mvPolynomialMembership_50
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemAdd_21 ih hg

theorem prodMemSum_6 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ submoduleMvPolynomial_13 p K n w σ (r i)) : ∏ i ∈ s, g i ∈ submoduleMvPolynomial_13 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialMembership_50
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemAdd_21 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem aevalMemMul {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S) (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D) (hf : ∀ v ∈ F.vars, f v ∈ submoduleMvPolynomial_13 p K n w σ (wt v * t)) :
    aeval f F ∈ submoduleMvPolynomial_13 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have hprodImpl := prodMemSum_6 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => powMemMul_10 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine monotoneLe_3 (le_of_eq ?_) hprodImpl
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def CoeffCondition (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ submoduleMvPolynomial_13 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem CoeffCondition.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : CoeffCondition p K n w σ N c t A)
    (hB : CoeffCondition p K n w σ N c t B) : CoeffCondition p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine aevalMemMul _ _ _ t (Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector_2 p c j) ?_
  rintro ⟨b, i⟩ hvImpl
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittAdd_vars p j hvImpl)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hA i hi
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hB i hi

theorem CoeffCondition.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : CoeffCondition p K n w σ N c t A)
    (hB : CoeffCondition p K n w σ N 0 t B) : CoeffCondition p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.isWeightedHomogeneousWittVector p c 0 j
  rw [add_zero] at h
  refine aevalMemMul _ _ _ t h ?_
  rintro ⟨b, i⟩ hvImpl
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittMul_vars p j hvImpl)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hA i hi
  · simpa [Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.Loc.arithmeticAllDegreesForm_10] using hB i hi

theorem CoeffCondition.mprInProof {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι) (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, CoeffCondition p K n w σ N c t (A i)) : CoeffCondition p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end PrimeCharPCondition_71

open PrimeCharPCondition_71 in
theorem wittVectorCoeffCondition : PrimeCharPCondition_71 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have hmapImpl : ∀ (a : WittVector p S) (c' : ℕ), OfEquivEquivCondition p K (m + 1) w c' a →
      CoeffCondition p K (m + 1) w (elimInr fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact mvPolynomialMembership_37 (ha j hj)
  have huni : ∀ k, CoeffCondition p K (m + 1) w (elimInr fun _ : κ => m + 1) (m + 1) 0 t (aevalIdentity p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using mvPolynomialMembership_38 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, CoeffCondition p K (m + 1) w (elimInr fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * aevalIdentity p (fun _ : κ => m + 1) S k) := fun l =>
    (hmapImpl _ _ (hx l)).add (CoeffCondition.mprInProof _ _ fun k _ => (hmapImpl _ _ (hν l k)).mul (huni k))
  suffices h : filterInProof_3 p m x ν Q ∈ submoduleMvPolynomial_13 p K (m + 1) w (elimInr fun _ : κ => m + 1) ((c * d : ℕ) : ℝ) from h I
  unfold filterInProof_3 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have hprodImpl := prodMemSum_6 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => powMemMul_10 (hX v.1.1 v.1.2 v.2) (a v)
  refine monotoneLe_3 ?_ hprodImpl
  have hdegImpl := depIffSupport.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * asIdealEqP p 1 a := by
        rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [natDegreeBound, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left hdegImpl (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end Arithmetic.FixedDegree
