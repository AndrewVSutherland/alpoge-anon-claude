module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
variable {A : Type} [CommRing A]

abbrev monoidAlgebraColIdentity (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def colIdentity (t : A) : monoidAlgebraColIdentity A := MonoidAlgebra.single t 1
def matrixInProof_73 (s t : A) : monoidAlgebraColIdentity A := colIdentity s + colIdentity t - colIdentity (s + t)
def colLeSpan (A : Type) [CommRing A] : Ideal (monoidAlgebraColIdentity A) := Ideal.span {x | ∃ s t, x = matrixInProof_73 s t}
def aevalIdentity_4 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : monoidAlgebraColIdentity A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem algEquivRefl : colIdentity (1 : A) = 1 := rfl

theorem colIdentityIdentity (s t : A) : colIdentity (s * t) = colIdentity s * colIdentity t := by
  simp [colIdentity, MonoidAlgebra.single_mul_single]

theorem colIdentityIdentity_2 (t : A) (k : ℕ) : colIdentity (t ^ k) = colIdentity t ^ k := by
  simp [colIdentity, MonoidAlgebra.single_pow]

theorem colIdentityEqMatrix (r s t : A) : colIdentity r * matrixInProof_73 s t = matrixInProof_73 (r * s) (r * t) := by
  simp only [matrixInProof_73, mul_sub, mul_add, ← colIdentityIdentity]

theorem matrixMembership_8 (s t : A) : matrixInProof_73 s t ∈ colLeSpan A :=
  Ideal.subset_span ⟨s, t, rfl⟩

theorem aevalIdentityEqWittVector (p : ℕ) [Fact p.Prime] (t : A) :
    aevalIdentity_4 p A (colIdentity t) = WittVector.teichmuller p t := by
  simp [aevalIdentity_4, colIdentity, MonoidAlgebra.lift_single]

private theorem hMembership_2 (H : AddSubgroup (monoidAlgebraColIdentity A)) (h : ∀ t, colIdentity t ∈ H) (χ : monoidAlgebraColIdentity A) : χ ∈ H :=
  MonoidAlgebra.induction_on χ h (fun _ _ => H.add_mem) fun r _ hf => H.zsmul_mem hf r

private theorem addSubgroupMembership_13 {χ : monoidAlgebraColIdentity A} (h : χ ∈ colLeSpan A) :
    χ ∈ AddSubgroup.closure {x : monoidAlgebraColIdentity A | ∃ s t, x = matrixInProof_73 s t} := by
  have hb : ∀ x ∈ AddSubgroup.closure {x : monoidAlgebraColIdentity A | ∃ s t, x = matrixInProof_73 s t}, ∀ r,
      colIdentity r * x ∈ AddSubgroup.closure {x : monoidAlgebraColIdentity A | ∃ s t, x = matrixInProof_73 s t} := fun x hx r => by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨s, t, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨_, _, colIdentityEqMatrix r s t⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg _ _ h1 => rw [mul_neg]; exact neg_mem h1
  induction h using Submodule.span_induction with
  | mem x h => exact AddSubgroup.subset_closure h
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ hx =>
    exact hMembership_2 (.comap (AddMonoidHom.mulRight x) (.closure {x | ∃ s t, x = matrixInProof_73 s t}))
      (hb x hx) a

private def ev (A : Type) [CommRing A] : monoidAlgebraColIdentity A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem subringMembership_26 (t : A) : ev A (colIdentity t) = t := by
  simp [ev, colIdentity, MonoidAlgebra.lift_single]

private def addMonoidHomMk_7 (A : Type) [CommRing A] : A →+ monoidAlgebraColIdentity A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colIdentity t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matrixMembership_8 s t

private theorem keyIdealMem_2 {χ : monoidAlgebraColIdentity A} (h : ev A χ = 0) : χ ∈ colLeSpan A := by
  have e : Ideal.Quotient.mk (colLeSpan A) χ = addMonoidHomMk_7 A (ev A χ) :=
    hMembership_2 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (colLeSpan A)).toAddMonoidHom
      ((addMonoidHomMk_7 A).comp (ev A).toAddMonoidHom)) (fun t => congrArg (addMonoidHomMk_7 A) (subringMembership_26 t).symm) χ
  rwa [h, map_zero, Ideal.Quotient.eq_zero_iff_mem] at e

private theorem cardEqAdd (s t b : A) : matrixInProof_73 s t = matrixInProof_73 s b + matrixInProof_73 (s + b) t - matrixInProof_73 (s + t) b := by
  simp only [matrixInProof_73, add_right_comm s b t]; abel

private theorem addEqMatrix_5 {ι K : Type} [Field K] [Infinite K] {χ : monoidAlgebraColIdentity (ι → K)}
    (h : χ ∈ colLeSpan (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixInProof_73 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (addSubgroupMembership_13 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have g (u v : ι → K) (huv : ∀ i, u i + v i ≠ 0) :
      matrixInProof_73 u v ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixInProof_73 s t} :=
    AddSubgroup.subset_closure ⟨u, v, huv, rfl⟩
  rw [cardEqAdd s t b]
  refine sub_mem (add_mem (g _ _ fun i e => (hb i).1 ?_) (g _ _ fun i e => (hb i).2 ?_))
    (g _ _ fun i e => (hb i).2 ?_) <;>
    (try simp only [Pi.add_apply] at e) <;> linear_combination e

theorem addEqMatrix_3 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : monoidAlgebraColIdentity (ι → K)}
    (h : χ ∈ colLeSpan (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, matrixInProof_73 (s j) (t j)} := by
  have h1 : (colLeSpan (ι → K)).restrictScalars ℤ ≤
      Submodule.span ℤ {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = matrixInProof_73 s t} :=
    fun x hx => (Submodule.span_int_eq_addSubgroupClosure _).ge (addEqMatrix_5 hx)
  have h2 : χ ∈ Submodule.span ℤ _ ^ (n + 1) := pow_le_pow_left' h1 (n + 1)
    (by rw [← Submodule.restrictScalars_pow n.succ_ne_zero]; exact h)
  rw [Submodule.span_pow] at h2
  refine AddSubgroup.closure_mono ?_ ((Submodule.span_int_eq_addSubgroupClosure _).le h2)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 hx
  simp only [Set.mem_ofPred_eq] at hf
  choose s t hst hf using hf
  exact ⟨s, t, hst, Finset.prod_congr rfl fun i _ => hf i⟩

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

private theorem idealBound_12 : colLeSpan A ≤ colLeSpan A * colLeSpan A ⊔ Ideal.span {(p : monoidAlgebraColIdentity A)} := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (colIdentity a) (colIdentity b)
  obtain ⟨r', hr'⟩ := exists_add_pow_prime_eq hp (matrixInProof_73 a b) (colIdentity (a + b))
  rw [show matrixInProof_73 a b + colIdentity (a + b) = colIdentity a + colIdentity b from sub_add_cancel _ _] at hr'
  have e : matrixInProof_73 (frobenius A p a) (frobenius A p b) = matrixInProof_73 a b * matrixInProof_73 a b * matrixInProof_73 a b ^ (p - 2) +
      p * (matrixInProof_73 a b * colIdentity (a + b) * r' - colIdentity a * colIdentity b * r) := by
    rw [← sq, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    show colIdentity _ + colIdentity _ - colIdentity _ = _
    rw [frobenius_def, frobenius_def, ← add_pow_char, colIdentityIdentity_2, colIdentityIdentity_2, colIdentityIdentity_2]
    linear_combination hr' - hr
  rw [e]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (matrixMembership_8 a b)
    (matrixMembership_8 a b)))) (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))

private theorem idealBound_11 (n : ℕ) : colLeSpan A ≤ colLeSpan A ^ n ⊔ Ideal.span {(p : monoidAlgebraColIdentity A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBound_12 p).trans (sup_le ((Ideal.mul_mono_right ih).trans ?_) le_sup_right)
    rw [Ideal.mul_sup, pow_succ']
    exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

omit [CharP A p] [PerfectRing A p] in
private theorem aevalIdentityEqMatrix (χ : monoidAlgebraColIdentity A) : (aevalIdentity_4 p A χ).coeff 0 = ev A χ := by
  have : WittVector.constantCoeff.toIntAlgHom.comp (aevalIdentity_4 p A) = ev A :=
    MonoidAlgebra.algHom_ext (fun t => by
      simp [aevalIdentity_4, ev, MonoidAlgebra.lift_single, WittVector.teichmuller_coeff_zero])
      (Subsingleton.elim _ _)
  exact AlgHom.congr_fun this χ

private theorem wittVectorDvdAevalIdentity {n : ℕ} {χ : monoidAlgebraColIdentity A} (h : χ ∈ colLeSpan A ^ n) :
    (p : WittVector p A) ^ n ∣ aevalIdentity_4 p A χ := by
  have hle : (colLeSpan A).map (aevalIdentity_4 p A) ≤ Ideal.span {(p : WittVector p A)} :=
    Ideal.map_le_of_le_comap <| Ideal.span_le.2 fun _ ⟨s, t, e⟩ => by
      rw [e, SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        aevalIdentityEqMatrix]
      simp [matrixInProof_73, subringMembership_26]
  have := Ideal.pow_right_mono hle n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h :
    aevalIdentity_4 p A χ ∈ (colLeSpan A).map (aevalIdentity_4 p A) ^ n)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

private theorem powMembership_8 {n : ℕ} {χ : monoidAlgebraColIdentity A} (h : (p : WittVector p A) ^ n ∣ aevalIdentity_4 p A χ) :
    χ ∈ colLeSpan A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hP : (p : monoidAlgebraColIdentity A) ∈ colLeSpan A := keyIdealMem_2 (by simp)
    have h1 : χ ∈ colLeSpan A := keyIdealMem_2 <| by
      rw [← aevalIdentityEqMatrix p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 (idealBound_11 p (n + 1) h1)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    refine add_mem ha ?_
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih ?_) hP
    rw [map_add] at h
    obtain ⟨c, hc⟩ := (dvd_add_right (wittVectorDvdAevalIdentity p ha)).1 h
    rw [map_mul, map_natCast, pow_succ] at hc
    exact ⟨c, sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination hc))⟩

variable {p}

private theorem wittVectorIdentity_42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
      map_neg WittVector.constantCoeff, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  ext k
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← map_pow, hodd.pow.neg_one_pow, hodd.pow.neg_one_pow, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h2
  exact h2 k k.lt_succ_self

def colIdentityCoeff (n : ℕ) (h : ℤ) (ξ : WittVector p A) : monoidAlgebraColIdentity A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) •
    (colIdentity (ξ.coeff j ^ p ^ (n - 1 - j)) - colIdentity (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh

private theorem wittVectorDvdAevalIdentity_2 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    aevalIdentity_4 p A (colIdentityCoeff n h ξ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  have h3 : (p : WittVector p A) ^ n ∣ ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
    rcases n with _ | m
    · simp
    rw [← dvd_neg, neg_sub, Nat.add_sub_cancel]
    convert WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (p := p) (R := A)
      ((WittVector.frobenius ^ m : WittVector p A →+* WittVector p A) ξ) m using 2
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [RingHom.coe_pow, WittVector.iterate_frobenius_coeff, ← iterateFrobeniusEquiv_symm,
      RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)]
  have hneg (x : A) : WittVector.teichmuller p (-x) = -WittVector.teichmuller p x := by
    rw [neg_eq_neg_one_mul, map_mul, wittVectorIdentity_42 hp, neg_one_mul]
  have h2 : (p : WittVector p A) ^ n ∣ 2 * h - 1 := by
    simpa using map_dvd (Int.castRingHom (WittVector p A)) hh.symm.dvd
  have h1 : aevalIdentity_4 p A (colIdentityCoeff n h ξ) = 2 * h * ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) := by
    simp only [colIdentityCoeff, map_sum, zsmul_eq_mul, map_sub, map_mul, map_intCast, aevalIdentityEqWittVector, hneg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h1, show ∀ S x : WittVector p A, 2 * (h : WittVector p A) * S - x = (2 * h - 1) * S + (S - x)
    from fun _ _ => by ring]
  exact (h2.mul_right _).add h3

theorem addMemPow (ξ ε : WittVector p A) :
    colIdentityCoeff n h (ξ + ε) - (colIdentityCoeff n h ξ + colIdentityCoeff n h ε) ∈ colLeSpan A ^ n := by
  refine powMembership_8 p ?_
  have := (wittVectorDvdAevalIdentity_2 hp hh (ξ + ε)).sub
    ((wittVectorDvdAevalIdentity_2 hp hh ξ).add (wittVectorDvdAevalIdentity_2 hp hh ε))
  rw [map_add] at this
  convert this using 1
  simp only [map_sub, map_add]
  ring

theorem wittVectorMemPow (z : ℤ) : colIdentityCoeff n h (z : WittVector p A) - z • colIdentity 1 ∈ colLeSpan A ^ n := by
  refine powMembership_8 p ?_
  rw [map_sub, map_zsmul, aevalIdentityEqWittVector, map_one, zsmul_one]
  simpa using wittVectorDvdAevalIdentity_2 hp hh (z : WittVector p A)

end ArithmeticProofFramework.PrimePowerModules
