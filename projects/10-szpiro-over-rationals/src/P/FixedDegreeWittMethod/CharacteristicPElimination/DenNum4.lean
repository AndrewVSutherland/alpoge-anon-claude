module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem aMemSubmoduleDep_3 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixCoeffCarrier K n ι} (h : A ∈ submoduleDep p _ K ω x)
    (hxy : x ≤ y) : A ∈ submoduleDep p _ K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hxy

private theorem prodMemSubmoduleDep_12 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatrixCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ submoduleDep p _ K ω (d i)) : ∏ i ∈ s, A i ∈ submoduleDep p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemDep (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem mulMemSubmoduleDep_9 {ι : Type} {M : Submodule K (MatrixCoeffCarrier K n ι)} {c c' : ℝ} {x y : MatrixCoeffCarrier K n ι}
    (hx : x ∈ M * submoduleDep p _ K 1 c) (hy : y ∈ submoduleDep p _ K 1 c') : x * y ∈ M * submoduleDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mulMemDep hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

private theorem submoduleBound_94 {ι κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : submoduleInProof_15 p K n b r * submoduleDep p _ K 1 c ≤ submoduleInProof_15 p K n k r * submoduleDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => aMemSubmoduleDep_3 h (by exact_mod_cast hb)))
    fun _ h => aMemSubmoduleDep_3 h hc

private theorem submoduleDepBound_23 {ι κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (t : ℝ) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : maximalIdealIdentity p K n t b r * submoduleDep p _ K 1 c ≤ maximalIdealIdentity p K n t k r * submoduleDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => aMemSubmoduleDep_3 h (by exact_mod_cast hb)))
    fun _ h => aMemSubmoduleDep_3 h hc

private def isOfFinOrderEqValuationIdentity {ι : Type} (l : ι) (j : ℕ) (h : j < n) : elimInr fun _ : ι => n := ⟨(l, j), h⟩

private theorem aevalIdentityMemSubmoduleDep_4 {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalIdentity p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1) ∈ submoduleDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = (X (isOfFinOrderEqValuationIdentity l 0 hn) : MatrixCoeffCarrier K n ι) := dif_pos hn
  rw [hu, X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natDegreeBound, isOfFinOrderEqValuationIdentity, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

private theorem aevalIdentityIdentity_100 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aevalIdentity p (fun _ : α => n) K a).coeff j) =
      (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = X (isOfFinOrderEqValuationIdentity a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

private def wittVector_113 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

private theorem wittVectorEqCoeff_43 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_113 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

private theorem denSubmoduleDep_6 [CharP K p] {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) : aevalIdentityInl p K n (β := β) den ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 N := by
  have key : aevalIdentityInl p K n (β := β) den = ((wittVector_113 p n (MatrixCoeffCarrier K n (α ⊕ β))).comp
      (mvPolynomialWittVector p K fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, mvPolynomialWittVector, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittVector_113 p n (MatrixCoeffCarrier K n (α ⊕ β))).comp (WittVector.map (algebraMap K (MatrixCoeffCarrier K n (α ⊕ β)))))
      (den.coeff m) = algebraMap K (MatrixCoeffCarrier K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, wittVectorEqCoeff_43, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aMemSubmoduleDep_3 (prodMemSubmoduleDep_12 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => powMemDep (aevalIdentityMemSubmoduleDep_4 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

theorem denNum_10 : PrimeCharPCondition_91 := by
  intro n k θ a p _ K _ _ α β _ _ den num T P R u₀ _ hGGIndepHspanHsize denNum_19 hn hθ hden hnum _ spec hP hR hV E k' hE hk' X hX
  obtain ⟨c, rfl⟩ : ∃ c, θ = c + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + (c + 1)) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n * (b - (c + 1)) * (c + 1) := ⟨_, rfl⟩
  have hloc : arithmeticSubmoduleMatrix_14 n k (c + 1) a = n * b * (c + 1) := by rw [arithmeticSubmoduleMatrix_14, hb]
  have hdegImpl : arithmeticSubmoduleMatrix_6 n k (c + 1) a =
      (k + 2) * (b * (n * k + 1)) + a + (a + (c + 1)) * k + (n * k + k + 2) * (c + 1) := by rw [arithmeticSubmoduleMatrix_6, hb]
  rw [hdegImpl] at hk'
  have hBStrictBound : c + 1 ≤ b := by
    rw [hb]
    exact le_trans (Nat.le_add_left _ a) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hbc : b ≤ b * (n * k + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos _)
  have cardCondition_61 : e ≤ E := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
    rw [← hloc]
    exact hE
  have castHomIdentity : k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k = k * E := by
    have h1 : k * (n * (b - (c + 1))) * (c + 1) = k * e := by rw [he]; ring
    rw [h1, mul_comm (E - e) k, ← Nat.mul_add, Nat.add_sub_cancel' cardCondition_61]
  have h2 : (n * k + k + 2) * (c + 1) = (n * k + k + 1) * (c + 1) + (c + 1) := by ring
  have hU : aevalIdentityInl_2 p K n (β := β) u₀ ∈ submoduleDep p _ K 1 1 := aevalIdentityMemSubmoduleDep_4 (p := p) (K := K) hn (Sum.inl u₀ : α ⊕ β)
  have hDn : aevalIdentityInl p K n (β := β) den ∈ submoduleDep p _ K 1 k := denSubmoduleDep_6 hn hden
  have hpullImpl : aevalIdentityInl_2 p K n (β := β) u₀ = pull p K n Sum.inl ((aevalIdentity p (fun _ : α => n) K u₀).coeff 0 ^ p ^ (n - 1)) := by
    show (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1) = _
    rw [map_pow, aevalIdentityIdentity_100]
  have hg : (mvPolynomialWittVector p K (aevalIdentity p (fun _ : α ⊕ β => n) K) (MvPolynomial.X (Sum.inl u₀))).coeff 0 ^ p ^ (n - 1) =
      aevalIdentityInl_2 p K n (β := β) u₀ := by
    show _ = (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1)
    rw [mvPolynomialWittVector, eval₂Hom_X']
  have hEvalConditionDen : EvalCondition p K n den num
      (P ^ (a + (c + 1)) - aevalIdentityInl_2 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero] at h
    simp only [map_sub, map_mul, map_pow, h, mul_pow, sub_self]
  have hNatDegreeIdentity_7 : P ^ (a + (c + 1)) - aevalIdentityInl_2 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)) ∈
      submoduleDep p _ K 1 (b : ℝ) := by
    have h1 : (a + (c + 1)) * k ≤ b := by rw [hb]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h3 : (a + (c + 1)) * 1 + (a + (c + 1)) * k ≤ b := le_of_eq (by rw [hb]; ring)
    refine sub_mem (aMemSubmoduleDep_3 (powMemDep hP _) ?_) (aMemSubmoduleDep_3 (mulMemDep (powMemDep hU _) (powMemDep hR _)) ?_)
    · exact_mod_cast h1
    · exact_mod_cast h3
  have dvdRefl : T (P ^ (a + (c + 1)) - aevalIdentityInl_2 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) =
      T (P ^ (a + (c + 1))) - aevalIdentityInl_2 p K n (β := β) u₀ ^ (a + (c + 1)) * T (R ^ (a + (c + 1))) := by
    rw [map_sub, hpullImpl, ← map_pow (pull p K n (Sum.inl : α → α ⊕ β)), spec.pull]
  have coefficientNormInProof := spec.maximalIdealIdentity b _ hBStrictBound hNatDegreeIdentity_7 hEvalConditionDen
  have hRelIdentity_5 : aevalIdentityInl p K n (β := β) den ^ (n * (b - (c + 1))) *
      T (P ^ (a + (c + 1)) - aevalIdentityInl_2 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) - 0 * 0 ∈
      maximalIdealIdentity p K n ((c + 1 : ℕ) : ℝ) (b * (n * k + 1)) (rel p K n den num) *
        submoduleDep p _ K 1 ((b * (n * k + 1) : ℕ) : ℝ) := by
    rw [mul_zero, sub_zero]
    exact submoduleDepBound_23 _ _ hbc (by exact_mod_cast (le_of_eq (by ring) : b + n * k * b ≤ b * (n * k + 1))) coefficientNormInProof
  have hW := spec.deg 1 1 _ (R ^ (a + (c + 1))) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) (powMemDep hR _)
  have gen : ∀ I : ProjectiveVarietiesCondition fun _ : α ⊕ β => n, asIdealEqP p 1 I ≤ ((c + 1 : ℕ) : ℝ) - 1 →
      ∃ B ∈ submoduleDep p _ K 1 k', aevalIdentityInl_2 p K n (β := β) u₀ ^ a * B ∈ submoduleDep p _ K 1 k' ∧
        aevalIdentityInl p K n (β := β) den ^ E * (D p K I (T (P ^ (a + (c + 1)))) - aevalIdentityInl_2 p K n (β := β) u₀ ^ a * B) ∈
          submoduleInProof_15 p K n k' (rel p K n den num) * submoduleDep p _ K 1 k' := by
    intro I hI
    have hIc : asIdealEqP p 1 I ≤ (c : ℝ) := by push_cast at hI; linarith
    have hAddIdentity_309 : asIdealEqP p 1 I < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC := denNum_19 hGGIndepHspanHsize p K n α β den num k (n * (b - (c + 1))) c (b * (n * k + 1)) _ 0 0 I hn hden hnum
      (zero_mem _) hRelIdentity_5 hIc
    have hC' := (mul_le_mul' (sup_le (show Submodule.span K _ ≤ submoduleInProof_15 p K n (b * (n * k + 1)) (rel p K n den num) by
      rw [Submodule.span_le]
      rintro x ⟨I', -, rfl⟩
      rw [map_zero]
      exact zero_mem _) le_rfl) le_rfl) hC
    obtain ⟨-, hAlgebraMapIdentity_8⟩ := (hGGIndepHspanHsize p K n).2.2.1 (MvPolynomial.X (Sum.inl u₀) : MvPolynomial (α ⊕ β) (WittVector p K)) 1
      (c + 1) (T (R ^ (a + (c + 1)))) I hn (totalDegree_X _).le hAddIdentity_309
    have h3 := hAlgebraMapIdentity_8 a _ hW
    rw [hg] at h3
    obtain ⟨B, hB, hBeq⟩ := Submodule.mem_span_singleton_mul.1 h3
    have topInProof_63 : (a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1) ≤ k' := by omega
    refine ⟨B, aMemSubmoduleDep_3 hB (by exact_mod_cast topInProof_63), aMemSubmoduleDep_3 (mulMemDep (powMemDep hU a) hB) ?_, ?_⟩
    · have h4 : a * 1 + ((a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1)) ≤ k' := by omega
      exact_mod_cast h4
    have hX : D p K I (T (P ^ (a + (c + 1)))) - aevalIdentityInl_2 p K n (β := β) u₀ ^ a * B =
        D p K I (T (P ^ (a + (c + 1)) - aevalIdentityInl_2 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)))) := by
      rw [hBeq, dvdRefl, map_sub]
    have hsplit : ∀ Y : MatrixCoeffCarrier K n (α ⊕ β), aevalIdentityInl p K n (β := β) den ^ E * Y =
        aevalIdentityInl p K n (β := β) den ^ (n * (b - (c + 1)) * (c + 1)) * Y * aevalIdentityInl p K n (β := β) den ^ (E - e) := by
      intro Y
      rw [he] at cardCondition_61 ⊢
      rw [mul_comm _ (aevalIdentityInl p K n (β := β) den ^ (E - _)), ← mul_assoc, ← pow_add, Nat.sub_add_cancel cardCondition_61]
    rw [hX, hsplit]
    have h5 : (k + 2) * (b * (n * k + 1)) + k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k ≤ k' := by
      rw [add_assoc, castHomIdentity]
      exact le_trans (by omega) hk'
    have hbkImpl : b * (n * k + 1) ≤ k' :=
      le_trans (Nat.le_mul_of_pos_left (b * (n * k + 1)) (by omega : 0 < k + 2)) (le_trans (by omega) hk')
    refine submoduleBound_94 _ hbkImpl ?_ (mulMemSubmoduleDep_9 hC' (powMemDep hDn _))
    exact_mod_cast h5
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    exact gen I hI
  | zero =>
    refine ⟨0, zero_mem _, by rw [mul_zero]; exact zero_mem _, ?_⟩
    rw [mul_zero, sub_zero, mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨B₁, hB₁, hU₁, h₁⟩ := hx
    obtain ⟨B₂, hB₂, hU₂, h₂⟩ := hy
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, by rw [mul_add]; exact add_mem hU₁ hU₂, ?_⟩
    have e' : aevalIdentityInl p K n (β := β) den ^ E * (x + y - aevalIdentityInl_2 p K n (β := β) u₀ ^ a * (B₁ + B₂)) =
        aevalIdentityInl p K n (β := β) den ^ E * (x - aevalIdentityInl_2 p K n (β := β) u₀ ^ a * B₁) +
          aevalIdentityInl p K n (β := β) den ^ E * (y - aevalIdentityInl_2 p K n (β := β) u₀ ^ a * B₂) := by ring
    rw [e']
    exact add_mem h₁ h₂
  | smul r x _ hx =>
    obtain ⟨B, hB, hU', h⟩ := hx
    refine ⟨r • B, Submodule.smul_mem _ r hB, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU', ?_⟩
    rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ r h

end Arithmetic.WittVectorMethod.CharPElimination
