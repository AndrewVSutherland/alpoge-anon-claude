module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open Polynomial

theorem finsuppEqAdd_12 (α β : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt α β) d = d 0 * α + d 1 * β := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic.Roth.wt]

theorem finsuppIdentity_54 (β : ℤ) (d : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

theorem detIsWeightedHomogeneous {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ) (e : ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - e * ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - e * ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - e * ((τ i : ℕ) : ℤ)) = ∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum

theorem mIdentity_5 {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (β D : ℤ)
    (hβ : β ≠ 0) (hq : q.IsWeightedHomogeneous (fun _ => β) D) :
    ∃ d, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff d ∧ ∀ d', q.coeff d' ≠ 0 → d' = d := by
  have huniq : ∀ d d', q.coeff d ≠ 0 → q.coeff d' ≠ 0 → d' = d := by
    intro d d' h h'
    have hw : ∀ d : Fin 1 →₀ ℕ, Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β :=
      fun d => finsuppIdentity_54 β d
    have e1 := hq h
    have e2 := hq h'
    rw [hw] at e1 e2
    have e3Impl : ((d' 0 : ℕ) : ℤ) = ((d 0 : ℕ) : ℤ) := mul_right_cancel₀ hβ (e2.trans e1.symm)
    exact Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact_mod_cast e3Impl
  by_cases hq0Impl : q = 0
  · exact ⟨0, by simp [hq0Impl], fun d' h => by simp [hq0Impl] at h⟩
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hq0Impl
  refine ⟨d, ?_, fun d' h' => huniq d d' hd h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single d (fun d' hd' hNeInProof => ?_) (fun hd' => ?_)
  · exact absurd (huniq d d' hd (MvPolynomial.mem_support_iff.mp hd')) hNeInProof
  · exact absurd (MvPolynomial.mem_support_iff.mpr hd) hd'

theorem mvPolynomialIdentity_137 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem squarefreeInProof_3 {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem mvPolynomialDvdF {R : Type*} [CommRing R] (i : Fin 2) (k : ℕ) (f : MvPolynomial (Fin 2) R)
    (h : ∀ d ∈ f.support, k ≤ d i) : MvPolynomial.X i ^ k ∣ f := by
  rw [f.as_sum]
  refine Finset.dvd_sum fun d hd => ⟨MvPolynomial.monomial (d - Finsupp.single i k) (f.coeff d), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (h d hd))]

theorem derivativeEqNatDegree_2 {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _


theorem resultantGt {R : Type*} [CommRing R] (f g : Polynomial (MvPolynomial (Fin 1) R))
    (β a differentiableOnGtEval dg : ℤ) (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ => β) (differentiableOnGtEval - a * k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ => β) (dg - a * k)) :
    ∃ D, (resultant f g m n).IsWeightedHomogeneous (fun _ => β) D := by
  refine ⟨∑ j, (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ))
      (fun j : Fin n => differentiableOnGtEval + a * ((j : ℕ) : ℤ)) j : ℤ) - a * ∑ i : Fin (m + n), ((i : ℕ) : ℤ), ?_⟩
  rw [resultant]
  refine detIsWeightedHomogeneous (sylvester f g m n) (fun _ => β)
    (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ)) (fun j : Fin n => differentiableOnGtEval + a * ((j : ℕ) : ℤ))) a ?_
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have hk := hg ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have hk := hf ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim


theorem natDegreeBound_7 {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f : B[X]) : ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) → f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have hq0Impl : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with hq1Impl | hq1Impl
      · have e : g1 * A = a * C' := mul_left_cancel₀ hq0Impl (by linear_combination hgA)
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul hq0Impl ha, hq1Impl, zero_add]
        exact this
      · exact (hpr q hq hq1Impl (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := mul_left_cancel₀ hq0Impl (by linear_combination hgA)
      have := ih g A1 C' e hA1 ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul hq0Impl ha, natDegree_mul hq0Impl hA1]
      omega

theorem derivativeMulHdf {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X])
    (hf : Squarefree f) (h : B[X]) (hh : Prime h) (h1 : 0 < h.natDegree) (hdfImpl : h ∣ f)
    (hdfImpl_2 : h ∣ derivative f) : False := by
  obtain ⟨q, rfl⟩ := hdfImpl
  rw [derivative_mul] at hdfImpl_2
  have h2 : h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp hdfImpl_2
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have hd0Impl : derivative h ≠ 0 := by
      intro h0
      have := derivativeEqNatDegree_2 h
      rw [h0, natDegree_zero] at this
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 hd0Impl
    rw [derivativeEqNatDegree_2] at this
    omega
  · obtain ⟨s, rfl⟩ := h3; exact hh.not_unit (hf h ⟨s, by ring⟩)

theorem resultantNeZero_4 {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hd0Impl : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hdegImpl : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hd0Impl
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have hNatDegreeEqBy : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hd0Impl ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, singleIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hc2Impl, evalIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set b0Impl := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hOneLeC_3 : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hC2NeNonZeroDivisors : c2 ≠ 0 := nonZeroDivisors.ne_zero hc2Impl
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [singleIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb' : map ι b0Impl = C (ι c2) * b' := by
    rw [evalIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key : g * (C c2 * a0) = f * (C c1 * b0Impl) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have hOneLeInvIdentity : ι c1 ≠ 0 := fun h => hOneLeC_3 (inj (h.trans (map_zero ι).symm))
  have hSubringIdentityNeRoot : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hOneLeInvIdentity) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hC2NeNonZeroDivisors) hSubringIdentityNeRoot
  have hle := natDegreeBound_7 f g (C c2 * a0) (C c1 * b0Impl) key hα hf hfg
  rw [natDegree_C_mul hC2NeNonZeroDivisors, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hOneLeInvIdentity] at hle
  omega


theorem degreeOfEqZero (α β δ : ℕ) (H : ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hδ : β < δ) (hiso : Ψ.IsWeightedHomogeneous (Arithmetic.Roth.wt α β) δ)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ)) (hH : ∀ d, |Ψ.coeff d| ≤ H) :
    ∃ c : ℤ, c ≠ 0 ∧ |c| ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) ∧
      ∀ (K : Type) [Field K] (φ : ℤ →+* K), φ c ≠ 0 →
        MvPolynomial.map φ Ψ ≠ 0 ∧
          ∀ x : MvPolynomial (Fin 2) K, x * x ∣ MvPolynomial.map φ Ψ → x.degreeOf 0 = 0 := by
  classical
  have hXIdentity_4 : Ψ ≠ 0 := by rintro rfl; exact hsq.ne_zero (map_zero _)
  have expInProof_149 : 1 ≤ H := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hXIdentity_4; exact le_trans (Int.one_le_abs hd) (hH d)
  set P := MvPolynomial.finSuccEquiv ℤ 1 Ψ with hPdef
  have hMinpolyIdentity_6 : P.natDegree = Ψ.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Ψ
  have hwt : ∀ d, Ψ.coeff d ≠ 0 → d 0 * α + d 1 * β = δ := by
    intro d hd; have := hiso hd; rwa [finsuppEqAdd_12] at this
  have hMinEqMinLeLeft : P.natDegree ≤ δ := by
    rw [hMinpolyIdentity_6, MvPolynomial.degreeOf_le_iff]
    intro d hd
    have := hwt d (MvPolynomial.mem_support_iff.mp hd)
    nlinarith
  have hm1 : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : Ψ.degreeOf 0 ≤ 0 := by omega
    rw [MvPolynomial.degreeOf_le_iff] at h0
    have h2 : MvPolynomial.X (1 : Fin 2) ^ 2 ∣ Ψ := by
      refine mvPolynomialDvdF 1 2 Ψ fun d hd => ?_
      have e := hwt d (MvPolynomial.mem_support_iff.mp hd)
      have e0 : d 0 = 0 := by have := h0 d hd; omega
      rw [e0, zero_mul, zero_add] at e
      by_contra hc
      have h3 : d 1 ≤ 1 := by omega
      have h4 : d 1 * β ≤ β := by nlinarith
      omega
    have h3 := map_dvd (MvPolynomial.map (Int.castRingHom ℚ)) h2; rw [map_pow, MvPolynomial.map_X, pow_two] at h3
    have hu := (hsq _ h3).map (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ))
    rw [MvPolynomial.eval_X] at hu; exact not_isUnit_zero hu
  have hPc : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ)) ((δ : ℤ) - α * k) := by
    intro k d hd
    rw [hPdef, MvPolynomial.finSuccEquiv_coeff_coeff] at hd
    have e := hwt _ hd
    have c0 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 0 = k := Finsupp.cons_zero k d
    have c1 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 1 = d 0 := Finsupp.cons_succ 0 k d
    rw [c0, c1] at e
    rw [finsuppIdentity_54]
    have e' : ((k * α + d 0 * β : ℕ) : ℤ) = δ := by exact_mod_cast e
    push_cast at e'
    linarith
  have hCoeffIdentity_9 : ∀ k : ℕ, ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ))
      (((δ : ℤ) - α) - α * k) := by
    intro k d hd
    rw [coeff_derivative] at hd
    have hd' : (P.coeff (k + 1)).coeff d ≠ 0 := by
      intro h0; apply hd
      rw [show ((k : MvPolynomial (Fin 1) ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        mul_comm, MvPolynomial.coeff_C_mul, h0, mul_zero]
    rw [hPc (k + 1) hd']
    push_cast; ring
  have hm' : (derivative P).natDegree = P.natDegree - 1 := derivativeEqNatDegree_2 P
  set m := P.natDegree with hMEqAdd
  set r := resultant P (derivative P) m (m - 1) with maxInProof_116
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant (m := m) (n := m - 1) P (derivative P)
    le_rfl hm'.le (Or.inl (by omega))
  obtain ⟨KillKillData, hResultantGtDerivative⟩ := resultantGt P (derivative P) β α δ (δ - α) m (m - 1) hPc hCoeffIdentity_9
  have filterInProof_54 : (β : ℤ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hr0 : r ≠ 0 := by
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin 1) (Int.castRingHom ℚ)) :=
      MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    set Q := MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) Ψ)
    have hQP : Q = P.map (MvPolynomial.map (Int.castRingHom ℚ)) := mvPolynomialIdentity_137 _ _
    have hSquarefreeEqBy : Squarefree Q := squarefreeInProof_3 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
    have hDegreeEqWithBot : Q.natDegree = m := by rw [hQP]; exact natDegree_map_eq_of_injective hinj P
    have hDerivativeIdentity_9 : (derivative Q).natDegree = m - 1 := by rw [derivativeEqNatDegree_2, hDegreeEqWithBot]
    have hNeInProof := resultantNeZero_4 hSquarefreeEqBy.ne_zero
      (fun h hh h1 hf hg => derivativeMulHdf Q hSquarefreeEqBy h hh h1 hf hg)
    intro hr; apply hNeInProof
    have e : resultant Q (derivative Q) = MvPolynomial.map (Int.castRingHom ℚ) r := by
      rw [maxInProof_116, ← resultant_map_map, ← Polynomial.derivative_map, ← hQP, hDegreeEqWithBot, hDerivativeIdentity_9]
    rw [e, hr, map_zero]
  obtain ⟨d0, hd0Impl, hMIdentity_7⟩ := mIdentity_5 r β KillKillData filterInProof_54 hResultantGtDerivative
  have hc0 : r.coeff d0 ≠ 0 := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rwa [← hMIdentity_7 d hd]
  refine ⟨MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r, by rw [hd0Impl]; exact hc0, ?_, ?_⟩
  · have hres : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r =
        resultant (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
          ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) := by
      rw [maxInProof_116, resultant_map_map]
    have hδ1 : (1 : ℤ) ≤ δ := by exact_mod_cast (hm1.trans hMinEqMinLeLeft)
    have hMvPolynomialEqBy_30 : ∀ k, |(P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ H := by
      intro k
      rw [coeff_map]
      obtain ⟨d, hd, -⟩ := mIdentity_5 (P.coeff k) β _ filterInProof_54 (hPc k)
      rw [hd, hPdef, MvPolynomial.finSuccEquiv_coeff_coeff]
      exact hH _
    have hDerivativeEqBy_7 : ∀ k, |((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ δ * H := by
      intro k
      rw [← Polynomial.derivative_map, coeff_derivative]
      by_cases hk : k + 1 ≤ m
      · rw [abs_mul]
        have h1 := hMvPolynomialEqBy_30 (k + 1)
        have h2 : |((k : ℤ) + 1)| ≤ δ := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (hk.trans hMinEqMinLeLeft)
        calc _ ≤ H * δ := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
          _ = δ * H := mul_comm _ _
      · rw [coeff_eq_zero_of_natDegree_lt, zero_mul, abs_zero]
        · positivity
        · calc (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).natDegree ≤ m := natDegree_map_le
            _ < k + 1 := by omega
    have hRestrictDegreeIdentity : H ≤ δ * H := by nlinarith
    have hNormLeX : ∀ i j, AbsoluteValue.abs (sylvester (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
        ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) i j) ≤ δ * H := by
      intro i j
      rw [AbsoluteValue.abs_apply]
      induction j using Fin.addCases with
      | left j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
        exacts [hDerivativeEqBy_7 _, by rw [abs_zero]; positivity]
      | right j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
        exacts [(hMvPolynomialEqBy_30 _).trans hRestrictDegreeIdentity, by rw [abs_zero]; positivity]
    have hdetImpl := Matrix.det_le hNormLeX
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hdetImpl
    rw [hres, resultant]
    have hN : m + (m - 1) ≤ 2 * δ := by omega
    have hfac : (((m + (m - 1)).factorial : ℕ) : ℤ) ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) := by
      have h1 := Nat.factorial_le_pow (m + (m - 1))
      have h2 : (m + (m - 1)) ^ (m + (m - 1)) ≤ (2 * δ) ^ (m + (m - 1)) := Nat.pow_le_pow_left hN _
      exact_mod_cast h1.trans h2
    calc _ ≤ (((m + (m - 1)).factorial : ℕ) : ℤ) * ((δ : ℤ) * H) ^ (m + (m - 1)) := hdetImpl
      _ ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) * ((δ : ℤ) * H) ^ (m + (m - 1)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 * (δ : ℤ) ^ 2 * H) ^ (m + (m - 1)) := by rw [← mul_pow]; ring
      _ ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) := pow_le_pow_right₀ (by nlinarith) hN
  · intro K _ φ hφ
    have hNormLeK : MvPolynomial.map φ r ≠ 0 := by
      intro h0
      apply hφ
      have := congrArg (fun t : MvPolynomial (Fin 1) K => t.coeff d0) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      rw [hd0Impl]; exact this
    have hPK : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) = P.map (MvPolynomial.map φ) :=
      mvPolynomialIdentity_137 _ _
    have hPolynomialIdentity_65 := congrArg (Polynomial.map (MvPolynomial.map (σ := Fin 1) φ)) hAB
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← hPK] at hPolynomialIdentity_65
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · rw [h0, map_zero, derivative_zero, zero_mul, zero_mul, add_zero] at hPolynomialIdentity_65; exact hNormLeK (Polynomial.C_eq_zero.mp hPolynomialIdentity_65.symm)
    · have hx' : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣
          MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) := by
        have := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
        rwa [map_mul] at this
      obtain ⟨q, hq⟩ := hx'
      have hd1Impl : MvPolynomial.finSuccEquiv K 1 x ∣ MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) :=
        ⟨MvPolynomial.finSuccEquiv K 1 x * q, by rw [hq]; ring⟩
      have hd2Impl : MvPolynomial.finSuccEquiv K 1 x ∣
          derivative (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ)) := by
        rw [hq, mul_assoc, derivative_mul]
        exact dvd_add ((dvd_mul_right _ q).mul_left _) (dvd_mul_right _ _)
      have hMvPolynomialIdentity_5 : MvPolynomial.finSuccEquiv K 1 x ∣ C (MvPolynomial.map φ r) := by
        rw [← hPolynomialIdentity_65]
        exact dvd_add (hd1Impl.mul_right _) (hd2Impl.mul_right _)
      have := natDegree_le_of_dvd hMvPolynomialIdentity_5 (C_ne_zero.mpr hNormLeK)
      rw [natDegree_C, MvPolynomial.natDegree_finSuccEquiv] at this
      omega


theorem zDivisibility_3 (p : ℕ) [Fact p.Prime] (z : ℤ) (h : Int.castRingHom (intermediateFieldAlgebraicClosure p) z = 0) :
    (p : ℤ) ∣ z := by
  have h2 : algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) (z : ZMod p) = 0 := by rw [map_intCast]; simpa using h
  rw [map_eq_zero_iff _ (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h2

theorem squarefreePullNeZero (dvdMulOfDvdRight : MvPolynomialDataCondition_2) : MvPolynomialDataCondition_10 := by
  intro a b δ Φ hD
  classical
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by rintro rfl; exact hD.squarefreePull.ne_zero (map_zero _)
  set Lint : ℤ := ∑ d ∈ Φ.support, |Φ.coeff d| with hIntervalIntegrableEqBy
  have hH : ∀ d, |Φ.coeff d| ≤ Lint := by
    intro d
    by_cases hd : d ∈ Φ.support
    · exact Finset.single_le_sum (f := fun d => |Φ.coeff d|) (fun _ _ => abs_nonneg _) hd
    · rw [show Φ.coeff d = 0 by by_contra h; exact hd (MvPolynomial.mem_support_iff.mpr h), abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLintEqBy : 1 ≤ Lint := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp mvPowerSeriesConstantCoeff_4; exact le_trans (Int.one_le_abs hd) (hH d)
  have hLc : IsOpenIsConnectedCondition Φ = (Lint : ℝ) := by simp [Arithmetic.Roth.IsOpenIsConnectedCondition, hIntervalIntegrableEqBy, Int.cast_sum, Int.cast_abs]
  have hb0Impl : 0 < b := lt_of_lt_of_le hD.pos hD.le
  set equivPerm : Fin 2 ≃ Fin 2 := Equiv.swap 0 1 with hMulMemAdjoin
  set Ψ := MvPolynomial.rename equivPerm Φ with hΨ
  have hFinsuppIdentity_11 : ∀ d : Fin 2 →₀ ℕ, Finsupp.mapDomain equivPerm (Finsupp.mapDomain equivPerm d) = d := by
    intro d
    rw [← Finsupp.mapDomain_comp]
    have hidImpl : (equivPerm ∘ equivPerm : Fin 2 → Fin 2) = id := by funext i; simp [hMulMemAdjoin]
    rw [hidImpl, Finsupp.mapDomain_id]
  have hCoeffIdentity_70 : ∀ d, Ψ.coeff d = Φ.coeff (Finsupp.mapDomain equivPerm d) := by
    intro d
    conv_lhs => rw [← hFinsuppIdentity_11 d]
    exact MvPolynomial.coeff_rename_mapDomain _ equivPerm.injective _ _
  have hEquivPermIdentity_12 : equivPerm 1 = 0 := by simp [hMulMemAdjoin]
  have hEquivPermIdentity_9 : equivPerm 0 = 1 := by simp [hMulMemAdjoin]
  have hFinsuppIdentity_9 : ∀ (d : Fin 2 →₀ ℕ) (i : Fin 2), (Finsupp.mapDomain equivPerm d) (equivPerm i) = d i := by
    intro d i
    first
      | exact Finsupp.mapDomain_apply (f := ⇑equivPerm) equivPerm.injective d i
      | exact Finsupp.mapDomain_apply equivPerm.injective d i
      | (rw [Finsupp.mapDomain_equiv_apply]; simp)
  have hFinsuppIdentity_15 : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain equivPerm d) 0 = d 1 := fun d => by rw [← hEquivPermIdentity_12]; exact hFinsuppIdentity_9 d 1
  have hFinsuppIdentity_10 : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain equivPerm d) 1 = d 0 := fun d => by rw [← hEquivPermIdentity_9]; exact hFinsuppIdentity_9 d 0
  have hIsWeightedHomogeneousEqBy_2 : Ψ.IsWeightedHomogeneous (Arithmetic.Roth.wt b a) δ := by
    intro d hd
    rw [hCoeffIdentity_70] at hd
    have h1 := hD.iso hd
    rw [finsuppEqAdd_12, hFinsuppIdentity_15, hFinsuppIdentity_10] at h1
    rw [finsuppEqAdd_12]
    linarith
  have hCoeffIdentity_94 : ∀ d, |Ψ.coeff d| ≤ Lint := fun d => by rw [hCoeffIdentity_70]; exact hH _
  have hSquarefreeEqBy_4 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [hΨ, MvPolynomial.map_rename]
    exact squarefreeInProof_3 (MvPolynomial.renameEquiv ℚ equivPerm).toRingEquiv hD.squarefreePull
  obtain ⟨c1, hc1, hSubalgebraBound_9, hAlgebraMapNeRoot_5⟩ := degreeOfEqZero a b δ Lint Φ hD.pos hb0Impl (by have := hD.factorialBound; omega)
    hD.iso hD.squarefreePull hH
  obtain ⟨c2, hc2Impl, hSubalgebraEqBy_3, hAddEqBy_69⟩ := degreeOfEqZero b a δ Lint Ψ hb0Impl hD.pos (by have := hD.factorialBound; omega)
    hIsWeightedHomogeneousEqBy_2 hSquarefreeEqBy_4 hCoeffIdentity_94
  obtain ⟨e, he0, getDInProof_2, hELeK⟩ : ∃ e : ℤ, e ≠ 0 ∧ |e| ≤ Lint ^ 2 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ e →
      ((a = 1 ∧ b = 1) ∨ (¬ (MvPolynomial.X 0 : intermediateFieldFrame p) ∣ castRingHomInProof p Φ ∧ ¬ (MvPolynomial.X 1 : intermediateFieldFrame p) ∣ castRingHomInProof p Φ)) := by
    by_cases hab : a = 1 ∧ b = 1
    · exact ⟨1, one_ne_zero, by rw [abs_one]; nlinarith, fun p _ _ => Or.inl hab⟩
    · obtain ⟨hClosedBallMembership, hX1⟩ := hD.adjoinMembership_2.resolve_left hab
      have hex : ∀ i : Fin 2, ¬ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ∣ Φ →
          ∃ d, Φ.coeff d ≠ 0 ∧ d i = 0 := by
        intro i hi
        by_contra hc
        push_neg at hc
        apply hi
        have := mvPolynomialDvdF i 1 Φ fun d hd =>
          Nat.one_le_iff_ne_zero.mpr (hc d (MvPolynomial.mem_support_iff.mp hd))
        rwa [pow_one] at this
      have hnd : ∀ (p : ℕ) [Fact p.Prime] (i : Fin 2) (d : Fin 2 →₀ ℕ), d i = 0 → ¬ (p : ℤ) ∣ Φ.coeff d →
          ¬ (MvPolynomial.X i : intermediateFieldFrame p) ∣ castRingHomInProof p Φ := by
        intro p _ i d hdi hp hdivImpl
        obtain ⟨q, hq⟩ := hdivImpl
        have h1 := congrArg (fun t : intermediateFieldFrame p => t.coeff d) hq
        simp only [MvPolynomial.coeff_X_mul'] at h1
        rw [if_neg (by simpa [Finsupp.mem_support_iff] using hdi)] at h1
        rw [castRingHomInProof, MvPolynomial.coeff_map] at h1
        exact hp (zDivisibility_3 p _ h1)
      obtain ⟨d0, hd0Impl, hHdet_7⟩ := hex 0 hClosedBallMembership
      obtain ⟨d1, hd1Impl, hLint_7⟩ := hex 1 hX1
      refine ⟨Φ.coeff d0 * Φ.coeff d1, mul_ne_zero hd0Impl hd1Impl, ?_, fun p _ hp => Or.inr ⟨?_, ?_⟩⟩
      · rw [abs_mul, pow_two]
        exact mul_le_mul (hH d0) (hH d1) (abs_nonneg _) (by linarith)
      · exact hnd p 0 d0 hHdet_7 fun h => hp (dvd_mul_of_dvd_left h _)
      · exact hnd p 1 d1 hLint_7 fun h => hp (dvd_mul_of_dvd_right h _)
  refine ⟨c1 * c2 * e, mul_ne_zero (mul_ne_zero hc1 hc2Impl) he0, ?_, ?_⟩
  · have hLe_58 : 3 ≤ δ := by have := hD.pos; have := hD.le; have := hD.factorialBound; omega
    have hDne : c1 * c2 * e  ≠ 0 := mul_ne_zero (mul_ne_zero hc1 hc2Impl) he0
    have hB0 : (0 : ℤ) ≤ 2 *    (δ : ℤ) ^ 2 * Lint := mul_nonneg (by positivity) (by linarith)
    have hDiscrIdentity : |c1 * c2 *   e| ≤ (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) *
        Lint ^ 2 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hSubalgebraBound_9 hSubalgebraEqBy_3 (abs_nonneg _) (pow_nonneg hB0 _)) getDInProof_2 (abs_nonneg _)
        (mul_nonneg (pow_nonneg hB0 _) (pow_nonneg hB0 _))
    have hD1 : (1 : ℝ) ≤ |((c1  * c2 * e : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hDne
    have hLr : (1 : ℝ) ≤ Lint   := by exact_mod_cast hLintEqBy
    have hδr : (3 : ℝ) ≤ δ :=   by exact_mod_cast hLe_58
    have hValuationEqZeroLtIff : (0 : ℝ) < δ  := by linarith
    have hAbsPosIdentity : (0 : ℝ) < Lint := by linarith
    have hToRealEqENNReal_2 : (0 : ℝ) < 2  * (δ : ℝ) ^ 2 * Lint := mul_pos (mul_pos two_pos (pow_pos hValuationEqZeroLtIff 2)) hAbsPosIdentity
    have hcast : |((c1 * c2     * e : ℤ) : ℝ)| ≤ (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (Lint : ℝ) ^ 2 := by
      rw [← Int.cast_abs]; exact_mod_cast hDiscrIdentity
    have hLogBound_43 : Real.log (2  * (δ : ℝ) ^ 2 * Lint) = Real.log 2 + 2 * Real.log δ + Real.log Lint := by
      rw [Real.log_mul (mul_pos two_pos (pow_pos hValuationEqZeroLtIff 2)).ne' hAbsPosIdentity.ne',
        Real.log_mul two_ne_zero (pow_pos hValuationEqZeroLtIff 2).ne', Real.log_pow]
      push_cast; ring
    have hLogEqLogLeLog : Real.log ((2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (Lint : ℝ) ^ 2) = 4     * δ * (Real.log 2 + 2 * Real.log δ + Real.log Lint) + 2 * Real.log Lint := by
      rw [Real.log_mul (mul_pos (pow_pos hToRealEqENNReal_2 _) (pow_pos hToRealEqENNReal_2 _)).ne' (pow_pos hAbsPosIdentity 2).ne',
        Real.log_mul (pow_pos   hToRealEqENNReal_2 _).ne' (pow_pos hToRealEqENNReal_2 _).ne', Real.log_pow, Real.log_pow,
        hLogBound_43]
      push_cast; ring
    have hmax : max 1 (IsOpenIsConnectedCondition Φ) = (Lint : ℝ) := by rw [hLc]; exact max_eq_right hLr
    have hmaxD : max 1 |((c1  * c2 * e : ℤ) : ℝ)| = |((c1 * c2 * e : ℤ) : ℝ)| := max_eq_right hD1
    rw [intLogHeight, hmaxD, hmax]
    have differentiableOnEqExp := Real.log_le_log (by linarith) hcast
    rw [hLogEqLogLeLog] at differentiableOnEqExp
    have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    have hLogLePow_21 : Real.log δ ≤ δ - 1 := Real.log_le_sub_one_of_pos hValuationEqZeroLtIff
    have hAlgebraMapEqLL : 0 ≤ Real.log Lint := Real.log_nonneg hLr
    nlinarith [mul_le_mul_of_nonneg_left hl2Impl.le hValuationEqZeroLtIff.le, mul_le_mul_of_nonneg_left hLogLePow_21 hValuationEqZeroLtIff.le,
      mul_nonneg (by linarith   : (0 : ℝ) ≤ δ - 1) hAlgebraMapEqLL]
  · intro p hpF hpD _; haveI := hpF
    have hp1 : ¬ (p : ℤ) ∣ c1 := fun h => hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have hp2 : ¬ (p : ℤ) ∣ c2 := fun h => hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hpe : ¬ (p : ℤ) ∣ e := fun h => hpD (dvd_mul_of_dvd_right h _)
    obtain ⟨hNeInProof, hsq1⟩ := hAlgebraMapNeRoot_5 (intermediateFieldAlgebraicClosure p) (Int.castRingHom (intermediateFieldAlgebraicClosure p)) fun h => hp1 (zDivisibility_3 p _ h)
    obtain ⟨-, hsq2⟩ := hAddEqBy_69 (intermediateFieldAlgebraicClosure p) (Int.castRingHom (intermediateFieldAlgebraicClosure p)) fun h => hp2 (zDivisibility_3 p _ h)
    refine ⟨?_, hELeK p hpe⟩
    intro x hx
    have hx0 : x * x ∣ MvPolynomial.map (Int.castRingHom (intermediateFieldAlgebraicClosure p)) Φ := hx
    have h0 : x.degreeOf 0 = 0 := hsq1 x hx0
    have h1 : x.degreeOf 1 = 0 := by
      have hx' : MvPolynomial.rename equivPerm x * MvPolynomial.rename equivPerm x ∣
          MvPolynomial.map (Int.castRingHom (intermediateFieldAlgebraicClosure p)) Ψ := by
        rw [hΨ, MvPolynomial.map_rename, ← map_mul]
        exact map_dvd (MvPolynomial.rename equivPerm) hx0
      have h2 := hsq2 _ hx'
      have h3 := MvPolynomial.degreeOf_rename_of_injective (p := x) equivPerm.injective 1
      rw [hEquivPermIdentity_12] at h3; rw [← h3]; exact h2
    have hdegImpl : ∀ i : Fin 2, x.degreeOf i = 0 := by intro i; fin_cases i; exacts [h0, h1]
    have hxC : x = MvPolynomial.C (x.coeff 0) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · rw [hd]
      · by_contra hne'
        have hmem : d ∈ x.support := MvPolynomial.mem_support_iff.mpr hne'
        apply hd
        refine Finsupp.ext fun i => ?_
        have := MvPolynomial.monomial_le_degreeOf i hmem
        rw [hdegImpl i] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    have hc : x.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hxC
      rw [hxC, zero_mul, zero_dvd_iff] at hx0
      exact hNeInProof hx0
    rw [hxC]; exact (Ne.isUnit hc).map MvPolynomial.C

end Arithmetic.Roth.WittDerivationOperator
