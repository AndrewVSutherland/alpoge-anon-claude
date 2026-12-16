module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
namespace IsHomogeneousSquarefreeCondition
open Polynomial

theorem finsuppIdentity_83 (k : ℕ) (m : Fin 1 →₀ ℕ) : Finsupp.cons k m 1 = m 0 := Finsupp.cons_succ 0 k m

theorem addIdentity_587 (μ : Fin 2 →₀ ℕ) : Finsupp.weight (1 : Fin 2 → ℕ) μ = μ 0 + μ 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem finsuppEqAdd_9 (k : ℕ) (m : Fin 1 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = k + m 0 := by
  rw [addIdentity_587, Finsupp.cons_zero, finsuppIdentity_83]

theorem finsuppIdentity_54 (m : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ : Fin 1 => (1 : ℤ)) m = (m 0 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

theorem mvPolynomialGtSub {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv R 1 F).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [finsuppEqAdd_9] at h
  rw [finsuppIdentity_54]
  omega

theorem mvPolynomialEqZero_12 {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) {k : ℕ} (hk : d < k) : (MvPolynomial.finSuccEquiv R 1 F).coeff k = 0 := by
  by_contra hNeInProof
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hNeInProof
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [finsuppEqAdd_9] at h
  omega

theorem mvPolynomialIdentity_124 {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) :
    (MvPolynomial.finSuccEquiv R 1 F).coeff d = MvPolynomial.C (F.coeff (Finsupp.cons d 0)) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; rfl
  · by_contra hm
    have hw : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons d m) = d := hF hm
    rw [finsuppEqAdd_9] at hw
    apply h
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

theorem coeffIdentity_90 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    optionEquivLeftEqAeval_2 F 1 0 = F.coeff (Finsupp.cons d 0) := by
  have h0 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 0 = d := Finsupp.cons_zero d 0
  have h1 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 1 = 0 := finsuppIdentity_83 d 0
  unfold optionEquivLeftEqAeval_2
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.cons d 0)]
  · simp [Fin.prod_univ_two, h0, h1]
  · intro μ hμ hNeInProof
    have hw : μ 0 + μ 1 = d := by
      have h := hF (MvPolynomial.mem_support_iff.mp hμ)
      rwa [addIdentity_587] at h
    have hμ1 : μ 1 ≠ 0 := by
      intro hμ1
      apply hNeInProof
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [h0]; omega
      · rw [h1]; exact hμ1
    simp [Fin.prod_univ_two, hμ1]
  · intro h
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]

theorem mIdentity_5 {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (W : ℤ)
    (hq : q.IsWeightedHomogeneous (fun _ => (1 : ℤ)) W) :
    ∃ m, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff m ∧ ∀ m', q.coeff m' ≠ 0 → m' = m := by
  have huniq : ∀ m m', q.coeff m ≠ 0 → q.coeff m' ≠ 0 → m' = m := by
    intro m m' h h'
    have e1 := hq h
    have e2 := hq h'
    rw [finsuppIdentity_54] at e1 e2
    have e3Impl : m' 0 = m 0 := by omega
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact e3Impl
  by_cases hq0Impl : q = 0
  · exact ⟨0, by simp [hq0Impl], fun m' h => by simp [hq0Impl] at h⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hq0Impl
  refine ⟨m, ?_, fun m' h' => huniq m m' hm h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single m (fun m' hm' hNeInProof => ?_) (fun hm' => ?_)
  · exact absurd (huniq m m' hm (MvPolynomial.mem_support_iff.mp hm')) hNeInProof
  · exact absurd (MvPolynomial.mem_support_iff.mpr hm) hm'

theorem derivativeGtSub {R : Type*} [CommRing R] {D : ℤ}
    {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (k : ℕ) :
    ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := by
  have e : (derivative P).coeff k = (k + 1) • P.coeff (k + 1) := by
    rw [coeff_derivative, nsmul_eq_mul]; push_cast; ring
  have h := hP (k + 1)
  have hw : D - ((k + 1 : ℕ) : ℤ) = D - 1 - k := by push_cast; ring
  rw [hw] at h
  have hm : P.coeff (k + 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := h
  rw [e]
  exact nsmul_mem hm (k + 1)

theorem sylvesterGtAddCases {R : Type*} [CommRing R] {D₁ D₂ : ℤ}
    {f g : (MvPolynomial (Fin 1) R)[X]} (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₁ - k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₂ - k))
    (i j : Fin (m + n)) :
    (sylvester f g m n i j).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      (Fin.addCases (fun j : Fin m => D₂ + ((j : ℕ) : ℤ)) (fun j : Fin n => D₁ + ((j : ℕ) : ℤ)) j -
        ((i : ℕ) : ℤ)) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hg ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hf ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem detIsWeightedHomogeneous {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - ((τ i : ℕ) : ℤ)) = ∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum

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
      · have e : g1 * A = a * C' := by
          apply mul_left_cancel₀ hq0Impl
          calc q * (g1 * A) = q * g1 * A := by ring
            _ = q * a * C' := hgA
            _ = q * (a * C') := by ring
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul hq0Impl ha, hq1Impl, zero_add]
        exact this
      · exact (hpr q hq hq1Impl (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := by
        apply mul_left_cancel₀ hq0Impl
        calc q * (g * A1) = g * (q * A1) := by ring
          _ = q * a * C' := hgA
          _ = q * (a * C') := by ring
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
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 hd0Impl
    rw [derivativeEqNatDegree_2] at this
    omega
  · obtain ⟨s, rfl⟩ := h3
    exact hh.not_isUnit (hf h ⟨s, by ring⟩)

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

theorem resultantNeZero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) := mvPolynomialIdentity_137 _ F
  have hSquarefreeEqBy : Squarefree ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefreeInProof_3 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((optionEquivLeftEqAeval_2 F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, mvPolynomialIdentity_124 hF, coeffIdentity_90 hF, MvPolynomial.map_C]
    rfl
  have hdegImpl : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, mvPolynomialEqZero_12 hF hk, map_zero]
  have hMvPolynomialDistinct_3 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have hMvPolynomialIdentity_8 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm hdegImpl (le_natDegree_of_ne_zero hMvPolynomialDistinct_3)
  have hDerivativeMvPolynomial : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [derivativeEqNatDegree_2, hMvPolynomialIdentity_8]
  intro h0
  apply resultantNeZero_4 (fun h => hMvPolynomialDistinct_3 (by rw [h, coeff_zero]))
    (derivativeMulHdf _ hSquarefreeEqBy)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← hDerivativeMvPolynomial, ← hMvPolynomialIdentity_8] at this
  exact this

theorem castRingHomNeZero (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) c ≠ 0 := by
  have : CharP (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p]
  exact hc

theorem squarefreeAlgebraMap_2 {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hdegImpl : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (optionEquivLeftEqAeval_2 F 1 0))
    (ha : ψ (optionEquivLeftEqAeval_2 F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have hGt_9 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [mvPolynomialIdentity_137, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hNatDegreeLeN_2 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (optionEquivLeftEqAeval_2 F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have hDegreeEqWithBot : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, hdegImpl k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at hGt_9 hres hNatDegreeLeN_2 hDegreeEqWithBot
  have hDerivativeIdentity_9 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hDegreeEqWithBot 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) hDegreeEqWithBot hDerivativeIdentity_9
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have tendstoAtTop_26 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    rw [← hGt_9, ← map_mul]; exact map_dvd _ hx
  obtain ⟨h, hh⟩ := tendstoAtTop_26
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q := ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have h6Impl : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (optionEquivLeftEqAeval_2 F 1 0)) := by
    rw [← hNatDegreeLeN_2]
    have h1Impl : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q := by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1Impl d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit h6Impl ((Ne.isUnit ha).map MvPolynomial.C)
  have h8Impl : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h9Impl := h8Impl.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h9Impl

theorem resultantEqSylvester {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem m0Identity {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := detIsWeightedHomogeneous (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (sylvesterGtAddCases m n hP (derivativeGtSub hP))
  rw [← resultantEqSylvester] at hW
  exact mIdentity_5 _ _ hW

theorem coeffBound_2 (F : MvPolynomial (Fin 2) ℤ) (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ IsOpenIsConnectedCondition F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold IsOpenIsConnectedCondition
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sylvesterLeB (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤ B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem resultantFactorial (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using sylvesterLeB f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem logIdentity_6 {d N : ℕ} {A Cc L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (hCoeffMemL : A ≤ L)
    (hcomapImpl : 1 ≤ Cc) (hC : Cc ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * Cc) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have hL1Impl : 1 ≤ L := hA1.trans hCoeffMemL
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLogBound : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have hLogIdentity_11 : 0 ≤ Real.log L := Real.log_nonneg hL1Impl
  have hLogEqBy : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogEqLogNonneg_19 : 0 ≤ Real.log d := Real.log_nonneg hd1Impl
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hNpos.le)
  have hNormEqLtOfLeOfLt_3 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hL0Impl : (0 : ℝ) < L := by linarith
  have hd0Impl : (0 : ℝ) < d := by linarith
  have hCc : Real.log Cc ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul hNormEqLtOfLeOfLt_3.ne' (by positivity), Real.log_pow, Real.log_mul hd0Impl.ne' hL0Impl.ne'] at this
    exact this
  have extraInProof : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) hCoeffMemL
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < Cc).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul hLogBound (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right hLogBound (by positivity)
  have hd2Impl : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have hD3EqAdd : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have distInProof_14 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right distInProof_14 hLogIdentity_11]

theorem resultantLeLog {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d) (ha : optionEquivLeftEqAeval_2 F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (logHeightLeFinrank : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    intLogHeight (optionEquivLeftEqAeval_2 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (IsOpenIsConnectedCondition F)) := by
  have hMvPolynomialEqZero_2 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvPolynomialGtSub hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d (d - 1) := by
    rw [← logHeightLeFinrank, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have hL0Impl : 0 ≤ IsOpenIsConnectedCondition F := by unfold IsOpenIsConnectedCondition; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ IsOpenIsConnectedCondition F := by
    intro k
    obtain ⟨m, hm, -⟩ := mIdentity_5 (P.coeff k) _ (hMvPolynomialEqZero_2 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact coeffBound_2 F _
  have rEqZero : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, mvPolynomialEqZero_12 hhom hk, map_zero]
  have hDerivativeEqBy_3 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * IsOpenIsConnectedCondition F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ IsOpenIsConnectedCondition F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) hL0Impl
        _ = d * IsOpenIsConnectedCondition F := mul_comm _ _
    · rw [rEqZero (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hL0Impl
  have hres := resultantFactorial f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) hL0Impl)
    (fun k => (hfB k).trans (le_mul_of_one_le_left hL0Impl hd1Impl)) hDerivativeEqBy_3
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((optionEquivLeftEqAeval_2 F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hCoeffMemL : |((optionEquivLeftEqAeval_2 F 1 0 : ℤ) : ℝ)| ≤ IsOpenIsConnectedCondition F := by rw [coeffIdentity_90 hhom]; exact coeffBound_2 F _
  have hcomapImpl : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold intLogHeight
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 hcomapImpl)]
  exact logIdentity_6 hd (by omega) hA1 hCoeffMemL hcomapImpl hres

theorem squarefreeMvPolynomial_3 (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ optionEquivLeftEqAeval_2 F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) F) := by
  refine squarefreeAlgebraMap_2 (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact mvPolynomialEqZero_12 hhom hk)
    (by rw [← hP, mvPolynomialIdentity_124 hhom, coeffIdentity_90 hhom]) (castRingHomNeZero p hpa) ?_
  intro h
  apply castRingHomNeZero p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end IsHomogeneousSquarefreeCondition

open Polynomial IsHomogeneousSquarefreeCondition in
theorem mvPolynomialFinSuccEquiv_3 : MvPolynomialLogCondition_3 := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have hMvPolynomialEqZero_2 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvPolynomialGtSub hhom k
  have hr0 := resultantNeZero hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, logHeightLeFinrank, huniq⟩ := m0Identity hMvPolynomialEqZero_2 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨optionEquivLeftEqAeval_2 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    resultantLeLog hP hd hhom ha m0 logHeightLeFinrank hc, ?_⟩
  intro p _ hpD
  have hpa : ¬ (p : ℤ) ∣ optionEquivLeftEqAeval_2 F 1 0 := fun h => hpD (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => hpD (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefreeMvPolynomial_3 p hP hd hhom m0 hpa hpc⟩

end Arithmetic.Roth
