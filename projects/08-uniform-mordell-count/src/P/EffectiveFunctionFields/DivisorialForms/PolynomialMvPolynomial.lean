module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
public import P.EffectiveFunctionFields.DivisorialForms.MatrixAeval
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.Curves.RadicalDivRadicalTheory
open NumberField Module Polynomial Arithmetic.V.EffectiveForm AbcStatement UniqueFactorizationMonoid

section Radical
variable {F : Type} [Field F] [DecidableEq F]

theorem radicalMonic_2 (a : F[X]) : (radical a).Monic := by
  unfold radical
  refine monic_prod_of_monic _ _ fun p hp => ?_
  rw [mem_primeFactors] at hp
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize (prime_of_normalized_factor p hp).ne_zero

theorem aDvdRadical :
    ∀ (n : ℕ) (a : F[X]), a ≠ 0 → a.natDegree = n → a ∣ radical a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha h
  by_cases hu : IsUnit a
  · exact hu.dvd
  have hr : ¬ IsUnit (radical a) := by
    obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    intro h'
    exact hp.not_isUnit (isUnit_of_dvd_unit ((dvd_radical_iff_of_irreducible hp ha).2 hpa) h')
  have hd0Impl : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
  have hdegImpl : (radical a).natDegree + (EuclideanDomain.divRadical a).natDegree = n := by
    rw [← h, ← natDegree_mul radical_ne_zero hd0Impl, EuclideanDomain.radical_mul_divRadical]
  have hpos : 0 < (radical a).natDegree := by
    rcases Nat.eq_zero_or_pos (radical a).natDegree with h0 | h0
    · exact absurd ((eq_one_of_monic_natDegree_zero (radicalMonic_2 a) h0) ▸ isUnit_one) hr
    · exact h0
  have h1 := ih _ (by omega) _ hd0Impl rfl
  have h2 : radical (EuclideanDomain.divRadical a) ∣ radical a :=
    radical_dvd_radical (EuclideanDomain.divRadical_dvd_self a) ha
  calc a = radical a * EuclideanDomain.divRadical a :=
        EuclideanDomain.radical_mul_divRadical.symm
    _ ∣ radical a * radical a ^ (EuclideanDomain.divRadical a).natDegree :=
        mul_dvd_mul_left _ (h1.trans (pow_dvd_pow_of_dvd h2 _))
    _ = radical a ^ ((EuclideanDomain.divRadical a).natDegree + 1) := by ring
    _ ∣ radical a ^ n := pow_dvd_pow _ (by omega)

theorem radicalDvdR [CharZero F] (a : F[X]) :
    ∀ r q : F[X], r * derivative a = q * a → radical a ∣ r := by
  induction a using induction_on_coprime with
  | h0 => intro r q _; simp
  | @h1 x hx => intro r q _; simp [radical_of_isUnit hx]
  | @hpr p i hp =>
    intro r q hrq
    cases i with
    | zero => simp
    | succ j =>
      rw [radical_pow_of_prime hp j.succ_ne_zero, normalize_dvd_iff]
      rw [derivative_pow_succ] at hrq
      have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h' : r * (C ((j : F) + 1) * derivative p) = q * p := by
        apply mul_right_cancel₀ hpj
        linear_combination hrq
      have hdvd : p ∣ r * (C ((j : F) + 1) * derivative p) := h' ▸ dvd_mul_left p q
      rcases hp.dvd_or_dvd hdvd with h | h
      · exact h
      rcases hp.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 _
          (Nat.cast_add_one_ne_zero j)))) hp.not_isUnit
      · exfalso
        have hdegImpl : 0 < p.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)
        have hd0Impl : derivative p ≠ 0 := fun h0 =>
          hdegImpl.ne' (derivative_eq_zero.mp h0)
        exact absurd (natDegree_le_of_dvd h hd0Impl) (not_le.mpr (natDegree_derivative_lt hdegImpl.ne'))
  | @hcp x y hpxy hx hy =>
    intro r q hrq
    have hc : IsCoprime x y := isRelPrime_iff_isCoprime.mp hpxy
    rw [derivative_mul] at hrq
    rw [radical_mul hpxy]
    have hrx : radical x ∣ r := by
      have := hx (r * y) (q * y - r * derivative y) (by linear_combination hrq)
      exact (hc.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    have hryImpl : radical y ∣ r := by
      have := hy (r * x) (q * x - r * derivative x) (by linear_combination hrq)
      exact (hc.symm.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    exact ((hc.of_isCoprime_of_dvd_left radical_dvd_self).of_isCoprime_of_dvd_right
      radical_dvd_self).mul_dvd hrx hryImpl

end Radical

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

theorem unfoldGcongrLe_9 {n : ℕ} (x : Fin n → F) (i : Fin n) :
    ht (x i) ≤ IsAlgClosedValuationPrimesCondition.logHeightCons_3 x := by
  unfold IsAlgClosedValuationPrimesCondition.logHeightCons_3 ht
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : ![x i, 1] = (Fin.cons (α := fun _ => F) 1 x) ∘ ![i.succ, 0] := by
    ext j; fin_cases j <;> simp
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem mvPolynomialLeSum {κ : Type} [Fintype κ] {b : ℕ} {Q : MvPolynomial κ ℤ}
    (hQ : Bounded b Q) (z : κ → F) :
    ht (MvPolynomial.aeval z Q) ≤ ContinuousOnIccCondition.factorialInProof_92 1 b * (∑ c, ht (z c) + 1) := by
  have hpos : 0 ≤ (ContinuousOnIccCondition.factorialInProof_92 1 b : ℝ) * (∑ c, ht (z c) + 1) := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => valueNonneg_2 (z c)
    positivity
  by_cases h0 : MvPolynomial.aeval z Q = 0
  · rw [h0, valueEqZero_19]; exact hpos
  have key := ContinuousOnIccCondition.matrixAeval_10 F 1 b κ (fun _ _ => Q) (fun _ _ => hQ) z
    (fun _ => (MvPolynomial.aeval z Q)⁻¹) (by simp [Matrix.det_unique, h0])
    (fun l => by fin_cases l; simp [h0])
  calc ht (MvPolynomial.aeval z Q) = ht ((MvPolynomial.aeval z Q)⁻¹) := (unfoldLogHeightEq _).symm
    _ ≤ IsAlgClosedValuationPrimesCondition.logHeightCons_3 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) :=
        unfoldGcongrLe_9 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) 0
    _ ≤ _ := by simpa only [ht] using key

end HyperbolicUniformPointsCondition


section MatrixMvPolynomialCondition_2
variable {F : Type} [Field F] [NumberField F]

theorem boundedDegreeMvPolynomial_92 {κ : Type} (b : ℕ) :
    Bounded b (0 : MvPolynomial κ ℤ) ∧ Bounded b (1 : MvPolynomial κ ℤ) := by
  obtain ⟨-, h0, -, hC, -⟩ := boundedDegree_2 κ κ b b 0 0
  refine ⟨h0, ?_⟩
  have := hC 1 (by simp [Nat.one_le_two_pow])
  simpa using this

theorem factorialBound_38 {κ ι ρ : Type} [Fintype κ] [Fintype ι] [Finite ρ]
    {b : ℕ} (A : ρ → ι → MvPolynomial κ ℤ) (hA : ∀ l i, Bounded b (A l i)) (z : κ → F)
    (v : ι → F) (i₀ : ι) (hv₀ : v i₀ = 1)
    (hvImpl : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0)
    (huniq : ∀ x : ι → F, (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0)
    (i : ι) :
    ht (v i) ≤ ContinuousOnIccCondition.factorialInProof_92 (Fintype.card ι) b * (∑ c, ht (z c) + 1) := by
  classical
  set N := Fintype.card ι with hXIdentity_2
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let A' : Option ρ → ι → MvPolynomial κ ℤ := fun l i =>
    l.elim (if i = i₀ then 1 else 0) (fun l => A l i)
  have hA' : ∀ l i, Bounded b (A' l i) := by
    intro l i
    cases l with
    | none =>
      simp only [A', Option.elim_none]
      split_ifs
      exacts [(boundedDegreeMvPolynomial_92 b).2, (boundedDegreeMvPolynomial_92 b).1]
    | some l => exact hA l i
  let M : Matrix (Option ρ) ι F := fun l i => MvPolynomial.aeval z (A' l i)
  have hMatrixIdentity_38 : ∀ x : ι → F, (Matrix.mulVec M x) none = x i₀ := by
    intro x; simp [M, A', Matrix.mulVec, dotProduct]
  have hColIdentity_3 : ∀ (x : ι → F) l,
      (Matrix.mulVec M x) (some l) = ∑ i, MvPolynomial.aeval z (A l i) * x i := by
    intro x l; simp [M, A', Matrix.mulVec, dotProduct]
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ l, (Matrix.mulVec M x) l = 0 := fun l => congrFun hx l
    exact huniq x (fun l => (hColIdentity_3 x l).symm.trans (hx' (some l)))
      ((hMatrixIdentity_38 x).symm.trans (hx' none))
  have hspanImpl : Submodule.span F (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj] at h1
    exact h1.symm
  obtain ⟨s, hOneLeSM, hsspan, hFieldIdentity_2⟩ := exists_linearIndependent F (Set.range M)
  let B := Basis.mk hFieldIdentity_2 (by rw [Subtype.range_coe, hsspan, hspanImpl])
  have : Fintype s := ((Set.finite_range M).subset hOneLeSM).fintype
  have hcard : Fintype.card s = N := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let evalIdentity : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let selImpl : Fin N → Option ρ := fun j => (hOneLeSM (evalIdentity j).2).choose
  have hInrIdentity : ∀ j, M (selImpl j) = evalIdentity j := fun j => (hOneLeSM (evalIdentity j).2).choose_spec
  have hrows : LinearIndependent F (fun j => M (selImpl j)) := by
    have := hFieldIdentity_2.comp evalIdentity evalIdentity.injective
    convert this using 1
    ext j : 1
    simp [hInrIdentity]
  have hInjectiveIdentity_46 : Function.Injective selImpl := fun j j' h =>
    evalIdentity.injective (Subtype.ext (by rw [← hInrIdentity, ← hInrIdentity, h]))
  let M' : Matrix (Fin N) (Fin N) F := fun j i => M (selImpl j) (e.symm i)
  have hLinearIndependentEqBy_18 : LinearIndependent F (fun j => M' j) := by
    have := hrows.map' (LinearEquiv.funCongrLeft F F e.symm).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext j i
    rfl
  have hdet' : M'.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hLinearIndependentEqBy_18)).ne_zero
  have hsum : ∀ q, ∑ i : Fin N, MvPolynomial.aeval z (A' q (e.symm i)) * v (e.symm i) =
      ∑ i, MvPolynomial.aeval z (A' q i) * v i := fun q =>
    Equiv.sum_comp e.symm (fun i => MvPolynomial.aeval z (A' q i) * v i)
  obtain ⟨p, hp⟩ : ∃ p, selImpl p = none := by
    by_contra hNeInProof
    push Not at hNeInProof
    apply hdet'
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => v (e.symm i), fun h0 => ?_, ?_⟩
    · have := congrFun h0 (e i₀)
      simp [hv₀] at this
    · ext j
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (hNeInProof j)
      simp only [Matrix.mulVec, dotProduct, M', M, Pi.zero_apply]
      rw [hsum, hl]
      exact hvImpl l
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let o : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap o p
  let Pm : Fin N → Fin N → MvPolynomial κ ℤ := fun l i => A' (selImpl (σ l)) (e.symm i)
  let t : Fin N → F := fun i => v (e.symm i)
  have hdetImpl : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)).det ≠ 0 := by
    have : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)) = M'.submatrix σ id := by
      ext l i; rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hdet'
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have heq : ∀ l, ∑ i, MvPolynomial.aeval z (Pm l i) * t i = if (l : ℕ) = 0 then 1 else 0 := by
    intro l
    simp only [Pm, t]
    rw [hsum]
    by_cases hl : (l : ℕ) = 0
    · have hlo : l = o := Fin.ext hl
      simp only [hl, ite_true]
      rw [hlo, show σ o = p from Equiv.swap_apply_left o p, hp]
      simp [A', hv₀]
    · simp only [hl, ite_false]
      have hσ : σ l ≠ p := by
        intro h
        apply hl
        have : l = o := σ.injective (h.trans (Equiv.swap_apply_left o p).symm)
        rw [this]
      obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp fun h => hσ (hInjectiveIdentity_46 (h.trans hp.symm))
      rw [hl']
      exact hvImpl l'
  have key := ContinuousOnIccCondition.matrixAeval_10 F N b κ Pm (fun _ _ => hA' _ _) z t hdetImpl heq
  calc ht (v i) = ht (t (e i)) := by simp [t]
    _ ≤ IsAlgClosedValuationPrimesCondition.logHeightCons_3 t := unfoldGcongrLe_9  t (e i)
    _ ≤ _ := by simpa only [ht] using key

end MatrixMvPolynomialCondition_2

section PairFilterLogUpdateCommData
variable {σ : Type}

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_4 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) :
    Bounded g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m h

theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 hP

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem boundedDegreeMembership_2 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem boundedDegreeCard {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded g (M i j)) :
    Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem boundedDegreeMvPolynomial_47 {g : ℕ} (R : MvPolynomial (Option σ) ℤ) (h : Bounded g R)
    (k : ℕ) :
    Bounded g ((MvPolynomial.optionEquivLeft ℤ σ R).coeff k) :=
  ((boundedDegree_2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 k

end PairFilterLogUpdateCommData

section divRadicalInProof
variable {F : Type} [Field F]

def polynomialMvPolynomial_22 {m : ℕ} (c : Fin m → F) : F[X] := ∑ a : Fin m, C (c a) * X ^ (a : ℕ)

theorem coeffEqY {m : ℕ} (c : Fin m → F) (j : ℕ) :
    (polynomialMvPolynomial_22 c).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  simp only [polynomialMvPolynomial_22, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => by
      simp only [ite_eq_right_iff]; intro hj; exact absurd (Fin.ext hj.symm) hb) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => by
      have := b.isLt; simp only [ite_eq_right_iff]; intro hj; omega

theorem natDegreeLeSub_3 {m : ℕ} (c : Fin m → F) : (polynomialMvPolynomial_22 c).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := a.isLt; omega)

theorem coeffEqP_7 (p : F[X]) {m : ℕ} (h : p = 0 ∨ p.natDegree < m) :
    polynomialMvPolynomial_22 (fun a : Fin m => p.coeff a) = p := by
  ext j
  rw [coeffEqY]
  split_ifs with hj
  · rfl
  · rcases h with rfl | h
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem derivativeEqCoeff_6 {k m : ℕ} (Δ : F[X]) (x : Fin k → F) (y : Fin m → F) (l : ℕ) :
    (polynomialMvPolynomial_22 x * derivative Δ - polynomialMvPolynomial_22 y * Δ).coeff l =
      ∑ a : Fin k, x a *
        (if (a : ℕ) ≤ l then Δ.coeff (l - a + 1) * (((l - a : ℕ) : F) + 1) else 0) -
      ∑ b : Fin m, y b * (if (b : ℕ) ≤ l then Δ.coeff (l - b) else 0) := by
  simp only [polynomialMvPolynomial_22, coeff_sub, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]

variable [NumberField F] [DecidableEq F] [CharZero F]

theorem factorialBound_48 {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    ContinuousOnIccCondition.factorialInProof_92 n b ≤ ContinuousOnIccCondition.factorialInProof_92 n' b' := by
  unfold ContinuousOnIccCondition.factorialInProof_92
  have := Nat.mul_le_mul hn hb
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem radicalLeFactorial (Δ : F[X]) (hΔ : Δ ≠ 0) {D : ℕ} (hD : Δ.natDegree ≤ D) {B : ℝ}
    (hB : ∀ j, ht (Δ.coeff j) ≤ B) (j : ℕ) :
    ht ((radical Δ).coeff j) ≤
      ContinuousOnIccCondition.factorialInProof_92 (2 * D + 1) (2 * D + 1) * ((D + 1) * B + 1) := by
  set D0Impl := Δ.natDegree with hD0
  set r := radical Δ with hr
  set k := r.natDegree with hk
  have hAddBound_22 : k ≤ D0Impl := natDegree_radical_le
  have hB0 : 0 ≤ B := (valueNonneg_2 _).trans (hB 0)
  obtain ⟨w, hw⟩ := divRadical_dvd_derivative Δ
  have hrs : r * derivative Δ = w * Δ := by
    rw [hw]
    conv_rhs => rw [← EuclideanDomain.radical_mul_divRadical (a := Δ)]
    ring
  have hNatDegreeIdentity_11 : w = 0 ∨ w.natDegree < k := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    right
    have hd0Impl : derivative Δ ≠ 0 := fun h => hw0 (by
      rw [h, mul_zero] at hrs
      exact (mul_eq_zero.mp hrs.symm).resolve_right hΔ)
    have hD1 : D0Impl ≠ 0 := fun h => hd0Impl (derivative_of_natDegree_zero h)
    have h1 : k + (derivative Δ).natDegree = w.natDegree + D0Impl := by
      have := congrArg natDegree hrs
      rwa [natDegree_mul radical_ne_zero hd0Impl, natDegree_mul hw0 hΔ] at this
    have h2 : (derivative Δ).natDegree ≤ D0Impl - 1 := natDegree_derivative_le Δ
    omega
  let z : Fin (D0Impl + 1) → F := fun c => Δ.coeff c
  let countablePolynomial : ℕ → MvPolynomial (Fin (D0Impl + 1)) ℤ := fun j =>
    if h : j ≤ D0Impl then MvPolynomial.X ⟨j, by omega⟩ else 0
  have hcP : ∀ j, MvPolynomial.aeval z (countablePolynomial j) = Δ.coeff j := by
    intro j
    by_cases h : j ≤ D0Impl
    · simp [countablePolynomial, h, z]
    · simp only [countablePolynomial, h, dite_false, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hBoundedDegreeEqBy_13 : ∀ j, Bounded 1 (countablePolynomial j) := by
    intro j
    by_cases h : j ≤ D0Impl
    · simp only [countablePolynomial, h, dite_true]; exact boundedDegreeMvPolynomial _
    · simp only [countablePolynomial, h, dite_false]; exact boundedDegreeMvPolynomial_3 _
  let A : Fin (k + D0Impl) → Fin (k + 1) ⊕ Fin k → MvPolynomial (Fin (D0Impl + 1)) ℤ := fun l i =>
    Sum.elim (fun a : Fin (k + 1) => if (a : ℕ) ≤ l then
        countablePolynomial (l - a + 1) * MvPolynomial.C (((l - a : ℕ) : ℤ) + 1) else 0)
      (fun b : Fin k => if (b : ℕ) ≤ l then -countablePolynomial (l - b) else 0) i
  have hAb : ∀ l i, Bounded (k + D0Impl + 1) (A l i) := by
    intro l i
    cases i with
    | inl a =>
      simp only [A, Sum.elim_inl]
      split_ifs with h
      · have habs : (((l - a : ℕ) : ℤ) + 1).natAbs ≤ 2 ^ (k + D0Impl) := by
          have : (((l - a : ℕ) : ℤ) + 1).natAbs = l - a + 1 := by omega
          rw [this]
          exact (show (l : ℕ) - a + 1 ≤ k + D0Impl by omega).trans Nat.lt_two_pow_self.le
        exact boundedDegree (by omega) (boundedDegree_3 (hBoundedDegreeEqBy_13 _) (boundedDegreeMvPolynomial_4 _ habs))
      · exact boundedDegreeMvPolynomial_3 _
    | inr b =>
      simp only [A, Sum.elim_inr]
      split_ifs
      · exact boundedDegree (by omega) (boundedDegree_5 (hBoundedDegreeEqBy_13 _))
      · exact boundedDegreeMvPolynomial_3 _
  have hAevalIdentity_6 : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : Fin (k + D0Impl)),
      ∑ i, MvPolynomial.aeval z (A l i) * x i =
        (polynomialMvPolynomial_22 (fun a => x (Sum.inl a)) * derivative Δ -
          polynomialMvPolynomial_22 (fun b => x (Sum.inr b)) * Δ).coeff l := by
    intro x l
    rw [derivativeEqCoeff_6, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
    · simp only [A, Sum.elim_inl]
      split_ifs
      · simp [hcP, mul_comm]
      · simp
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simp [hcP, mul_comm]
      · simp
  have hvan : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : ℕ), k + D0Impl ≤ l →
      (polynomialMvPolynomial_22 (fun a => x (Sum.inl a)) * derivative Δ -
          polynomialMvPolynomial_22 (fun b => x (Sum.inr b)) * Δ).coeff l = 0 := by
    intro x l hl
    rw [derivativeEqCoeff_6]
    rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun b _ => ?_, sub_zero]
    · have := b.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · have := a.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let i₀ : Fin (k + 1) ⊕ Fin k := Sum.inl (Fin.last k)
  let v : Fin (k + 1) ⊕ Fin k → F := Sum.elim (fun a => r.coeff a) (fun b => w.coeff b)
  have hv₀ : v i₀ = 1 := (radicalMonic_2 Δ).coeff_natDegree
  have hvImpl : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0 := by
    intro l
    rw [hAevalIdentity_6]
    have e1 : polynomialMvPolynomial_22 (fun a : Fin (k + 1) => v (Sum.inl a)) = r :=
      coeffEqP_7 r (Or.inr (by omega))
    have e2 : polynomialMvPolynomial_22 (fun b : Fin k => v (Sum.inr b)) = w := coeffEqP_7 w hNatDegreeIdentity_11
    rw [e1, e2, hrs, sub_self, coeff_zero]
  have huniq : ∀ x : Fin (k + 1) ⊕ Fin k → F,
      (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0 := by
    intro x hx hx0
    have aevalEqEvalEval : polynomialMvPolynomial_22 (fun a => x (Sum.inl a)) * derivative Δ =
        polynomialMvPolynomial_22 (fun b => x (Sum.inr b)) * Δ := by
      rw [← sub_eq_zero]
      ext l
      rw [coeff_zero]
      by_cases hl : l < k + D0Impl
      · rw [show l = ((⟨l, hl⟩ : Fin (k + D0Impl)) : ℕ) from rfl, ← hAevalIdentity_6 x ⟨l, hl⟩]
        exact hx ⟨l, hl⟩
      · exact hvan x l (by omega)
    have hdvd := radicalDvdR Δ _ _ aevalEqEvalEval
    have hr0 : polynomialMvPolynomial_22 (fun a => x (Sum.inl a)) = 0 := by
      by_contra hNeInProof
      have h1 : k ≤ (polynomialMvPolynomial_22 (fun a => x (Sum.inl a))).natDegree := natDegree_le_of_dvd hdvd hNeInProof
      have h2 : (polynomialMvPolynomial_22 (fun a => x (Sum.inl a))).natDegree ≤ k + 1 - 1 :=
        natDegreeLeSub_3 (fun a => x (Sum.inl a))
      have h3 : (polynomialMvPolynomial_22 (fun a => x (Sum.inl a))).coeff k = 0 := by
        rw [coeffEqY]
        simp only [show k < k + 1 by omega, ↓reduceDIte]
        exact hx0
      have h4 : (polynomialMvPolynomial_22 (fun a => x (Sum.inl a))).natDegree = k := by omega
      exact hNeInProof (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h4, h3]))
    have hq0Impl : polynomialMvPolynomial_22 (fun b => x (Sum.inr b)) = 0 := by
      rw [hr0, zero_mul] at aevalEqEvalEval
      exact (mul_eq_zero.mp aevalEqEvalEval.symm).resolve_right hΔ
    funext i
    cases i with
    | inl a =>
      have := congrArg (fun p => p.coeff a) hr0
      simpa [coeffEqY, a.isLt] using this
    | inr b =>
      have := congrArg (fun p => p.coeff b) hq0Impl
      simpa [coeffEqY, b.isLt] using this
  have hsum : ∑ c, ht (z c) ≤ (D + 1) * B := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin (D0Impl + 1), B := Finset.sum_le_sum fun c _ => hB _
      _ = (D0Impl + 1 : ℕ) * B := by simp
      _ ≤ (D + 1) * B := by gcongr; push_cast; exact_mod_cast (by omega : D0Impl + 1 ≤ D + 1)
  have hC : ContinuousOnIccCondition.factorialInProof_92 (Fintype.card (Fin (k + 1) ⊕ Fin k)) (k + D0Impl + 1) ≤
      ContinuousOnIccCondition.factorialInProof_92 (2 * D + 1) (2 * D + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact factorialBound_48 (by omega) (by omega)
  have hpos : 0 ≤ (ContinuousOnIccCondition.factorialInProof_92 (2 * D + 1) (2 * D + 1) : ℝ) * ((D + 1) * B + 1) := by
    positivity
  by_cases hj : j ≤ k
  · have key := factorialBound_38 A hAb z v i₀ hv₀ hvImpl huniq (Sum.inl ⟨j, by omega⟩)
    calc ht (r.coeff j) = ht (v (Sum.inl ⟨j, by omega⟩)) := rfl
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul (by exact_mod_cast hC) (by linarith [hsum])
          (by have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => valueNonneg_2 (z c); linarith)
          (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), valueEqZero_19]
    exact hpos

end divRadicalInProof

end Corollaries.Curves.RadicalDivRadicalTheory
