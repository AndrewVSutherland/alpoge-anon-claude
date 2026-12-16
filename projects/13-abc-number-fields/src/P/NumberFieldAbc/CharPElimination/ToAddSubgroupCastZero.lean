import P.NumberFieldAbc.CharPElimination.ArithmeticSubmoduleMatrixCondition

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem powIdentity_39 {ι : Type} (I : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 I = depInProof_2 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.sum, natDegreeBound, Pi.one_apply, one_mul,
      Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem denEqZero (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : ProjectiveVarietiesCondition fun _ : α ⊕ β => n}
    {v : elimInr fun _ : α ⊕ β => n}
    (hvImpl : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hvImpl ?_
  rw [ha]
  simp [mvPolynomialInProof_89, Finsupp.mem_support_iff.1 hvImpl]

omit [Fact p.Prime] in
theorem renameIdentity_18 (N : MatrixCoeffCarrier K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : elimInr fun _ : α => n =>
          (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : elimInr fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : MatrixCoeffCarrier K n α →ₐ[K] MatrixCoeffCarrier K n (α ⊕ β) => f N)
      (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, depEqCoeff]
  erw [rename_X]
  simp [aevalIdentity, v.2]
  rfl

theorem pullEqZero [Fintype α] [Fintype β] (N : MatrixCoeffCarrier K n α) {J : ProjectiveVarietiesCondition fun _ : α ⊕ β => n}
    {v : elimInr fun _ : α ⊕ β => n}
    (hvImpl : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ submoduleDep p _ K ω 0 := by
    rw [renameIdentity_18]
    refine depIffSupport.2 fun b hb => ?_
    have transcendentalAlgebraMap_9 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
          (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [transcendentalAlgebraMap_9 u hu, zero_mul, smul_zero]).le
  have h1 := depMembership J h0
  have hpos : 0 < asIdealEqP p ω J := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hω _) (valuePos_16 u).le))
      ⟨v, hvImpl, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvImpl)) (by simpa [ω] using valuePos_16 v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra hNeInProof
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hNeInProof
  have := (depIffSupport.1 h1) a ha
  have := degreeNonneg (p := p) hω a
  linarith

theorem valueEqZero_619 {ι : Type} {dep : ι → ℕ} {I : ProjectiveVarietiesCondition dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [pderivIdentity_2, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem denIdentity_4 [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : MatrixCoeffCarrier K n (α ⊕ β)) :
    posBound p K n den num t A = ∑ I ∈ depInProof_20 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((wittVector_30 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depInProof_2 p I)) *
        ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) := by
  simp [posBound, LinearMap.sum_apply, mul_assoc]

theorem iffMemFilterMemToFinset {ι : Type} [Finite ι] {t : ℝ} {I : ProjectiveVarietiesCondition fun _ : ι => n} :
    I ∈ depInProof_20 p (fun _ : ι => n) t ↔ asIdealEqP p 1 I < t := by
  simp only [depInProof_20, depInProof_30, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem denNum_6 : PrimeCharPCondition_79 := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [denIdentity_4, denIdentity_4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, hvImpl, a, ha⟩ := hI
    rw [denEqZero den num hvImpl ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [mulEqHasAntidiagonal, Finset.sum_eq_single (0, I)]
    · rw [depEqOne]
      rfl
    · intro q hq hNeInProof
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hq1Impl : q.1 ≠ 0 := by
        intro h
        apply hNeInProof
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, hvImpl⟩ := Finsupp.support_nonempty_iff.2 hq1Impl
      have hSupportEqBy_2 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at hvImpl ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v hSupportEqBy_2 a)
      · rw [pullEqZero N hvImpl h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem denNum_3 : PrimeCharPCondition_84 := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [denIdentity_4, Finset.sum_eq_single 0]
  · rw [depEqOne]
    simp only [Module.End.one_apply, depInProof_2, map_zero, Nat.sub_zero, ← one_def, map_one,
        mul_one,
      one_mul, aevalIdentityInl, wittVector_30]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [valueEqZero_619 hI, zero_mul]
  · intro h
    exact absurd (iffMemFilterMemToFinset.2 (by simp [asIdealEqP]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem qMemDep_9 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : MatrixCoeffCarrier K n ι}
    (h : Q ∈ submoduleDep p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ submoduleDep p _ K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

theorem depMembership_15 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : MatrixCoeffCarrier K n ι) ∈ submoduleDep p _ K ω γ := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [asIdealEqP] using hγ

def toAddSubgroupCastZero {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (MatrixCoeffCarrier K n ι) where
  F x := (submoduleDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatrixCoeffCarrier K n ι) ∈ submoduleDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact depMembership_15 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ submoduleDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulMemDep ha hb

theorem monomialMemDep_4 {ι κ : Type} {τ : ι → ℝ} (z : Pt p κ (MatrixCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : elimInr fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ submoduleDep p _ K τ (a * natDegreeBound p v))
    (I : ProjectiveVarietiesCondition fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ submoduleDep p _ K τ (a * asIdealEqP p 1 I) := by
  classical
  have key : ∀ s : Finset (elimInr fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submoduleDep p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * natDegreeBound p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using depMembership_15 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      exact mulMemDep (powMemDep (hz v) _) ih
  have e : a * asIdealEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * natDegreeBound p v) := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem denMemAdd [CharP K p] {α β : Type} (hID : PrimeCharPCondition_51)
    (hRD : PrimeCharPCondition_16)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : elimInr fun _ : α ⊕ β => n) :
    (mvPolynomialInProof_89 p K n den num v.1.1).coeff v.1.2 ∈ submoduleDep p _ K τ (t₀ * (n * c + 1) * natDegreeBound p v) := by
  have hvImpl : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [mvPolynomialInProof_89]
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WittVectorDegrees.AnalyticAtCondition (toAddSubgroupCastZero (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1)
      (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ submoduleDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : WittVectorDegrees.AnalyticAtCondition (toAddSubgroupCastZero (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittVector_15 n (wittVector_30 p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (wittVector_30 p K n den) (fun j hj => (hR j hj).1) j
        (by omega)).2
    show _ ∈ submoduleDep p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := WittVectorDegrees.AnalyticAtCondition.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u =
      t₀ * (n * c + 1) * natDegreeBound p v := by
    simp only [u, natDegreeBound]
    push_cast
    ring
  change (rel p K n den num l * -wittVector_15 n (wittVector_30 p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem denNum_4 : ArithmeticSubmoduleMatrixCondition_6 := by
  intro hID hRD p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [denIdentity_4]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := iffMemFilterMemToFinset.1 hI
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := depInProof_2 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hq0Impl : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have realInProof_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have hLamIdentity_4 : (L : ℝ) * q = asIdealEqP p 1 I := by
    rw [powIdentity_39, hq, mul_div_assoc]
  have hBlockTriangularEqBy : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [hLamIdentity_4, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realInProof_31, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 hq0Impl.le).le
  have hden0Impl := powMemDep (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have hDenIdentity_5 := monomialMemDep_4 (mvPolynomialInProof_89 p K n den num) (t₀ * (n * c + 1))
    (denMemAdd hID hRD den num hden hnum h0 hτ) I
  refine qMemDep_9 (mulMemDep (depMembership I hA) (mulMemDep hden0Impl hDenIdentity_5)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - asIdealEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hBlockTriangularEqBy, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * realInProof_31 - (n * t₀ * c) * hLamIdentity_4
  rw [he]
  have h1 : t₀ * asIdealEqP p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := degreeNonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section maximalIdealIdentity
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem depMembership_22 {ι : Type} {ω : ι → ℝ} : (1 : MatrixCoeffCarrier K n ι) ∈ submoduleDep_2 p _ K ω 0 := by
  classical
  refine depIffSupport_2.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [asIdealEqP]

theorem depBound_7 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    submoduleDep p (fun _ : ι => n) K ω a * submoduleDep p _ K ω a' ≤ submoduleDep p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mulMemDep hx hy

theorem mulLeAdd_10 {ι κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (w w' : ℝ) :
    submoduleInProof_57 p K n w r * submoduleInProof_57 p K n w' r ≤ submoduleInProof_57 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mulMemDep_3 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem mulMemAdd_19 {ι κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (a : ℝ) {w w' : ℝ}
    {x y : MatrixCoeffCarrier K n ι}
    (hx : x ∈ submoduleInProof_57 p K n w r * submoduleDep p _ K 1 (a * w))
    (hy : y ∈ submoduleInProof_57 p K n w' r * submoduleDep p _ K 1 (a * w')) :
    x * y ∈ submoduleInProof_57 p K n (w + w') r * submoduleDep p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (mulLeAdd_10 r w w') (depBound_7 _ _) h

theorem mulMembership_40 {ι κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (a : ℝ) :
    (1 : MatrixCoeffCarrier K n ι) ∈ submoduleInProof_57 p K n 0 r * submoduleDep p _ K 1 (a * 0) := by
  rw [← mul_one (1 : MatrixCoeffCarrier K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, depMembership_22, by
      simp only [AlgHom.toLinearMap_apply, map_one]⟩) (depMembership_15 le_rfl)

theorem monomialMemMul {ι κ σ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι))
    (z : Pt p σ (MatrixCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : elimInr fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ submoduleInProof_57 p K n (natDegreeBound p v) r * submoduleDep p _ K 1
        (a * natDegreeBound p v))
    (I : ProjectiveVarietiesCondition fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ submoduleInProof_57 p K n (asIdealEqP p 1 I) r * submoduleDep p _ K 1 (a * asIdealEqP p 1 I) := by
  classical
  have hpowImpl : ∀ (v : elimInr fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      submoduleInProof_57 p K n (k * natDegreeBound p v) r * submoduleDep p _ K 1 (a * (k * natDegreeBound p v)) := by
    intro v k
    induction k with
    | zero => simpa using mulMembership_40 r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact mulMemAdd_19 r a ih (hz v)
  have key : ∀ s : Finset (elimInr fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submoduleInProof_57 p K n (∑ v ∈ s, (I v : ℝ) * natDegreeBound p v) r * submoduleDep p _ K 1
          (a * ∑ v ∈ s, (I v : ℝ) * natDegreeBound p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using mulMembership_40 r a
    | insert v s hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      exact mulMemAdd_19 r a (hpowImpl v (I v)) ih
  have e : asIdealEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * natDegreeBound p v := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem powBoundInProof_511 {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : MatrixCoeffCarrier K n ι} (hn : 0 < n)
    {I : ProjectiveVarietiesCondition fun _ : κ => n} {x : ℕ} (hI : asIdealEqP p 1 I ≤ x)
    (hQ : Q ∈ submoduleDep p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    depInProof_2 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - depInProof_2 p I)) ∈ submoduleDep p _ K τ (n * a * (x - asIdealEqP p 1 I)) := by
  set L := depInProof_2 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq0Impl : 0 < q := by positivity
  have realInProof_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have hLamIdentity_4 : (L : ℝ) * q = asIdealEqP p 1 I := by
    rw [powIdentity_39, hq, mul_div_assoc]
  have hOneLeLog : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [hLamIdentity_4, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realInProof_31, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 hq0Impl
  refine ⟨hOneLeLog, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - asIdealEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hOneLeLog, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * realInProof_31 - (n * a) * hLamIdentity_4
  have h := powMemDep hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end maximalIdealIdentity

theorem denNum_7 : ArithmeticSubmoduleMatrixCondition_13 := by
  intro evalEvalInProof_14 subfieldInvFun hRD p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEqInProof_34 b A htbImpl hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htbImpl
  have hR1 := hRD p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have hden0Impl := (hR1 0 hn).1
  set f : ProjectiveVarietiesCondition (fun _ : α ⊕ β => n) → MatrixCoeffCarrier K n (α ⊕ β) := fun I => D p K I A *
    ((wittVector_30 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depInProof_2 p I)) *
      ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) with hf
  have hlowImpl : aevalIdentityInl p K n (β := β) den ^ (n * (b - t)) * posBound p K n den num t A =
      ∑ I ∈ depInProof_20 p (fun _ : α ⊕ β => n) t, f I := by
    rw [denIdentity_4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (powBoundInProof_511 hn (iffMemFilterMemToFinset.1 hI).le hden0Impl).1
    have hLbImpl : depInProof_2 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ htbImpl)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - depInProof_2 p I) =
        n * (p ^ (n - 1) * b - depInProof_2 p I) := by
      zify [htbImpl, hL, hLbImpl]
      ring
    simp only [hf, aevalIdentityInl, wittVector_30]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (depInProof_30 p (fun _ : α ⊕ β => n) b)
    (fun I => asIdealEqP p 1 I < t) f
  have hRangeIdentity_5 : (depInProof_30 p (fun _ : α ⊕ β => n) b).filter (fun I => asIdealEqP p 1 I < t) =
      depInProof_20 p _ t := by
    ext I
    simp only [depInProof_20, depInProof_30, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have hSumEqDen : ∑ I ∈ depInProof_30 p (fun _ : α ⊕ β => n) b, f I = 0 :=
      evalEvalInProof_14 p K n α β den num b A hn hEqInProof_34 hA hV
  rw [hRangeIdentity_5, hSumEqDen] at hsplit
  rw [hlowImpl, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have hIntegrableGt_2 : asIdealEqP p 1 I ≤ b := by
    have := hI.1
    simp only [depInProof_30, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have hCardBound_14 : (t : ℝ) ≤ asIdealEqP p 1 I := not_lt.1 hI.2
  have hd0Impl : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hm := monomialMemMul (rel p K n den num) (mvPolynomialInProof_89 p K n den num)
      (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [mvPolynomialInProof_89]
      · have := subfieldInvFun p K n α β den num c hden hnum l v.1.2 v.2
        simpa [natDegreeBound, mul_assoc] using this) I
  have hRelIdentity_5 : submoduleInProof_57 p K n (asIdealEqP p 1 I) (rel p K n den num) ≤
      maximalIdealIdentity p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨depIffSupport_3.2 fun a ha => (depIffSupport_2.1 hQ a ha).symm ▸ hCardBound_14,
      depIffSupport.2 fun a ha => (depIffSupport_2.1 hQ a ha).symm ▸ hIntegrableGt_2⟩
  have hpowImpl := (powBoundInProof_511 hn hIntegrableGt_2 hden0Impl).2
  have hy := mulMemDep (depMembership I hA) hpowImpl
  have hx := Submodule.mul_mem_mul (mul_le_mul' hRelIdentity_5 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * asIdealEqP p 1 I + ((b : ℝ) - asIdealEqP p 1 I + n * (1 * c) * (b - asIdealEqP p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * asIdealEqP p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1) * (D p K I A *
      (wittVector_30 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depInProof_2 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((depBound_7 _ _).trans fun Q hQ => qMemDep_9 hQ hle) hx

end Arithmetic.WittVectorMethod.CharPElimination
