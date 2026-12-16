import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition
import P.NumberFieldHouses.HouseAndTraceBounds.HuFractionalIdeal

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section ExpSymSubmoduleValuationSubringData
variable {R : Type} [CommRing R] {r : ℕ}

private lemma finsuppIdentity_53 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma finsuppIdentity_88 {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : DegreeCoeffCondition 2 A B := by
  intro μ hμ
  rcases finsuppIdentity_53 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma DegreeCoeffCondition.hahnSeriesEqPowerSeries {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCondition 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma DegreeCoeffCondition.coeffIdentity_118 {A B : MvPolynomial (Fin r) R} (h : DegreeCoeffCondition 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma mvPolynomialCoeff_7 (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end ExpSymSubmoduleValuationSubringData

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma coeffEqAeval_4 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolynomialInProof_25 s P).coeff 0 = aeval s P := by
  change constantCoeff (mvPolynomialInProof_25 s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_25]
  | add p q hp hq => simp only [mvPolynomialInProof_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolynomialInProof_25, map_mul, aeval_X] at *; rw [hp]; simp

private lemma pderivIdentity_19 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (mvPolynomialInProof_25 s P) = mvPolynomialInProof_25 s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_25]
  | add p q hp hq => simp only [mvPolynomialInProof_25, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvPolynomialInProof_25, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma coeffEqAeval_7 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolynomialInProof_25 s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (mvPolynomialInProof_25 s P) 0
  rw [pderivIdentity_19, coeffEqAeval_4] at h
  simpa using h.symm

private lemma surjectiveGtMvPolynomial (hs : Function.Surjective (valueImpl s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [valueImpl, phaseInProof]

private def evalLeUniv (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma aevalIdentity_286 (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    evalLeUniv s P j = aeval s (pderiv j P) := rfl

private lemma addIdentity_285 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P + Q) = evalLeUniv s P + evalLeUniv s Q := by
  ext j; simp [evalLeUniv]

private lemma subIdentity_100 (P Q : MvPolynomial (Fin r) ℤ) : evalLeUniv s (P - Q) = evalLeUniv s P - evalLeUniv s Q := by
  ext j; simp [evalLeUniv]

private lemma mulEqAeval_5 (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P * Q) = aeval s P • evalLeUniv s Q + aeval s Q • evalLeUniv s P := by
  ext j; simp [evalLeUniv, Derivation.leibniz]

private lemma powEqAeval_7 (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    evalLeUniv s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • evalLeUniv s P := by
  ext j; simp [evalLeUniv]; ring

private lemma singleIdentity_67 (i : Fin r) : evalLeUniv s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [evalLeUniv, pderiv_X]
  · simp [evalLeUniv, pderiv_X, h, Ne.symm h]

private lemma subEqSingle (i : Fin r) (v : ℤ) : evalLeUniv s (X i - C v) = Pi.single i 1 := by
  rw [subIdentity_100, ← singleIdentity_67 s i]
  ext j; simp [evalLeUniv]

private def submoduleInProof_202 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g}

private lemma aevalIdentity_299
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ submoduleInProof_202 s) : ∃ P, aeval s P = 0 ∧ evalLeUniv s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [evalLeUniv]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], addIdentity_285 s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [mulEqAeval_5, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma wEqCoeff {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma topLeL {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [wEqCoeff x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma topBound_15 {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (hJImpl : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl hJImpl) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma pLeIdeal {P : Ideal (𝓞 F)} [hSubringGtMvPolynomial : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (hPMembership_2 : θ ∈ P) (hIsNonarchimedeanBound : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP hSubringGtMvPolynomial.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at hassoc
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 hPMembership_2) (Ideal.pow_le_self two_ne_zero)
    rw [hassoc, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact hSubringGtMvPolynomial.ne_top hle
  · rw [hassoc, pow_one]
  · rw [hassoc] at hmem
    exact absurd hmem hIsNonarchimedeanBound

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma singleSubmodule_3
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [hSubringGtMvPolynomial : P.IsMaximal] (hP : P ≠ ⊥) (hPMembership_2 : θ ∈ P)
    (hIsNonarchimedeanBound : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submoduleInProof_202 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submoduleInProof_202 s) ⊔ P • ⊤ with hK'
  have hsmulImpl : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → evalLeUniv s Q' ∈ K' → evalLeUniv s Q ∈ K' := by
    intro Q Q' h h'
    have hd : evalLeUniv s Q - evalLeUniv s Q' ∈ K' := by
      rw [← subIdentity_100]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [mulEqAeval_5]
      exact K'.add_mem (hsmulImpl _ ha _) (hsmulImpl _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [addIdentity_285]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have algebraMapInProof_168 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → evalLeUniv s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (pLeIdeal hP hPMembership_2 hIsNonarchimedeanBound hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, algebraMapInProof_168]) ?_
    rw [addIdentity_285, mulEqAeval_5, subEqSingle, algebraMapInProof_168]
    refine K'.add_mem (K'.add_mem ?_ (hsmulImpl _ hPMembership_2 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have hpowImpl : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hallImpl : ∀ Q, evalLeUniv s Q ∈ K' := by
    intro Q
    have hsplit : evalLeUniv s Q =
        evalLeUniv s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + evalLeUniv s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [subIdentity_100, sub_add_cancel]
    rw [hsplit, powEqAeval_7]
    exact K'.add_mem (hP1 _ (hpowImpl (aeval s Q)) _ (by simp)) (hsmulImpl _ (P.mul_mem_right _ hq) _)
  exact topLeL fun i => singleIdentity_67 s i ▸ hallImpl (X i)

private lemma singleSubmodule_2
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (hValueNonneg : δ ≠ 0)
    (idealInProof_70 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submoduleInProof_202 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submoduleInProof_202 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submoduleInProof_202 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact hValueNonneg (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have integerInProof_21 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := idealInProof_70 p inferInstance integerInProof_21
      exact topBound_15 (singleSubmodule_3 s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have hTrdegEqBy : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [wEqCoeff x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl hTrdegEqBy)

private lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma houseLeB_4 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma powMembership_32 (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ finrankExp F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have hspanImpl : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hspanImpl]
  have hNeInProof : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => hspanImpl (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (hNeInProof P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (hNeInProof P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := huFractionalIdeal F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P hSubringGtMvPolynomial hInvAntiIdentity => ?_⟩
  · have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
    have h := houseLeB_4 ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (houseBound w _) hμ)
    simpa [house_pow] using h
  · have errInProof_14 : P ∈ S := (hmem P).2 ⟨hSubringGtMvPolynomial.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hInvAntiIdentity⟩
    have h1 : y - x ⟨P, errInProof_14⟩ ∈ P ^ 2 := hy P errInProof_14
    have hd2Impl : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hInvAntiIdentity 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, errInProof_14⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 hd2Impl
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, errInProof_14⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, errInProof_14⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem powMembershipHsurj : NumberFieldHouseCondition_3 := by
  intro F _ _ δ hδ
  obtain ⟨θ, logHeightInProof_14, hθ⟩ := powMembership_32 δ hδ
  refine ⟨θ, logHeightInProof_14, fun r s i₁ v hs hsurj matrixInProof_954 i => ?_⟩
  have hMvPolynomialEqBy_5 := surjectiveGtMvPolynomial s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ submoduleInProof_202 s := by
    intro i
    obtain ⟨P, hP⟩ := matrixInProof_954 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.hahnSeriesEqPowerSeries
      rw [coeffEqAeval_4] at h
      simpa using h
    · ext j
      have h := hP.coeffIdentity_118 j
      rw [coeffEqAeval_7] at h
      rw [aevalIdentity_286, h, coeff_C_mul, mvPolynomialCoeff_7]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ submoduleInProof_202 s :=
    singleSubmodule_2 s hMvPolynomialEqBy_5 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := aevalIdentity_299 s hMvPolynomialEqBy_5 hz
  refine ⟨a, P, finsuppIdentity_88 ?_ fun j => ?_⟩
  · rw [coeffEqAeval_4, hP0]
    simp
  · rw [coeffEqAeval_7, coeff_sub, coeff_C_mul, mvPolynomialCoeff_7, mvPolynomialCoeff_7,
      ← aevalIdentity_286]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem arithmeticAllDegreesForm_39 : NumberFieldHouseCondition_3 := powMembershipHsurj

end Arithmetic.AllDegreesForm
