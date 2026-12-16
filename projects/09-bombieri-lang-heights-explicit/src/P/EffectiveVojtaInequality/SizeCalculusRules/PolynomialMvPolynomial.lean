module

public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

section Ideals

private theorem powMembership_75 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) {J K : Ideal S} (hJK : ∀ a ∈ J, D a ∈ K) :
    ∀ n, ∀ a ∈ J ^ (n + 1), D a ∈ J ^ n * K := by
  intro n
  induction n with
  | zero => simpa using hJK
  | succ n ih =>
    intro a ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun _ _ h₁ h₂ => ?_
    swap
    · rw [map_add]
      exact add_mem h₁ h₂
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem ?_ (Ideal.mul_mem_mul hc (hJK b hb))
    rw [pow_succ', mul_assoc]
    exact Ideal.mul_mem_mul hb (ih c hc)

end Ideals

variable {ι F : Type} [Field F]

private theorem pderivIdentity_38 {σ A : Type*} [Fintype σ] [CommRing A] [Algebra F A]
    (D : Derivation F A A) (φ : MvPolynomial σ ℤ →+* A) (Q : MvPolynomial σ ℤ) :
    D (φ Q) = ∑ o, φ (pderiv o Q) * D (φ (X o)) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p o hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, apply_ite φ, mul_comm, mul_left_comm]

private theorem derivationIdentity_126 [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : AevalPderivCondition T ρ x) :
    ∃ D : ι → Derivation F (MvPolynomial ι F) (MvPolynomial ι F), ∀ i ∉ T, ∀ j ∉ T,
      eval x (D j (map (Int.castRingHom F) (ρ i))) = if i = j then 1 else 0 := by
  classical
  let M : Matrix {i // i ∉ T} {i // i ∉ T} F := fun i l => aeval x (pderiv (l : ι) (ρ i))
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hw0
    have hvImpl := hx.2 (fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩) (fun l hl => by simp [hl])
      fun i hi => by
        have h₁ : ∀ l : {l // l ∈ T}, (if hl : (l : ι) ∈ T then 0 else w ⟨l, hl⟩) = 0 :=
          fun l => by simp [l.2]
        have h₂ : ∀ l : {l // l ∉ T}, (if hl : (l : ι) ∈ T then 0 else w ⟨l, hl⟩) = w l :=
          fun l => by simp [l.2]
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        have := congr_fun hw ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, M, Pi.zero_apply] at this
        simp only [h₁, h₂, zero_mul, Finset.sum_const_zero, zero_add]
        simpa [mul_comm] using this
    funext l
    simpa [l.2] using congr_fun hvImpl l.1
  refine ⟨fun j => if hj : j ∈ T then 0 else ∑ l : {i // i ∉ T}, M⁻¹ l ⟨j, hj⟩ • pderiv (l : ι),
    fun i hi j hj => ?_⟩
  have := congr_fun (congr_fun (Matrix.mul_nonsing_inv M hM) ⟨i, hi⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply] at this
  simp only [Matrix.one_apply, Subtype.mk.injEq] at this
  rw [← this]
  simp [hj, pderiv_map, M, aeval_def, algebraMap_int_eq, mul_comm]

private theorem killComplEqCoeff {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial τ R) (r : σ →₀ ℕ) :
    (killCompl hf P).coeff r = P.coeff (r.mapDomain f) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [killCompl_monomial_eq_monomial_comapDomain_of_subset hf c hs, coeff_monomial,
        coeff_monomial]
      conv_rhs => rw [← s.mapDomain_comapDomain f hf hs]
      simp only [(Finsupp.mapDomain_injective hf).eq_iff]
    · have hNeInProof : s ≠ r.mapDomain f := by
        rintro rfl
        refine hs fun a ha => ?_
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
        exact ⟨b, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNeInProof]
  | add p q hp hq => simp [hp, hq]

private theorem killComplIdentity {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial τ ℤ) (γ : τ →₀ ℕ) {o : τ}
    (ho : o ∉ Set.range f) :
    killCompl hf ((pderiv o P).divMonomial γ) =
      C ((γ o + 1 : ℕ) : ℤ) * killCompl hf (P.divMonomial (γ + Finsupp.single o 1)) := by
  ext r
  rw [coeff_C_mul, killComplEqCoeff, killComplEqCoeff, coeff_divMonomial, coeff_divMonomial,
    coeff_pderiv]
  simp [Finsupp.mapDomain_of_notMem_range _ _ ho, add_right_comm, mul_comm]

private theorem cNeKillCompl {σ τ : Type*} [DecidableEq τ] {f : σ → τ}
    (hf : Function.Injective f) (l : List τ) (hl : ∀ o ∈ l, o ∉ Set.range f)
    (P : MvPolynomial τ ℤ) :
    ∃ c : ℕ, c ≠ 0 ∧ killCompl hf (l.foldl (fun q o => pderiv o q) P) =
      C (c : ℤ) * killCompl hf (P.divMonomial (Multiset.toFinsupp (l : Multiset τ))) := by
  induction l generalizing P with
  | nil => exact ⟨1, one_ne_zero, by simp [divMonomial_zero]⟩
  | cons o l ih =>
    obtain ⟨c, hc, hcP⟩ := ih (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) (pderiv o P)
    refine ⟨c * (Multiset.toFinsupp (l : Multiset τ) o + 1), by positivity, ?_⟩
    rw [List.foldl_cons, hcP, killComplIdentity hf _ _ (hl o List.mem_cons_self),
      ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, add_comm (Finsupp.single o 1), ← mul_assoc, ← C_mul]
    push_cast
    rfl

private theorem boundedDegree_24 {σ τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : Bounded g P) (H : MvPolynomial σ ℤ) (e : (σ →₀ ℕ) → τ →₀ ℕ)
    (he : Function.Injective e) (hcoeff : ∀ r, H.coeff r = P.coeff (e r))
    (hdegImpl : ∀ r, (r.sum fun _ k => k) ≤ (e r).sum fun _ k => k) : Bounded g H := by
  have hsupp : ∀ r ∈ H.support, e r ∈ P.support := fun r hr => by
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hr
  refine ⟨Finset.sup_le fun r hr => (hdegImpl r).trans ((le_totalDegree (hsupp r hr)).trans hP.1), ?_⟩
  calc ∑ r ∈ H.support, (H.coeff r).natAbs
      = ∑ s ∈ H.support.map ⟨e, he⟩, (P.coeff s).natAbs := by simp [hcoeff]
    _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum_of_subset fun s hs => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hs
        exact hsupp r hr
    _ ≤ 2 ^ g := hP.2

private theorem monomialMemIdeal_2 {τ : Type*} [DecidableEq τ] {S : Set τ}
    (s : Multiset τ) (hs : ∀ o ∈ s, o ∈ S) :
    monomial (Multiset.toFinsupp s) (1 : ℤ) ∈ Ideal.span (X '' S) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons o s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      monomial_single_add, pow_one, Multiset.card_add, Multiset.card_singleton, add_comm,
      pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨o, hs o (by simp), rfl⟩)
      (ih fun o' ho' => hs o' (by simp [ho']))

private theorem oIdentity_3 {T : Finset ι} {o : Option ι}
    (ho : o ∉ Set.range (Option.map (Subtype.val : T → ι))) : ∃ i ∉ T, o = some i := by
  rcases o with _ | i
  · exact absurd ⟨none, rfl⟩ ho
  · exact ⟨i, fun hi => ho ⟨some ⟨i, hi⟩, rfl⟩, rfl⟩

private noncomputable def idealMvPolynomial_50 (T : Finset ι) : Ideal (MvPolynomial (Option ι) ℤ) :=
  Ideal.span (X '' (Set.range (Option.map (Subtype.val : T → ι)))ᶜ)

open scoped Classical in
private noncomputable def filterRange_2 (T : Finset ι) (s : Option ι →₀ ℕ) : Option ι →₀ ℕ :=
  s.filter (· ∉ Set.range (Option.map (Subtype.val : T → ι)))

open scoped Classical in
private noncomputable def filterRange_3 (T : Finset ι) (s : Option ι →₀ ℕ) : Option ι →₀ ℕ :=
  s.filter (· ∈ Set.range (Option.map (Subtype.val : T → ι)))

private theorem filterRangeEqS (T : Finset ι) (s : Option ι →₀ ℕ) :
    filterRange_3 T s + filterRange_2 T s = s := by
  classical
  exact Finsupp.filter_add_filter_not s _

private theorem filterRangeSupport (T : Finset ι) (s : Option ι →₀ ℕ) :
    ↑(filterRange_3 T s).support ⊆ Set.range (Option.map (Subtype.val : T → ι)) := fun _ ho => by
  classical
  exact (Finset.mem_filter.mp ho).2

private theorem rangeSubtype {T : Finset ι} {s : Option ι →₀ ℕ}
    {o : Option ι} (ho : o ∈ Finsupp.toMultiset (filterRange_2 T s)) :
    o ∉ Set.range (Option.map (Subtype.val : T → ι)) := by
  classical
  rw [Finsupp.mem_toMultiset] at ho
  exact (Finset.mem_filter.mp ho).2

private theorem pderivMembership_3 {T : Finset ι} {o : Option ι}
    (ho : o ∈ Set.range (Option.map (Subtype.val : T → ι))) {a : MvPolynomial (Option ι) ℤ}
    (ha : a ∈ idealMvPolynomial_50 T) : pderiv o a ∈ idealMvPolynomial_50 T := by
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨o', ho', rfl⟩ := hb
    rw [pderiv_X_of_ne]
    · exact zero_mem _
    rintro rfl
    exact ho' ho
  | zero => simp
  | add b c _ _ hb hc =>
    rw [map_add]
    exact add_mem hb hc
  | smul r b hb ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hb)

variable (F) in
private noncomputable def mvPolynomialInProof_50 [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (h : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ →+* MvPolynomial ι F :=
  (map (Int.castRingHom F)).comp
    (aeval fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i).toRingHom

private theorem mvPolynomialMemRingHom_3 [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hρ : ∀ i ∉ T, aeval x (ρ i) = 0) (h : MvPolynomial ι ℤ)
    {Q : MvPolynomial (Option ι) ℤ} {k : ℕ} (hQ : Q ∈ idealMvPolynomial_50 T ^ k) :
    mvPolynomialInProof_50 F T ρ h Q ∈ RingHom.ker (eval x) ^ k := by
  have hle : (idealMvPolynomial_50 T).map (mvPolynomialInProof_50 F T ρ h) ≤ RingHom.ker (eval x) := by
    rw [Ideal.map_le_iff_le_comap, idealMvPolynomial_50, Ideal.span_le]
    rintro _ ⟨o, ho, rfl⟩
    obtain ⟨i, hi, rfl⟩ := oIdentity_3 ho
    simpa [mvPolynomialInProof_50, hi, aeval_def, algebraMap_int_eq] using hρ i hi
  refine Ideal.pow_right_mono hle k ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hQ

private theorem evalEqAeval_49 [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hρ : ∀ i ∉ T, aeval x (ρ i) = 0) (h : MvPolynomial ι ℤ)
    (Q : MvPolynomial (Option ι) ℤ) :
    eval x (mvPolynomialInProof_50 F T ρ h Q) = aeval (fun o : Option T => o.elim (aeval x h) fun t => x t)
      (killCompl (Option.map_injective Subtype.val_injective) Q) := by
  have hf : Function.Injective (Option.map (Subtype.val : T → ι)) :=
    Option.map_injective Subtype.val_injective
  suffices (eval x).comp (mvPolynomialInProof_50 F T ρ h) =
      (aeval fun o : Option T => o.elim (aeval x h) fun t => x t).toRingHom.comp
        (killCompl hf).toRingHom from congr($this Q)
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun o => ?_
  · simp
  rcases o with _ | i
  · have := killCompl_rename_app hf (X none : MvPolynomial (Option T) ℤ)
    simp only [rename_X, Option.map_none] at this
    simp [mvPolynomialInProof_50, this, aeval_def, algebraMap_int_eq]
  · by_cases hi : i ∈ T
    · have := killCompl_rename_app hf (X (some ⟨i, hi⟩) : MvPolynomial (Option T) ℤ)
      simp only [rename_X, Option.map_some] at this
      simp [mvPolynomialInProof_50, hi, this]
    · have : killCompl hf (X (some i) : MvPolynomial (Option ι) ℤ) = 0 := by
        refine killCompl_monomial_eq_zero_of_notMem_range hf 1 (a := some i) (by simp) ?_
        rintro ⟨_ | ⟨t, ht⟩, hto⟩
        · cases hto
        · cases hto
          exact hi ht
      simpa [mvPolynomialInProof_50, hi, this, aeval_def, algebraMap_int_eq] using hρ i hi

private theorem aevalEqZero_126 [Finite ι] [DecidableEq ι] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} (hρ : ∀ i ∉ T, aeval x (ρ i) = 0)
    (h : MvPolynomial ι ℤ) {D : ι → Derivation F (MvPolynomial ι F) (MvPolynomial ι F)}
    (hD : ∀ i ∉ T, ∀ j ∉ T,
      eval x (D j (map (Int.castRingHom F) (ρ i))) = if i = j then 1 else 0)
    (l : List (Option ι)) (hl : ∀ o ∈ l, o ∉ Set.range (Option.map (Subtype.val : T → ι)))
    (Q : MvPolynomial (Option ι) ℤ) (hQ : Q ∈ idealMvPolynomial_50 T ^ l.length)
    (hQx : mvPolynomialInProof_50 F T ρ h Q ∈ RingHom.ker (eval x) ^ (l.length + 1)) :
    aeval (fun o : Option T => o.elim (aeval x h) fun t => x t)
      (killCompl (Option.map_injective Subtype.val_injective)
        (l.foldl (fun q o => pderiv o q) Q)) = 0 := by
  have := Fintype.ofFinite ι
  induction l generalizing Q with
  | nil =>
    rw [List.foldl_nil, ← evalEqAeval_49 hρ]
    simpa using hQx
  | cons o l ih =>
    obtain ⟨j, hj, rfl⟩ := oIdentity_3 (hl o List.mem_cons_self)
    rw [List.length_cons] at hQ hQx
    refine ih (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) _ ?_ ?_
    · simpa using powMembership_75 (pderiv (some j)) (K := ⊤)
        (fun _ _ => Submodule.mem_top) _ _ hQ
    set Φ := mvPolynomialInProof_50 F T ρ h
    have hQMembership_2 := powMembership_75 (D j) (K := ⊤) (fun _ _ => Submodule.mem_top) _ _ hQx
    rw [Ideal.mul_top, pderivIdentity_38] at hQMembership_2
    have key : Φ (pderiv (some j) Q) = ∑ o', Φ (pderiv o' Q) * D j (Φ (X o')) -
        ∑ o', Φ (pderiv o' Q) * (D j (Φ (X o')) - if o' = some j then 1 else 0) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [key]
    refine sub_mem hQMembership_2 (Ideal.sum_mem _ fun o' _ => ?_)
    by_cases ho' : o' ∈ Set.range (Option.map (Subtype.val : T → ι))
    · refine Ideal.mul_mem_right _ _ (mvPolynomialMemRingHom_3 hρ h ?_)
      rw [pow_succ]
      exact powMembership_75 _ (fun _ ha => pderivMembership_3 ho' ha) _ _ hQ
    obtain ⟨i, hi, rfl⟩ := oIdentity_3 ho'
    rw [pow_succ]
    refine Ideal.mul_mem_mul (mvPolynomialMemRingHom_3 hρ h ?_) ?_
    · simpa using powMembership_75 (pderiv (some i)) (K := ⊤)
        (fun _ _ => Submodule.mem_top) _ _ hQ
    rw [RingHom.mem_ker, map_sub]
    simp [Φ, mvPolynomialInProof_50, hi, hD i hi j hj]

theorem polynomialMvPolynomial_13 : PrimeCharPCondition_26 := by
  intro ι F _ _ _ _ T ρ x h g hx hW
  obtain ⟨W, hPolynomialGtAlgebraMap, hsizeInProof_2, hWx⟩ := hW
  obtain ⟨D, hD⟩ := derivationIdentity_126 T ρ x hx
  have hf : Function.Injective (Option.map (Subtype.val : T → ι)) :=
    Option.map_injective Subtype.val_injective
  obtain ⟨s₀, hs₀, hminImpl⟩ := W.support.exists_min_image
    (fun s => Multiset.card (Finsupp.toMultiset (filterRange_2 T s)))
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hPolynomialGtAlgebraMap))
  set l := (Finsupp.toMultiset (filterRange_2 T s₀)).toList
  have hl : ∀ o ∈ l, o ∉ Set.range (Option.map (Subtype.val : T → ι)) :=
    fun o ho => rangeSubtype (Multiset.mem_toList.mp ho)
  have hWmem : W ∈ idealMvPolynomial_50 T ^ l.length := by
    rw [Multiset.length_toList, W.as_sum]
    refine Ideal.sum_mem _ fun s hs => ?_
    rw [← filterRangeEqS T s, ← mul_one (W.coeff _), ← monomial_mul_monomial]
    refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (hminImpl s hs) ?_)
    have := monomialMemIdeal_2 (S := (Set.range (Option.map (Subtype.val : T → ι)))ᶜ)
      (Finsupp.toMultiset (filterRange_2 T s)) fun _ => rangeSubtype
    rwa [Finsupp.toMultiset_toFinsupp] at this
  have hContDiffOnEqProdMk : mvPolynomialInProof_50 F T ρ h W = 0 := by
    have : (aeval fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W = 0 := by
      convert hWx using 3 <;>
        exact Algebra.algebra_ext _ _ fun r => by rw [eq_intCast, eq_intCast]
    simp only [mvPolynomialInProof_50, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, this,
      map_zero]
  have hvan := aevalEqZero_126 hx.1 h hD l hl W hWmem
    (by rw [hContDiffOnEqProdMk]; exact zero_mem _)
  obtain ⟨c, hc, hcWImpl⟩ := cNeKillCompl hf l hl W
  rw [hcWImpl, map_mul, aeval_C, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp] at hvan
  unfold AlgOfSize Exceptional
  refine ⟨killCompl hf (W.divMonomial (filterRange_2 T s₀)), fun h0 => ?_, ?_, by simpa [hc] using hvan⟩
  · have := congr_arg (fun P : MvPolynomial (Option T) ℤ =>
      P.coeff ((filterRange_3 T s₀).comapDomain _ hf.injOn)) h0
    simp only [killComplEqCoeff, coeff_divMonomial,
      Finsupp.mapDomain_comapDomain _ hf _ (filterRangeSupport T s₀), add_comm (filterRange_2 T s₀),
      filterRangeEqS] at this
    exact mem_support_iff.mp hs₀ (by simpa using this)
  refine boundedDegree_24 hsizeInProof_2 _ (fun r => filterRange_2 T s₀ + r.mapDomain _)
    (fun r₁ r₂ hr => Finsupp.mapDomain_injective hf (add_left_cancel hr))
    (fun r => by rw [killComplEqCoeff, coeff_divMonomial]) fun r => ?_
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  exact Nat.le_add_left _ _

end Arithmetic.V.EffectiveForm.SizeCalculus
