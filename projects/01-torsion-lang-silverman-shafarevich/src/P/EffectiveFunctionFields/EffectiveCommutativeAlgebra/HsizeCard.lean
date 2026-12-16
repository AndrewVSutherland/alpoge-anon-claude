module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm
open scoped Polynomial

private theorem natDegreeEqProd {R : Type*} [CommRing R] {ι : Type*} (L : ι → R[X]) (b : ι → R)
    (hL : ∀ i, (L i).natDegree ≤ 1) (hb : ∀ i, (L i).coeff 1 = b i) (s : Finset ι) (m : ι → ℕ) :
    (∏ i ∈ s, L i ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
      (∏ i ∈ s, L i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, b i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (L j ^ m j).natDegree ≤ m j :=
      (Polynomial.natDegree_pow_le_of_le _ (hL j)).trans (by simp)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    have hc := Polynomial.coeff_pow_of_natDegree_le (m := m j) (hL j)
    rw [mul_one] at hc
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, hc, hb, ih.2]

private theorem aevalEqAlgebraMap_23 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    (Q : MvPolynomial ι R) (w : ι → S) (a : ι → R) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).natDegree ≤ d ∧
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).coeff d =
        algebraMap R S (eval a (homogeneousComponent d Q)) := by
  classical
  set L : ι → S[X] := fun i =>
    Polynomial.C (algebraMap R S (a i)) * Polynomial.X + Polynomial.C (w i)
  have key := fun e : ι →₀ ℕ => natDegreeEqProd L (fun i => algebraMap R S (a i))
    (fun i => Polynomial.natDegree_linear_le) (fun i => by simp [L]) e.support e
  have hdegImpl : ∀ e ∈ Q.support, ∑ i ∈ e.support, e i ≤ d := fun e he => (le_totalDegree he).trans hd
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by simpa using (key e).1.trans (hdegImpl e he))
  rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [Finsupp.degree_apply] at h
    subst h
    rw [(key e).2, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    simp
  · have hlt : ∑ i ∈ e.support, e i < d :=
      lt_of_le_of_ne (hdegImpl e he) (by rwa [Finsupp.degree_apply] at h)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key e).1.trans_lt hlt), mul_zero]


private theorem mvPolynomialNeZero_5 {R ι : Type*} [CommRing R]
    {Q : MvPolynomial ι R} (hQ : Q ≠ 0) : homogeneousComponent Q.totalDegree Q ≠ 0 := by
  obtain ⟨e, he, hed⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.mpr hQ)
    fun s => s.sum fun _ k => k
  intro h0
  have hdegImpl : e.degree = Q.totalDegree := by rw [Finsupp.degree_apply]; exact hed.symm
  have hc := congrArg (fun p : MvPolynomial ι R => p.coeff e) h0
  simp only [coeff_homogeneousComponent, hdegImpl, ite_true] at hc
  exact mem_support_iff.mp he (by simpa using hc)

private theorem totalDegreeNeZero_2 {F ι : Type*} [Field F] [CharZero F] [Finite ι]
    {Q : MvPolynomial ι F} (hQ : Q ≠ 0) : ∃ a : ι → ℕ, (∀ i, a i ≤ Q.totalDegree) ∧
      eval (fun i => (a i + 1 : F)) (homogeneousComponent Q.totalDegree Q) ≠ 0 := by
  classical
  by_contra! h
  set d := Q.totalDegree
  let S : ι → Finset F := fun _ => (Finset.range (d + 1)).image fun m : ℕ => (m + 1 : F)
  have hS : ∀ i, (S i).card = d + 1 := fun i => by
    rw [Finset.card_image_of_injective _ fun m n hmn => by simpa using hmn, Finset.card_range]
  refine mvPolynomialNeZero_5 hQ
    (eq_zero_of_eval_zero_at_prod_finset _ S (fun i => ?_) fun x hx => ?_)
  · rw [hS i, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree (homogeneousComponent d Q) i).trans
      (homogeneousComponent_isHomogeneous d Q).totalDegree_le
  · choose m hm hmxImpl using fun i => Finset.mem_image.mp (hx i)
    have := h m fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))
    rwa [show x = fun i => (m i + 1 : F) from funext fun i => (hmxImpl i).symm]

private theorem aevalElim_2 {R γ ι : Type*} [CommRing R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) (i : ι) :
    aeval (Sum.elim (fun j => C (cc j)) X) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with j | j
    · simp [hp]
    · simp only [map_mul, Derivation.leibniz, pderiv_X]
      simp [Pi.single_apply, apply_ite, hp]

private theorem mvPolynomialLeTotalDegree_4 {R γ ι : Type*} [CommRing R] [Nontrivial R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P).totalDegree ≤
      P.totalDegree := by
  classical
  have h1 : ∀ v, (Sum.elim (fun j => C (cc j)) X v : MvPolynomial ι R).totalDegree ≤ 1 := by
    rintro (j | j)
    · simp
    · exact (totalDegree_X j).le
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun e he => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree he))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e v) (h1 v))


private theorem isIntegralInProof_3 {F K : Type*} [Field F] [Field K] [Algebra F K]
    {A : Subalgebra F K} {x : K} (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

private theorem isIntegralInProof_77 {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) (Q : MvPolynomial ι F) (w : ι → A) (a : ι → F) (t : K)
    (ha : eval a (homogeneousComponent Q.totalDegree Q) ≠ 0)
    (ht : aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q = 0) : IsIntegral A t := by
  set u := eval a (homogeneousComponent Q.totalDegree Q)
  set R : Polynomial A := aeval (fun i => Polynomial.C (algebraMap F A (a i)) * Polynomial.X +
    Polynomial.C (w i)) Q with hSubmoduleConditionEqMaxSubmodule
  obtain ⟨hdegImpl, hcoeff⟩ := aevalEqAlgebraMap_23 Q w a le_rfl
  rw [← hSubmoduleConditionEqMaxSubmodule] at hdegImpl hcoeff
  have hR : R.natDegree = Q.totalDegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdegImpl
    (by rw [hcoeff]; exact (map_ne_zero_iff _ (algebraMap F A).injective).mpr ha)
  refine ⟨Polynomial.C (algebraMap F A u⁻¹) * R,
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
  · rw [Polynomial.leadingCoeff, hR, hcoeff, ← map_mul, inv_mul_cancel₀ ha, map_one]
  · have logHeightLeFinrank : Polynomial.aeval t R = aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q := by
      rw [hSubmoduleConditionEqMaxSubmodule, ← AlgHom.restrictScalars_apply F, ← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f : ι → K => aeval f Q) (funext fun i => ?_)
      simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, ← IsScalarTower.algebraMap_apply]
      rw [add_comm]
      rfl
    rw [← Polynomial.aeval_def, map_mul, logHeightLeFinrank, ht, mul_zero]

private theorem isIntegralInProof_13 {F K : Type*} [Field F] [Field K] [Algebra F K]
    (B : Subalgebra F K) {s : Set K} (hs : ∀ y ∈ s, IsIntegral B y) {x : K}
    (hx : IsIntegral (Algebra.adjoin F s) x) : IsIntegral B x := by
  let C := integralClosure B K
  have hle : Algebra.adjoin F s ≤ C.restrictScalars F := Algebra.adjoin_le fun y hy => hs y hy
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : Algebra.adjoin F s →+* C := (Subalgebra.inclusion hle).toRingHom
  have hValueNonneg_34 : IsIntegral C x := ⟨p.map ψ, hp.map ψ, by rw [Polynomial.eval₂_map]; exact hpx⟩
  exact isIntegral_trans (R := B) (A := C) x hValueNonneg_34


private theorem mvPolynomialEqAeval_5 {R K γ ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (cc : γ → R) (z : ι → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) =
      aeval (Sum.elim (fun j => algebraMap R K (cc j)) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with j | j <;> simp [hp]

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hvImpl⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hvImpl⟩

private theorem algOfSize_46 {G : ℕ → ℕ} (hG : ValuationCondition G) (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G)
    (E : FieldCharZeroCharZeroQuotData) {h m n : ℕ} {u v : E.K} (hu : AlgOfSize h E.y u) (hvImpl : AlgOfSize h E.y v)
    (hm : m ≤ 2 ^ G h) (hn : n ≤ 2 ^ G h) : AlgOfSize (G^[5] h) E.y (m * u - n * v) := by
  have hu1 := algOfSize (hG.valuationStrictBound_2 h).le hu
  have hv1 := algOfSize (hG.valuationStrictBound_2 h).le hvImpl
  have hint : ∀ k : ℕ, k ≤ 2 ^ G h → AlgOfSize (G (G h)) E.y (k : E.K) := fun k hk => by
    simpa using (phiInProof_4 E (G h) u u hu1 hu1).2.2.2.2.2 k (by simpa using hk)
  have hmuImpl := (phiInProof_4 E _ _ _ (hint m hm) (algOfSize (hG.valuationStrictBound_2 _).le hu1)).2.1
  have hValuationLeOne := (phiInProof_4 E _ _ _ (hint n hn) (algOfSize (hG.valuationStrictBound_2 _).le hv1)).2.1
  rw [sub_eq_add_neg]
  exact (phiInProof_4 E _ _ _ (algOfSize (hG.valuationStrictBound_2 _).le hmuImpl) (phiInProof_4 E _ _ _ hValuationLeOne hValuationLeOne).2.2.1).1



private def CardNatAbsCondition_4 (E : FieldCharZeroCharZeroQuotData) {γ ι : Type} [Fintype ι] (c : γ → E.K) (z : ι → E.K)
    (e : ℕ) : Prop :=
  ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), r ≤ Fintype.card ι ∧ (∀ k i, (ℓ k i).natAbs ≤ e) ∧
    (∀ k, AlgOfSize e E.y (∑ i, (ℓ k i : E.K) * z i)) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, (ℓ k i : E.K) * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (ℓ k i : E.K) * z i)) (z i)

private theorem equivFinCard_3 (E : FieldCharZeroCharZeroQuotData) {γ ι : Type} [Fintype ι]
    (c : γ → E.K) (z : ι → E.K) {h e : ℕ} (hHLeExp : h ≤ e) (he : ι → 1 ≤ e)
    (hz : ∀ i, AlgOfSize h E.y (z i)) (hind : AlgebraicIndependent (gen c) z) :
    CardNatAbsCondition_4 E c z e := by
  classical
  let σ := (Fintype.equivFin ι).symm
  have hf : ∀ k, ∑ i, (((if σ k = i then 1 else 0 : ℤ)) : E.K) * z i = z (σ k) := fun k => by
    simp
  refine ⟨Fintype.card ι, fun k i => if σ k = i then 1 else 0, le_rfl, fun k i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simpa using he i
    · simp
  · simp only [hf]
    exact ⟨fun k => algOfSize hHLeExp (hz (σ k)), hind.comp σ σ.injective,
      fun i => isIntegralInProof_3 (Algebra.subset_adjoin ⟨σ.symm i, by simp⟩)⟩

private theorem cardFam {G : ℕ → ℕ} (hG : ValuationCondition G) (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G)
    (hMem_2 : SizeCalculus.FamAlgebraicIndependentCondition_2 G) (E : FieldCharZeroCharZeroQuotData) {γ : Type} [Fintype γ] (c : γ → E.K) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (z : ι → E.K) (h : ℕ), Fintype.card ι ≤ n → E.FamImpl h c →
      E.FamImpl h z → CardNatAbsCondition_4 E c z (G^[7 * n] h) := by
  induction n with
  | zero =>
    intro ι _ z h hn _ hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hn)
    exact equivFinCard_3 E c z (hG.bLePow _ h) isEmptyElim hz.2.2
      algebraicIndependent_empty_type
  | succ n ih =>
    intro ι _ z h hn hc hz
    rw [show 7 * (n + 1) = 7 * n + 5 + 1 + 1 by ring]
    by_cases hind : AlgebraicIndependent (gen c) z
    · exact equivFinCard_3 E c z (hG.bLePow _ h)
        (fun _ => le_trans (by omega) (hG.addLeMax _ h)) hz.2.2 hind
    classical
    obtain ⟨P, hPb, hP0, i0, hNatDegreeLeN⟩ := hMem_2 E h γ ι c z hc hz hind
    let cc : γ → gen c := fun j => ⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
    let Q : MvPolynomial ι (gen c) := aeval (Sum.elim (fun j => C (cc j)) X) P
    have hQz : ∀ R : MvPolynomial (γ ⊕ ι) ℤ,
        aeval z (aeval (Sum.elim (fun j => C (cc j)) X) R : MvPolynomial ι (gen c)) =
          aeval (Sum.elim c z) R := fun R => mvPolynomialEqAeval_5 cc z R
    have hQ : Q ≠ 0 := fun h0 => hNatDegreeLeN (by
      rw [← hQz, aevalElim_2]
      simp [Q, h0])
    obtain ⟨a, sumBound, ha⟩ := totalDegreeNeZero_2 hQ
    have hdegImpl : Q.totalDegree ≤ G h := (mvPolynomialLeTotalDegree_4 cc P).trans hPb.1
    have hb : ∀ i, a i + 1 ≤ 2 ^ G h := fun i =>
      (Nat.succ_le_succ ((sumBound i).trans hdegImpl)).trans Nat.lt_two_pow_self
    have hb0Impl : ((a i0 + 1 : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    let z' : {i // i ≠ i0} → E.K := fun i =>
      ((a i0 + 1 : ℕ) : E.K) * z i - ((a i + 1 : ℕ) : E.K) * z i0
    let A := Algebra.adjoin (gen c) (Set.range z')
    let t := z i0 / ((a i0 + 1 : ℕ) : E.K)
    have hinv : ((a i0 + 1 : ℕ) : E.K)⁻¹ ∈ A := by
      simpa using A.algebraMap_mem ((a i0 + 1 : ℕ) : gen c)⁻¹
    let w : ι → A := fun i => if hi : i = i0 then 0 else
      ⟨((a i0 + 1 : ℕ) : E.K)⁻¹ * z' ⟨i, hi⟩, A.mul_mem hinv (Algebra.subset_adjoin ⟨_, rfl⟩)⟩
    have hw : ∀ i, (w i : E.K) + algebraMap (gen c) E.K ((a i + 1 : ℕ) : gen c) * t = z i := by
      intro i
      by_cases hi : i = i0
      · subst hi
        simp [w, t]
        field_simp
      · simp [w, hi, z', t]
        field_simp
        ring
    have ht : IsIntegral A t :=
      isIntegralInProof_77 A Q w (fun i => ((a i + 1 : ℕ) : gen c)) t
        (by simpa using ha) (by simp_rw [hw]; rw [hQz]; exact hP0)
    have hzAImpl : ∀ i, IsIntegral A (z i) := fun i => by
      rw [← hw i]
      exact (isIntegralInProof_3 (w i).2).add ((isIntegralInProof_3 (A.algebraMap_mem _)).mul ht)
    have hcard : Fintype.card {i // i ≠ i0} ≤ n :=
      Nat.lt_succ_iff.mp
        ((Fintype.card_subtype_lt (p := fun i => i ≠ i0) (x := i0) (by simp)).trans_le hn)
    have hmono := hG.bLePow 5 h
    obtain ⟨r, hMap_8, hr, hDecIdentity, hsize, hHsizeHcard, hint⟩ := ih _ z' (G^[5] h) hcard
      ⟨hc.1.trans hmono, hc.2.1.trans hmono, fun l => algOfSize hmono (hc.2.2 l)⟩
      ⟨hz.1.trans hmono, (Fintype.card_subtype_le _).trans (hz.2.1.trans hmono),
        fun i => algOfSize_46 hG phiInProof_4 E (hz.2.2 i) (hz.2.2 i0) (hb i0) (hb i)⟩
    have heImpl : G^[7 * n] (G^[5] h) = G^[7 * n + 5] h :=
      (Function.iterate_add_apply G (7 * n) 5 h).symm
    have hpowImpl : 2 ^ G h ≤ G^[7 * n + 5] h :=
      hG.up (hG.powLeExp (i := 1) (b := h) le_rfl) (by omega)
    have hmul : ∀ x : ℕ, x ≤ G^[7 * n] (G^[5] h) → x * 2 ^ G h ≤ G^[7 * n + 5 + 1] h :=
      fun x hx => hG.mulLeMax (hx.trans heImpl.le) hpowImpl
    have hCardIdentity_188 : Fintype.card {i // i ≠ i0} ≤ G^[7 * n + 5 + 1] h :=
      ((Fintype.card_subtype_le _).trans hz.2.1).trans (hG.bLePow _ h)
    let ℓ : Fin r → ι → ℤ := fun k i => if hi : i = i0 then
        -∑ j : {i // i ≠ i0}, hMap_8 k j * ((a j + 1 : ℕ) : ℤ)
      else hMap_8 k ⟨i, hi⟩ * ((a i0 + 1 : ℕ) : ℤ)
    have h0 : ∀ k, ℓ k i0 = -∑ j : {i // i ≠ i0}, hMap_8 k j * ((a j + 1 : ℕ) : ℤ) :=
      fun k => by simp [ℓ]
    have h1 : ∀ k (j : {i // i ≠ i0}), ℓ k j = hMap_8 k j * ((a i0 + 1 : ℕ) : ℤ) :=
      fun k j => by simp [ℓ, j.2]
    have hf : ∀ k, ∑ i, (ℓ k i : E.K) * z i = ∑ j, (hMap_8 k j : E.K) * z' j := by
      intro k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i0, h0, Int.cast_neg, Int.cast_sum, neg_mul,
        Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1]
      simp only [z']
      push_cast
      ring
    have hfam : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ j, (hMap_8 k j : E.K) * z' j :=
      funext hf
    have hℓ : ∀ k i, (ℓ k i).natAbs ≤ G^[7 * n + 5 + 1 + 1] h := by
      intro k i
      by_cases hi0Impl : i = i0
      · subst hi0Impl
        rw [h0, Int.natAbs_neg]
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ j, (hMap_8 k j * ((a j + 1 : ℕ) : ℤ)).natAbs
            ≤ ∑ _j : {j // j ≠ i}, G^[7 * n] (G^[5] h) * 2 ^ G h :=
              Finset.sum_le_sum fun j _ => by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.mul_le_mul (hDecIdentity k j) (hb j)
          _ = Fintype.card {j // j ≠ i} * (G^[7 * n] (G^[5] h) * 2 ^ G h) := by simp
          _ ≤ G^[7 * n + 5 + 1 + 1] h := hG.mulLeMax hCardIdentity_188 (hmul _ le_rfl)
      · rw [show ℓ k i = hMap_8 k ⟨i, hi0Impl⟩ * ((a i0 + 1 : ℕ) : ℤ) by simp [ℓ, hi0Impl],
          Int.natAbs_mul, Int.natAbs_natCast]
        exact hG.up ((Nat.mul_le_mul_left _ (hb i0)).trans (hmul _ (hDecIdentity k _))) (by omega)
    have hle : G^[7 * n] (G^[5] h) ≤ G^[7 * n + 5 + 1 + 1] h :=
      heImpl.le.trans (hG.powLeSize (by omega) le_rfl)
    refine ⟨r, ℓ, hr.trans (Fintype.card_subtype_le _), hℓ, fun k => ?_, ?_, fun i => ?_⟩
    · rw [hf k]
      exact algOfSize hle (hsize k)
    · rw [hfam]
      exact hHsizeHcard
    · rw [hfam]
      exact isIntegralInProof_13 _ (by rintro _ ⟨j, rfl⟩; exact hint j) (hzAImpl i)

theorem hsizeCard_2 : LiftCondition_205 := by
  intro G G' hJImpl phiInProof_4 hMem_2 E g γ ι _ _ c z hc hz
  have hG := hJImpl.1
  obtain ⟨r, ℓ, hr, hℓ, hsize, hind, hint⟩ :=
    cardFam hG phiInProof_4 hMem_2 E c (Fintype.card ι) ι z g le_rfl hc hz
  have h7 : 7 * Fintype.card ι ≤ G^[99] g :=
    calc 7 * Fintype.card ι ≤ 7 * g := Nat.mul_le_mul_left 7 hz.2.1
      _ ≤ (g + 2) ^ 2 := by
        have : (0 : ℤ) ≤ ((g : ℤ) - 2) ^ 2 := sq_nonneg _
        zify
        nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
      _ ≤ G^[99] g := hG.powLeSize (i := 1) (by norm_num) le_rfl
  have hbound : G^[7 * Fintype.card ι] g ≤ G' g :=
    (hG.powLeSize h7 le_rfl).trans (by simpa [jump] using hJImpl.2 g)
  have hg : g ≤ G' g := (hG.bLePow _ g).trans hbound
  refine ⟨r, ℓ, fun k i => (hℓ k i).trans hbound,
    ⟨hc.1.trans hg, ?_, fun k => algOfSize hbound (hsize k)⟩, hind, hint⟩
  rw [Fintype.card_fin]
  exact hr.trans (hz.2.1.trans hg)

end Arithmetic.EffectiveAlgebra
