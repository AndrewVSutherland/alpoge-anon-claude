module
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial othersInProof_2

namespace AevalIdentityCondition_4

variable (isFractionRingRingEquivOfRingEquiv : AevalIdentityCondition_4)
include isFractionRingRingEquivOfRingEquiv

private lemma aevalIdentityIdentity_78 (n : ℕ) (p q : othersInProof_2) :
    (add p q).aevalIdentity_20 n = p.aevalIdentity_20 n + q.aevalIdentity_20 n := isFractionRingRingEquivOfRingEquiv.1 n p q

private lemma aevalIdentityIdentity_69 (n : ℕ) (p q : othersInProof_2) :
    (intermediateFieldGt p q).aevalIdentity_20 n = p.aevalIdentity_20 n - q.aevalIdentity_20 n := isFractionRingRingEquivOfRingEquiv.2.1 n p q

private lemma aevalIdentityIdentity_96 (n : ℕ) (p q : othersInProof_2) :
    (mul p q).aevalIdentity_20 n = p.aevalIdentity_20 n * q.aevalIdentity_20 n := isFractionRingRingEquivOfRingEquiv.2.2.1 n p q

private lemma aevalIdentityIdentity_79 (n : ℕ) (p : othersInProof_2) (k : ℕ) :
    (pow p k).aevalIdentity_20 n = p.aevalIdentity_20 n ^ k := isFractionRingRingEquivOfRingEquiv.2.2.2.1 n p k

private lemma aevalIdentityIdentity_68 (n i : ℕ) (hi : i < n) : (existsArithmeticAbelianHeights i).aevalIdentity_20 n = X ⟨i, hi⟩ :=
  isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.1 n i hi

private lemma aevalIdentityEqPolynomial (n i : ℕ) (hi : i < n) (p : othersInProof_2) :
    (othersInProof_2.evalGt_2 i p).aevalIdentity_20 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.aevalIdentity_20 n) :=
  isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.1 n i hi p

private lemma lamEqAeval (n : ℕ) (lam : List ℤ) (p : othersInProof_2) (h : lam.length = n) :
    (flatMapTake n lam p).aevalIdentity_20 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.aevalIdentity_20 (n + 1)) :=
  isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.2.1 n lam p h

private lemma truncEqRename (n : ℕ) (p : othersInProof_2) :
    (trunc n p).aevalIdentity_20 (n + 1) = rename Fin.castSucc (p.aevalIdentity_20 n) := isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.2.2.1 n p

private lemma foldrEqAevalIdentity (n : ℕ) (l : List (othersInProof_2 × othersInProof_2)) :
    (foldrInProof l).aevalIdentity_20 n = (l.map fun x => x.1.aevalIdentity_20 n * x.2.aevalIdentity_20 n).sum :=
  isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.2.2.2.1 n l

private lemma aevalIdentityIff_3 (n : ℕ) (p q : othersInProof_2) : allFilterRange n p q = true ↔ p.aevalIdentity_20 n = q.aevalIdentity_20 n :=
  isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.2.2.2.2.1 n p q

private lemma trueIdentity_3 (n : ℕ) (ok : ℕ → Bool) (p : othersInProof_2) (h : allRange n ok p = true)
    (v : Fin n) (hvImpl : v ∈ (p.aevalIdentity_20 n).vars) : ok v = true :=
  isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.2.2.2.2.2.1 n ok p h v hvImpl

private lemma aevalEqZero_137 {K : Type} [CommRing K] {n : ℕ} (x : Fin n → K)
    (l : List (othersInProof_2 × othersInProof_2)) (h : ∀ p ∈ l, aeval x (p.2.aevalIdentity_20 n) = 0) :
    aeval x ((foldrInProof l).aevalIdentity_20 n) = 0 := by
  rw [isFractionRingRingEquivOfRingEquiv.foldrEqAevalIdentity, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  simp [h p hp]

private lemma aevalIdentity_836 {K : Type} [CommRing K] {n : ℕ} {lam : List ℤ}
    (hlam : lam.length = n) (x : Fin n → K) (p : othersInProof_2) :
    aeval x ((flatMapTake n lam p).aevalIdentity_20 n) =
      aeval (Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x) (p.aevalIdentity_20 (n + 1)) := by
  rw [isFractionRingRingEquivOfRingEquiv.lamEqAeval n lam p hlam, ← AlgHom.comp_apply, comp_aeval]
  have hf : (fun i => aeval x (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X i)) =
      Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [map_sum]
    · simp
  rw [hf]

end AevalIdentityCondition_4

namespace OthersDegreeLeadingOthersData

private structure CoreMvPolynomialOthersOthersData (n : ℕ) (s : OthersDegreeLeadingOthersData) (ρ coreInProof_3 : List othersInProof_2) : Prop where
  hMvPolynomialEqN : s.mvPolynomialInProof_60.length = n
  othersNodup : s.others.Nodup
  hXLtN : ∀ x ∈ s.others, x < n
  degree_pos : 0 < s.degree
  hOthersIdentity : s.othersInProof.length = s.others.length
  hAllRangeEqTrue_2 : allRange (n + 1) (s.logGt n) s.leading = true
  hAllRangeEqTrue_3 : allRange (n + 1) (fun i => s.logGt n i || i == n) s.remainder = true
  remainder_lt : ∀ t ∈ s.remainder, t.1.getD n 0 < s.degree
  hAllRangeEqTrue : allRange (n + 1) (s.logGt n) s.denominator = true
  othersInProof_5 :
    ∀ h ∈ s.othersInProof, allRange (n + 1) (fun i => s.logGt n i || i == n) h = true
  hAllRangeEqTrue_4 : allRange (n + 1) (s.logGt n) s.discriminant = true
  normIdentity_2 : allFilterRange (n + 1) (add (mul s.normIdentity_2.1 (s.mvPolynomialInProof_165 n))
    (mul s.normIdentity_2.2 (othersInProof_2.evalGt_2 n (s.mvPolynomialInProof_165 n)))) s.discriminant = true
  hLeadingEqTrue : allFilterRange (n + 1) (mul s.leading s.intermediateFieldInProof_23.1) s.delta = true
  matrixIdentity_529 : allFilterRange (n + 1) (mul s.denominator s.intermediateFieldInProof_23.2.1) s.delta = true
  hDiscriminantEqTrue : allFilterRange (n + 1) (mul s.discriminant s.intermediateFieldInProof_23.2.2.1) s.delta = true
  memMapIdentity : allFilterRange (n + 1) (mul (mul (othersInProof_2.evalGt_2 n (s.mvPolynomialInProof_165 n))
    (pow s.denominator s.others.length)) s.intermediateFieldInProof_23.2.2.2) s.delta = true
  hMembershipIdentity : s.membership.length = ρ.length
  membership : ∀ x ∈ (ρ.map (trunc n)).zip s.membership, x.2.length = (s.equations n).length ∧
    allFilterRange (n + 1) (mul s.delta x.1) (foldrInProof (x.2.zip (s.equations n))) = true
  hCoverEqEquations : s.cover.length = (s.equations n).length
  cover : ∀ x ∈ (s.equations n).zip s.cover, x.2.1.length = ρ.length ∧
    x.2.2.length = coreInProof_3.length ∧
    allFilterRange n (mul (pow (flatMapTake n s.mvPolynomialInProof_60 s.delta) s.naturalInProof_21)
      (pow (flatMapTake n s.mvPolynomialInProof_60 x.1) s.naturalInProof_21))
      (add (foldrInProof (x.2.1.zip ρ)) (foldrInProof (x.2.2.zip coreInProof_3))) = true

private lemma coreInProof_86 {n : ℕ} {s : OthersDegreeLeadingOthersData} {ρ coreInProof_3 : List othersInProof_2}
    (h : s.check n ρ coreInProof_3 = true) : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6Impl⟩, h7⟩, h8Impl⟩, h9Impl⟩, h10Impl⟩, h11Impl⟩, h12⟩,
    h13⟩, depCondition_6⟩, depInProof_131⟩, expInProof_148⟩, depInProof_132⟩, memComplSingletonIff_4⟩, memComplSingletonIff_6⟩, memComplSingletonIff⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, h11Impl, h12, h13, depCondition_6, depInProof_131, expInProof_148, depInProof_132, memComplSingletonIff_4, memComplSingletonIff_6,
    fun x hx => ⟨(memComplSingletonIff x hx).1.1, (memComplSingletonIff x hx).1.2, (memComplSingletonIff x hx).2⟩⟩

variable (n : ℕ) (s : OthersDegreeLeadingOthersData)

private lemma logGtIffOthers (i : ℕ) : s.logGt n i = false ↔ i = n ∨ i ∈ s.others := by
  by_cases h : i = n <;> simp [logGt, h]

private def univFilter_55 : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => s.logGt n i = false

private lemma univFilterIffOthers (i : Fin (n + 1)) :
    i ∈ s.univFilter_55 n ↔ (i : ℕ) = n ∨ (i : ℕ) ∈ s.others := by
  simp [univFilter_55, logGtIffOthers]

private lemma lastMemUnivFilter : Fin.last n ∈ s.univFilter_55 n :=
  (univFilterIffOthers n s _).2 (Or.inl (Fin.val_last n))

private def mvPolynomialDenominator (i : ℕ) : othersInProof_2 :=
  if i = n then s.mvPolynomialInProof_165 n
  else intermediateFieldGt (mul s.denominator (existsArithmeticAbelianHeights i)) (s.othersInProof.getD (s.others.idxOf i) [])

variable {n s} {ρ coreInProof_3 : List othersInProof_2}

private lemma getDMembership (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) {i : ℕ} (hi : i ∈ s.others) :
    s.othersInProof.getD (s.others.idxOf i) [] ∈ s.othersInProof := by
  have hk : s.others.idxOf i < s.othersInProof.length := by
    rw [hc.hOthersIdentity]; exact List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable (isFractionRingRingEquivOfRingEquiv : AevalIdentityCondition_4)
include isFractionRingRingEquivOfRingEquiv

private lemma vNotMemUnivFilter {p : othersInProof_2} (h : allRange (n + 1) (s.logGt n) p = true) :
    ∀ v ∈ (p.aevalIdentity_20 (n + 1)).vars, v ∉ s.univFilter_55 n := by
  intro v hvImpl hmem
  have := isFractionRingRingEquivOfRingEquiv.trueIdentity_3 (n + 1) _ p h v hvImpl
  simp only [univFilter_55, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem] at this
  exact Bool.false_ne_true this

private lemma univFilterEqLast {p : othersInProof_2}
    (h : allRange (n + 1) (fun i => s.logGt n i || i == n) p = true) :
    ∀ v ∈ (p.aevalIdentity_20 (n + 1)).vars, v ∉ s.univFilter_55 n ∨ v = Fin.last n := by
  intro v hvImpl
  have := isFractionRingRingEquivOfRingEquiv.trueIdentity_3 (n + 1) _ p h v hvImpl
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · left
    intro hmem
    simp only [univFilter_55, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h'
    exact Bool.false_ne_true h'
  · exact Or.inr (Fin.ext h')

private lemma mvPolynomialEqLeading :
    (s.mvPolynomialInProof_165 n).aevalIdentity_20 (n + 1) =
      s.leading.aevalIdentity_20 (n + 1) * X (Fin.last n) ^ s.degree + s.remainder.aevalIdentity_20 (n + 1) := by
  rw [mvPolynomialInProof_165, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_78, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_79,
    isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_68 (n + 1) n (Nat.lt_succ_self n)]
  rfl

private lemma lastIdentity_5 (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) :
    ∀ v ∈ ((s.mvPolynomialInProof_165 n).aevalIdentity_20 (n + 1)).vars,
      v ∉ s.univFilter_55 n ∨ v = Fin.last n := by
  intro v hvImpl
  rw [mvPolynomialEqLeading isFractionRingRingEquivOfRingEquiv] at hvImpl
  rcases Finset.mem_union.1 (vars_add_subset _ _ hvImpl) with h | h
  · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact Or.inl (vNotMemUnivFilter isFractionRingRingEquivOfRingEquiv hc.hAllRangeEqTrue_2 v h)
    · right
      have := vars_pow _ _ h
      rw [vars_X] at this
      exact Finset.mem_singleton.1 this
  · exact univFilterEqLast isFractionRingRingEquivOfRingEquiv hc.hAllRangeEqTrue_3 v h

omit isFractionRingRingEquivOfRingEquiv in
private lemma lastEqMvPolynomial :
    (s.mvPolynomialDenominator n (Fin.last n : ℕ)).aevalIdentity_20 (n + 1) =
      (s.mvPolynomialInProof_165 n).aevalIdentity_20 (n + 1) := by
  rw [mvPolynomialDenominator]
  simp only [Fin.val_last, ↓reduceIte]

private lemma aevalIdentityEqDenominator (i : Fin (n + 1)) (hi : (i : ℕ) ≠ n) :
    (s.mvPolynomialDenominator n i).aevalIdentity_20 (n + 1) = s.denominator.aevalIdentity_20 (n + 1) * X i -
      (s.othersInProof.getD (s.others.idxOf (i : ℕ)) []).aevalIdentity_20 (n + 1) := by
  rw [mvPolynomialDenominator]
  simp only [hi, ↓reduceIte]
  rw [isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_69, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_68 (n + 1) i i.isLt, Fin.eta]

private lemma univFilterEqLast_2 (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) (i : Fin (n + 1))
    (hi : i ∈ s.univFilter_55 n) :
    ∀ v ∈ ((s.mvPolynomialDenominator n i).aevalIdentity_20 (n + 1)).vars,
      v ∉ s.univFilter_55 n ∨ v = Fin.last n ∨ v = i := by
  intro v hvImpl
  by_cases hinImpl : (i : ℕ) = n
  · rw [mvPolynomialDenominator] at hvImpl
    simp only [hinImpl, ↓reduceIte] at hvImpl
    rcases lastIdentity_5 isFractionRingRingEquivOfRingEquiv hc v hvImpl with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hmem : (i : ℕ) ∈ s.others := ((univFilterIffOthers n s i).1 hi).resolve_left hinImpl
    rw [aevalIdentityEqDenominator isFractionRingRingEquivOfRingEquiv i hinImpl] at hvImpl
    rcases Finset.mem_union.1 ((vars_sub_subset ..) hvImpl) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · exact Or.inl (vNotMemUnivFilter isFractionRingRingEquivOfRingEquiv hc.hAllRangeEqTrue v h)
      · rw [vars_X] at h
        exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · rcases univFilterEqLast isFractionRingRingEquivOfRingEquiv
        (hc.othersInProof_5 _ (getDMembership hc hmem)) v h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private lemma pderivEqDenominator (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) (i : Fin (n + 1))
    (hi : i ∈ s.univFilter_55 n) (hinImpl : (i : ℕ) ≠ n) :
    pderiv i ((s.mvPolynomialDenominator n i).aevalIdentity_20 (n + 1)) = s.denominator.aevalIdentity_20 (n + 1) := by
  have hmem : (i : ℕ) ∈ s.others := ((univFilterIffOthers n s i).1 hi).resolve_left hinImpl
  have hNeInProof : i ≠ Fin.last n := fun h => hinImpl (by rw [h, Fin.val_last])
  rw [aevalIdentityEqDenominator isFractionRingRingEquivOfRingEquiv i hinImpl, map_sub, Derivation.leibniz, pderiv_X,
    pderiv_eq_zero_of_notMem_vars (fun h => vNotMemUnivFilter isFractionRingRingEquivOfRingEquiv hc.hAllRangeEqTrue
      i h hi),
    pderiv_eq_zero_of_notMem_vars (fun h => (univFilterEqLast isFractionRingRingEquivOfRingEquiv
      (hc.othersInProof_5 _ (getDMembership hc hmem)) i h).elim (· hi) hNeInProof)]
  simp

omit isFractionRingRingEquivOfRingEquiv in
private lemma univFilterLeOthers :
    (s.univFilter_55 n).card ≤ s.others.length + 1 := by
  calc (s.univFilter_55 n).card ≤ (n :: s.others).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (Fin.val_injective.injOn)
        rcases (univFilterIffOthers n s i).1 hi with h | h <;> simp [h]
    _ ≤ (n :: s.others).length := List.toFinset_card_le _
    _ = s.others.length + 1 := rfl

private lemma matrixDvdDelta (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) :
    (Matrix.of fun i j : s.univFilter_55 n =>
      pderiv (j : Fin (n + 1)) ((s.mvPolynomialDenominator n (i : Fin (n + 1))).aevalIdentity_20 (n + 1))).det ∣
      s.delta.aevalIdentity_20 (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · let a : s.univFilter_55 n := ⟨Fin.last n, lastMemUnivFilter n s⟩
    rw [Fintype.prod_eq_mul_prod_compl a]
    have hdiag : ∀ i ∈ ({a}ᶜ : Finset (s.univFilter_55 n)),
        Matrix.of (fun i j : s.univFilter_55 n =>
          pderiv (j : Fin (n + 1)) ((s.mvPolynomialDenominator n (i : Fin (n + 1))).aevalIdentity_20 (n + 1))) i i =
          s.denominator.aevalIdentity_20 (n + 1) := by
      intro i hi
      have hia : i ≠ a := by simpa using hi
      have hinImpl : ((i : Fin (n + 1)) : ℕ) ≠ n := fun h => hia (Subtype.ext (Fin.ext h))
      exact pderivEqDenominator isFractionRingRingEquivOfRingEquiv hc i i.2 hinImpl
    rw [Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
    have hminImpl := (isFractionRingRingEquivOfRingEquiv.aevalIdentityIff_3 _ _ _).1 hc.memMapIdentity
    rw [isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_79,
      isFractionRingRingEquivOfRingEquiv.aevalIdentityEqPolynomial (n + 1) n (Nat.lt_succ_self n)] at hminImpl
    have hG : Matrix.of (fun i j : s.univFilter_55 n =>
        pderiv (j : Fin (n + 1)) ((s.mvPolynomialDenominator n (i : Fin (n + 1))).aevalIdentity_20 (n + 1))) a a =
        pderiv (Fin.last n) ((s.mvPolynomialInProof_165 n).aevalIdentity_20 (n + 1)) := by
      simp only [Matrix.of_apply, a]
      rw [lastEqMvPolynomial]
    rw [hG]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ ?_)) (Dvd.intro _ hminImpl)
    have := univFilterLeOthers (n := n) (s := s)
    omega
  · intro i j hji
    simp only [Matrix.of_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro hj
    have hAddEqHji : (j : Fin (n + 1)) < i := hji
    rcases univFilterEqLast_2 isFractionRingRingEquivOfRingEquiv hc i i.2 j hj with h | h | h
    · exact h j.2
    · exact absurd (h ▸ hAddEqHji.trans_le (Fin.le_last _)) (lt_irrefl _)
    · exact absurd (h ▸ hAddEqHji) (lt_irrefl _)

private def mvPolynomialIntegralClosure (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) : DependentEqnMvPolynomialDependent (Fin (n + 1)) where
  dependent := s.univFilter_55 n
  eqn i := (s.mvPolynomialDenominator n (i : Fin (n + 1))).aevalIdentity_20 (n + 1)
  Δ := s.delta.aevalIdentity_20 (n + 1)
  hMatrixDivisibility := matrixDvdDelta isFractionRingRingEquivOfRingEquiv hc

private lemma aevalIdentityDvdDelta {p q : othersInProof_2} (h : allFilterRange (n + 1) (mul p q) s.delta = true) :
    p.aevalIdentity_20 (n + 1) ∣ s.delta.aevalIdentity_20 (n + 1) := by
  rw [isFractionRingRingEquivOfRingEquiv.aevalIdentityIff_3, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96] at h
  exact Dvd.intro _ h

private lemma deltaIdentity (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) :
    (mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv hc).Δ = s.delta.aevalIdentity_20 (n + 1) := rfl

private lemma eqnEqAevalIdentity (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3)
    (i : (mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv hc).dependent) :
    (mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv hc).eqn i = (s.mvPolynomialDenominator n (i : Fin (n + 1))).aevalIdentity_20 (n + 1) := rfl

private def towerLast (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) :
    (mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv hc).TowerDependentDegreeDependentData where
  towerImpl := Fin.last n
  zMembership_3 := lastMemUnivFilter n s
  degree := s.degree
  degree_pos := hc.degree_pos
  leading := s.leading.aevalIdentity_20 (n + 1)
  remainder := s.remainder.aevalIdentity_20 (n + 1)
  hEqnEqLeading := by
    change (s.mvPolynomialDenominator n (Fin.last n : ℕ)).aevalIdentity_20 (n + 1) = _
    rw [lastEqMvPolynomial, mvPolynomialEqLeading isFractionRingRingEquivOfRingEquiv]
  hRemainderLtDegree := isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1) (Fin.last n) s.degree s.remainder
    hc.degree_pos
    (by simpa using hc.remainder_lt)
  hVarsEqTower := by
    change ∀ v ∈ ((s.mvPolynomialDenominator n (Fin.last n : ℕ)).aevalIdentity_20 (n + 1)).vars, _
    rw [lastEqMvPolynomial]
    exact lastIdentity_5 isFractionRingRingEquivOfRingEquiv hc
  hVNotMemDependent := vNotMemUnivFilter isFractionRingRingEquivOfRingEquiv hc.hAllRangeEqTrue_2
  denominator := s.denominator.aevalIdentity_20 (n + 1)
  hVNotMemDependent_2 := vNotMemUnivFilter isFractionRingRingEquivOfRingEquiv hc.hAllRangeEqTrue
  aevalDistinct_3 x := (s.othersInProof.getD (s.others.idxOf (x : ℕ)) []).aevalIdentity_20 (n + 1)
  dependentTower x hx hNeInProof := univFilterEqLast isFractionRingRingEquivOfRingEquiv (hc.othersInProof_5 _
    (getDMembership hc (((univFilterIffOthers n s x).1 hx).resolve_left
      fun h => hNeInProof (Fin.ext (by rw [h, Fin.val_last])))))
  hTowerDistinct x hx := aevalIdentityEqDenominator isFractionRingRingEquivOfRingEquiv x.1
    fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
  discriminant := s.discriminant.aevalIdentity_20 (n + 1)
  hVNotMemDependent_3 := vNotMemUnivFilter isFractionRingRingEquivOfRingEquiv hc.hAllRangeEqTrue_4
  gcdAInProof := s.normIdentity_2.1.aevalIdentity_20 (n + 1)
  gcdBGcdA := s.normIdentity_2.2.aevalIdentity_20 (n + 1)
  normIdentity_2 := by
    have h := (isFractionRingRingEquivOfRingEquiv.aevalIdentityIff_3 _ _ _).1 hc.normIdentity_2
    rw [isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_78, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96,
      isFractionRingRingEquivOfRingEquiv.aevalIdentityEqPolynomial (n + 1) n (Nat.lt_succ_self n)] at h
    change _ * (s.mvPolynomialDenominator n (Fin.last n : ℕ)).aevalIdentity_20 (n + 1) +
      _ * pderiv (Fin.last n) ((s.mvPolynomialDenominator n (Fin.last n : ℕ)).aevalIdentity_20 (n + 1)) = _
    rw [lastEqMvPolynomial]
    exact h
  hLeadingDivisibility := aevalIdentityDvdDelta isFractionRingRingEquivOfRingEquiv hc.hLeadingEqTrue
  hDenominatorDivisibility := aevalIdentityDvdDelta isFractionRingRingEquivOfRingEquiv hc.matrixIdentity_529
  hDiscriminantDivisibility := aevalIdentityDvdDelta isFractionRingRingEquivOfRingEquiv hc.hDiscriminantEqTrue

omit isFractionRingRingEquivOfRingEquiv in
private lemma equationsMembership (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) (i : Fin (n + 1))
    (hi : i ∈ s.univFilter_55 n) : s.mvPolynomialDenominator n i ∈ s.equations n := by
  by_cases hinImpl : (i : ℕ) = n
  · rw [mvPolynomialDenominator]
    simp only [hinImpl, ↓reduceIte]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hmem : (i : ℕ) ∈ s.others := ((univFilterIffOthers n s i).1 hi).resolve_left hinImpl
    have hk : s.others.idxOf (i : ℕ) < s.others.length := List.idxOf_lt_length_of_mem hmem
    have hk' : s.others.idxOf (i : ℕ) < s.othersInProof.length := hc.hOthersIdentity ▸ hk
    have hz : s.others.idxOf (i : ℕ) < (s.others.zip s.othersInProof).length := by
      rw [List.length_zip]; omega
    rw [mvPolynomialDenominator]
    simp only [hinImpl, ↓reduceIte]
    refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨_, List.getElem_mem hz, ?_⟩))
    rw [List.getElem_zip]
    simp only [List.getElem_idxOf hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

omit isFractionRingRingEquivOfRingEquiv in
private lemma eIdentity_29 (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) {e : othersInProof_2}
    (he : e ∈ s.equations n) : ∃ i ∈ s.univFilter_55 n, s.mvPolynomialDenominator n i = e := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Fin.last n, lastMemUnivFilter n s, ?_⟩
    rw [mvPolynomialDenominator]
    simp only [Fin.val_last, ↓reduceIte]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have hk1Impl : k < s.others.length := by rw [List.length_zip] at hk; omega
    have hk2Impl : k < s.othersInProof.length := by rw [List.length_zip] at hk; omega
    have hlt : s.others[k] < n := hc.hXLtN _ (List.getElem_mem hk1Impl)
    refine ⟨⟨s.others[k], by omega⟩,
      (univFilterIffOthers n s _).2 (Or.inr (List.getElem_mem hk1Impl)), ?_⟩
    rw [mvPolynomialDenominator]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, List.getElem_zip,
      hc.othersNodup.idxOf_getElem k hk1Impl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2Impl, Option.getD_some]

private lemma renameMemIdeal_4 (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) (j : Fin ρ.length) :
    (mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv hc).Δ * rename Fin.castSucc ((ρ.get j).aevalIdentity_20 n) ∈
      Ideal.span (Set.range (mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv hc).eqn) := by
  have hj : (j : ℕ) < ((ρ.map (trunc n)).zip s.membership).length := by
    simp [hc.hMembershipIdentity]
  obtain ⟨-, h⟩ := hc.membership _ (List.getElem_mem hj)
  rw [isFractionRingRingEquivOfRingEquiv.aevalIdentityIff_3] at h
  simp only [List.getElem_zip, List.getElem_map, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96, isFractionRingRingEquivOfRingEquiv.truncEqRename,
    isFractionRingRingEquivOfRingEquiv.foldrEqAevalIdentity] at h
  change s.delta.aevalIdentity_20 (n + 1) * _ ∈ _
  rw [List.get_eq_getElem, h]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, hie⟩ := eIdentity_29 hc (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩)
  change (s.mvPolynomialDenominator n i).aevalIdentity_20 (n + 1) = _
  rw [hie]

private lemma deltaEquations (hc : s.CoreMvPolynomialOthersOthersData n ρ coreInProof_3) {b : ℕ} (hb : s.size n ≤ b) :
    (mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv hc).CardEqnCondition b := by
  have hp : ∀ p ∈ s.delta :: s.equations n,
      (p.aevalIdentity_20 (n + 1)).totalDegree ≤ b ∧ ∀ a, |(p.aevalIdentity_20 (n + 1)).coeff a| ≤ b := by
    intro p hp
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := othersInProof_2.size (n + 1)) hp)
    have h2 : ((s.delta :: s.equations n).map (othersInProof_2.size (n + 1))).sum ≤ b := by
      unfold OthersDegreeLeadingOthersData.size at hb; omega
    obtain ⟨hd, hcoefImpl⟩ := isFractionRingRingEquivOfRingEquiv.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1) p
    refine ⟨by omega, fun a => (hcoefImpl a).trans ?_⟩
    exact_mod_cast h1.trans h2
  refine ⟨?_, fun i => hp _ (List.mem_cons_of_mem _ (equationsMembership hc i i.2)),
    hp _ (List.mem_cons.2 (Or.inl rfl))⟩
  rw [Fintype.card_fin]
  unfold OthersDegreeLeadingOthersData.size at hb
  omega

omit isFractionRingRingEquivOfRingEquiv in
private lemma mvPolynomialGetD {b : ℕ} (hb : s.size n ≤ b) (l : ℕ) :
    |s.mvPolynomialInProof_60.getD l 0| ≤ b := by
  have h : (s.mvPolynomialInProof_60.getD l 0).natAbs ≤ (s.mvPolynomialInProof_60.map Int.natAbs).sum := by
    by_cases hl : l < s.mvPolynomialInProof_60.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  unfold OthersDegreeLeadingOthersData.size at hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show (s.mvPolynomialInProof_60.getD l 0).natAbs ≤ b by omega)

end OthersDegreeLeadingOthersData

theorem deltaFoldrAndEqTrue : OthersCondition_2 := by
  classical
  intro isFractionRingRingEquivOfRingEquiv n ρ c hDeltaFoldrIdentity
  simp only [deltaFoldr, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hDeltaFoldrIdentity
  obtain ⟨⟨⟨⟨hN, -⟩, -⟩, hidImpl⟩, hallImpl⟩ := hDeltaFoldrIdentity
  have hc : ∀ t : Fin c.1.length,
      (c.1.get t).CoreMvPolynomialOthersOthersData n ρ ((c.1.map (OthersDegreeLeadingOthersData.deltaInProof n)).take t) := by
    intro t
    have h := hallImpl t t.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some] at h
    exact OthersDegreeLeadingOthersData.coreInProof_86 h
  have hsize : ∀ t : Fin c.1.length, (c.1.get t).size n ≤ sizeSum n c := by
    intro t
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := OthersDegreeLeadingOthersData.size n) (List.get_mem c.1 t))
    unfold sizeSum
    omega
  refine ⟨fun t => OthersDegreeLeadingOthersData.mvPolynomialIntegralClosure isFractionRingRingEquivOfRingEquiv (hc t),
    fun t l => (c.1.get t).mvPolynomialInProof_60.getD l 0, fun t => ⟨⟨OthersDegreeLeadingOthersData.towerLast isFractionRingRingEquivOfRingEquiv (hc t)⟩,
      OthersDegreeLeadingOthersData.deltaEquations isFractionRingRingEquivOfRingEquiv (hc t) (hsize t),
      fun l => OthersDegreeLeadingOthersData.mvPolynomialGetD (hsize t) l⟩,
    fun t j => OthersDegreeLeadingOthersData.renameMemIdeal_4 isFractionRingRingEquivOfRingEquiv (hc t) j, ?_⟩
  intro K _ _ x hx
  have hρ : ∀ r ∈ ρ, aeval x (r.aevalIdentity_20 n) = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact hx j
  have hex : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].deltaInProof n).aevalIdentity_20 n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (aeval x) ((isFractionRingRingEquivOfRingEquiv.aevalIdentityIff_3 _ _ _).1 hidImpl)
    rw [isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_78, map_add,
      isFractionRingRingEquivOfRingEquiv.aevalEqZero_137 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
      isFractionRingRingEquivOfRingEquiv.aevalEqZero_137 x _ ?_, isFractionRingRingEquivOfRingEquiv.2.2.2.2.1, aeval_C, add_zero] at h
    · have h' := h.symm
      rw [eq_intCast, Int.cast_eq_zero] at h'
      exact hN h'
    · intro p hp
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 (List.of_mem_zip (a := p.1) hp).2
      rw [← hkp, List.getElem_map]
      exact hno k (by simpa using hk)
  obtain ⟨t, ht, hNeInProof, hminImpl⟩ : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].deltaInProof n).aevalIdentity_20 n) ≠ 0 ∧
        ∀ k < t, ∀ hk : k < c.1.length, aeval x ((c.1[k].deltaInProof n).aevalIdentity_20 n) = 0 := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hk' => ?_⟩
    by_contra h
    exact Nat.find_min hex hk ⟨hk', h⟩
  have hct := hc ⟨t, ht⟩
  have hne' : aeval x ((flatMapTake n (c.1.get ⟨t, ht⟩).mvPolynomialInProof_60
      (c.1.get ⟨t, ht⟩).delta).aevalIdentity_20 n) ≠ 0 := by
    rw [List.get_eq_getElem]
    exact hNeInProof
  have hlam := hct.hMvPolynomialEqN
  have hDeltaTake : ∀ e ∈ (c.1.map (OthersDegreeLeadingOthersData.deltaInProof n)).take t,
      aeval x (e.aevalIdentity_20 n) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take, List.getElem_map]
    simp only [List.length_take, List.length_map] at hk
    exact hminImpl k (by omega) (by omega)
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · beta_reduce
    have heq : ∀ e ∈ (c.1.get ⟨t, ht⟩).equations n,
        aeval (Fin.lastCases
          (∑ l : Fin n, ((c.1.get ⟨t, ht⟩).mvPolynomialInProof_60.getD (l : ℕ) 0 : K) * x l) x)
          (e.aevalIdentity_20 (n + 1)) = 0 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      have hz : k < (((c.1.get ⟨t, ht⟩).equations n).zip (c.1.get ⟨t, ht⟩).cover).length := by
        rw [List.length_zip, hct.hCoverEqEquations]; omega
      obtain ⟨-, -, h⟩ := hct.cover _ (List.getElem_mem hz)
      have h' := congrArg (aeval x) ((isFractionRingRingEquivOfRingEquiv.aevalIdentityIff_3 _ _ _).1 h)
      rw [isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_96, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_79, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_79, isFractionRingRingEquivOfRingEquiv.aevalIdentityIdentity_78, map_mul, map_pow,
        map_pow, map_add,
        isFractionRingRingEquivOfRingEquiv.aevalEqZero_137 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
        isFractionRingRingEquivOfRingEquiv.aevalEqZero_137 x _ (fun p hp => hDeltaTake _ (List.of_mem_zip (a := p.1) hp).2),
        add_zero, ← mul_pow] at h'
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h') with h'' | h''
      · exact absurd h'' hne'
      · rw [isFractionRingRingEquivOfRingEquiv.aevalIdentity_836 hlam, List.getElem_zip] at h''
        exact h''
    intro i
    rw [OthersDegreeLeadingOthersData.eqnEqAevalIdentity]
    exact heq _ (OthersDegreeLeadingOthersData.equationsMembership hct i i.2)
  · beta_reduce
    rw [OthersDegreeLeadingOthersData.deltaIdentity, ← isFractionRingRingEquivOfRingEquiv.aevalIdentity_836 hlam]
    exact hne'

end Arithmetic.AbelianHeights
