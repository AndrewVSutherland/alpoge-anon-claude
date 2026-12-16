module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
public import P.AbcPolynomialMethod.ArtinHasseExponentials.WittVectorRangeCoeffToZModData
import P.AbcPolynomialMethod.ArtinHasseExponentials.MvPolynomialElimInr
import P.AbcPolynomialMethod.ArtinHasseExponentials.SubmonoidDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial ConstantCoeffEqCoeffPderivTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def cardEqAlgebraMap (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : idealMvPowerSeries A dep :=
  rangeCoeff_3 c (dep l) (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l) (C ν)

section rangeCoeff_3
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem prodCongrMemRangeEq (h : ∀ k < n, ξ.coeff k = η.coeff k) : rangeCoeff_3 c n ξ ν = rangeCoeff_3 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem oneIdentity_174 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) :
    rangeCoeff_3 c n ξ ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [h k, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (Fact.out : p.Prime).pos n))]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private theorem powEqOne_23 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) :
    rangeCoeff_3 c n ξ ν ^ p ^ n = 1 := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have : ExpChar S p := ExpChar.prime Fact.out
  have e := rangeCoeffIdentity c n (iterateFrobenius S p n) ξ ν
  rw [iterateFrobenius_def, iterateFrobenius_def, hν] at e
  rw [e]
  exact oneIdentity_174 hc fun k => by simp [(Fact.out : p.Prime).ne_zero]

end rangeCoeff_3

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fintype ι] [DecidableEq ι] in
private theorem valuationBoundEqInrGt (hp : (p : A) = 0) (l : ι) (i k : ℕ) (h : k < dep l) :
    (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l).coeff k = X (existsArithmeticAbelianHeights l k h) ^ p ^ i := by
  rw [coeffIdentity_22 (valueEqZero_216 hp _), aevalIdentityEqElimInr (p := p) ⟨(l, k), h⟩]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_69 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S]
    [Algebra A S] (z : Pt p ι S) :
    ev A dep z (cardEqAlgebraMap p dep c l i ν) =
      rangeCoeff_3 c (dep l) (Pt.valuationBound_3 (fun _ => i) z l) (algebraMap A S ν) := by
  refine (rangeCoeffIdentity c (dep l) (ev A dep z : idealMvPowerSeries A dep →+* S) _ (C ν)).trans ?_
  rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine prodCongrMemRangeEq fun k hk => ?_
  rw [WittVector.map_coeff, valuationBoundEqInrGt hp l i k hk, coeffIdentity_22 (valueEqZero_216 hp S), map_pow,
    RingHom.coe_coe, depEqCoeff]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_48 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    cardEqAlgebraMap p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (existsArithmeticAbelianHeights l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [cardEqAlgebraMap, rangeCoeff_3, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [valuationBoundEqInrGt hp l i k k.2, monomial_eq, Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem depMemSubsemiringDep {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ Φ (Pi.single l (p ^ i))) : cardEqAlgebraMap p dep c l i ν ∈ ConstantCoeffEqCoeffPderivTheory.subsemiringDep p dep Φ := by
  rw [depIdentity_48 hp]
  refine prod_mem fun k _ => sum_mem fun j _ => monomialMemSubsemiringDep ?_
  rw [finsuppEqSingle_3, ← nsmul_eq_mul, ← pow_mul]
  convert nsmul_mem (SetLike.pow_mem_graded (p ^ (k : ℕ) * j) hν) (c j) using 2
  rw [← Pi.single_smul', smul_eq_mul]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqOne_2 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : cardEqAlgebraMap p dep c l i ν ^ p ^ dep l = 1 :=
  powEqOne_23 hc (valueEqZero_216 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expandEqDep (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (cardEqAlgebraMap p dep c l i ν) = cardEqAlgebraMap p dep c l (i + 1) ν := by
  refine (rangeCoeffIdentity c (dep l) (expand p : idealMvPowerSeries A dep →ₐ[A] idealMvPowerSeries A dep).toRingHom _ (C ν)).trans ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]
  refine prodCongrMemRangeEq fun k hk => ?_
  rw [WittVector.map_coeff, valuationBoundEqInrGt hp l i k hk, valuationBoundEqInrGt hp l (i + 1) k hk,
    RingHom.coe_coe, map_pow, expand_X]
  ring

omit [Fintype ι] in
private theorem depEqPow_5 (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : elimInr dep) :
    (cardEqAlgebraMap p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [depIdentity_48 hp, coeffIdentity_63]
  · have key : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
        monomial (Finsupp.single (existsArithmeticAbelianHeights l k k.2) (p ^ 0 * j)) ((c j : A) * (ν ^ p ^ (k : ℕ)) ^ j) :
          idealMvPowerSeries A dep).coeff (Finsupp.single v 1) = if existsArithmeticAbelianHeights l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 :=
      fun k => by
      rw [coeff_sum, Finset.sum_eq_single_of_mem 1]
      · by_cases hvImpl : existsArithmeticAbelianHeights l k k.2 = v
        · subst hvImpl
          simp [hc.one]
        · rw [if_neg hvImpl, coeff_monomial, if_neg]
          rwa [pow_zero, one_mul, Finsupp.single_left_inj one_ne_zero]
      · exact Finset.mem_range.2 (one_lt_pow₀ hp1 (by have := k.2; omega))
      · intro j _ hj
        rw [coeff_monomial, if_neg]
        rw [pow_zero, one_mul, Finsupp.single_eq_single_iff]
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
    simp only [key]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨v.1.2, h ▸ v.2⟩, if_pos]
      · exact Subtype.ext (Prod.ext h.symm rfl)
      · intro k hk
        rw [if_neg]
        rintro rfl
        exact hk rfl
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact h rfl
  · intro k _
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (by omega) _))]
    · simp [hc.zero]
    · intro j _ hj
      rw [constantCoeff_monomial, if_neg]
      simpa using hj

end fac

theorem depInProof_39 {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι)
    (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) : DepConstantCoeffDepData p (cardEqAlgebraMap p dep c l i ν) where
  zero := by
    rw [← depEqConstantCoeff (p := p), depIdentity_69 hp]
    refine oneIdentity_174 hc.zero fun k => ?_
    simp [coeffIdentity_22 hp, (Fact.out : p.Prime).ne_zero]
  add S _ _ x y := by
    rw [depIdentity_69 hp, depIdentity_69 hp, depIdentity_69 hp, addIdentity_135]
    exact hc.add S (valueEqZero_216 hp S) (dep l) _ (by rw [← map_pow, hν, map_zero]) _ _

theorem singleIdentity_34 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A)
    (I : ProjectiveVarietiesCondition dep) (hI : (cardEqAlgebraMap p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, mapDomainEqDegree p I = Pi.single l (p ^ i * s) ∧ (cardEqAlgebraMap p dep c l i ν).coeff I = z * ν ^ s := by
  have h₀ : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 := fun h =>
    pow_ne_zero i (Fact.out : p.Prime).ne_zero (by simpa using congrFun h l)
  have hν : ν ∈ addSubmonoidInProof_6 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one ν).symm⟩
  obtain ⟨s, z, hs, hz⟩ := wEqPow h₀ (depMemSubsemiringDep (c := c) hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul', smul_eq_mul, mul_comm], hz⟩

theorem DepConstantCoeffDepData.qEqEvalEval {A : Type} [CommRing A] (hp : (p : A) = 0) {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : idealMvPowerSeries A dep, DepConstantCoeffDepData p T' ∧ expand p T' = T :=
  ConstantCoeffEqCoeffPderivTheory.qEqEvalEval hp h h1

private theorem DepConstantCoeffDepData.depEqExpand {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (hp : (p : A) = 0) {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p T) :
    ∃ (ν : ι → A) (T' : idealMvPowerSeries A dep), (∀ l, ν l ∈ submoduleInProof_113 p K T (Pi.single l (p ^ 0))) ∧
      (∀ l, ν l ^ p ^ dep l = 0) ∧ DepConstantCoeffDepData p T' ∧ (∀ I, T'.coeff I ∈ submoduleInProof_113 p K T (p • mapDomainEqDegree p I)) ∧
      T = expand p T' * ∏ l, cardEqAlgebraMap p dep c l 0 (ν l) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := gradedMonoidSubmodule (p := p) K h
  set ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (existsArithmeticAbelianHeights l 0 h0) 1) else 0
    with hν
  have onePoint_30 : ∀ l, ν l ∈ submoduleInProof_113 p K T (Pi.single l (p ^ 0)) := fun l => by
    by_cases h0 : 0 < dep l
    · have hm := coeffMemSubmodule (p := p) K T (Finsupp.single (existsArithmeticAbelianHeights l 0 h0) 1)
      rw [finsuppEqSingle_3, one_mul] at hm
      simpa only [hν, dif_pos h0] using hm
    · simpa only [hν, dif_neg h0] using zero_mem _
  have onePoint_34 : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    by_cases h0 : 0 < dep l
    · simpa only [hν, dif_pos h0] using coeffEqZero_13 hp h l h0
    · simp [hν, dif_neg h0, hp0]
  set F := ∏ l, cardEqAlgebraMap p dep c l 0 (ν l) with spaceCircleMap
  have hfac : ∀ l, DepConstantCoeffDepData p (cardEqAlgebraMap p dep c l 0 (ν l)) := fun l => depInProof_39 hc hp l 0 (onePoint_34 l)
  have hF : DepConstantCoeffDepData p F := (submonoidDepIff).1 (prod_mem fun l _ => (submonoidDepIff).2 (hfac l))
  set e := p ^ ∑ l, dep l
  have hSubIdentity_3 : F ^ e = 1 := by
    rw [spaceCircleMap, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun l _ => ?_
    obtain ⟨m, hm⟩ : p ^ dep l ∣ e :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [hm, pow_mul, depEqOne_2 hc.zero hp l 0 (onePoint_34 l), one_pow]
  set U := T * F ^ (e - 1) with continuousLinearEquivInProof
  have hU : DepConstantCoeffDepData p U :=
    (submonoidDepIff).1 (MulMemClass.mul_mem ((submonoidDepIff).2 h) (pow_mem ((submonoidDepIff).2 hF) _))
  have independentInProof_3 : U * F = T := by
    rw [continuousLinearEquivInProof, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp0)), hSubIdentity_3, mul_one]
  have extInProof : ∀ v, U.coeff (Finsupp.single v 1) = 0 := fun v => by
    have h0 : 0 < dep v.1.1 := by have := v.2; omega
    have hvImpl := congrArg (fun Q => Q.coeff (Finsupp.single v 1)) independentInProof_3
    rw [coeffIdentity_67, hF.zero, hU.zero, mul_one, one_mul, spaceCircleMap,
      coeffIdentity_63 v _ fun l _ => (hfac l).zero] at hvImpl
    simp only [depEqPow_5 hc hp, Finset.sum_ite_eq, Finset.mem_univ, if_true, hν, dif_pos h0,
      ← coeffIdentity_75 hp h v.1.1 h0 v.1.2 v.2] at hvImpl
    change U.coeff (Finsupp.single v 1) + T.coeff (Finsupp.single v 1) = _ at hvImpl
    linear_combination hvImpl
  obtain ⟨T', hT', hexpImpl⟩ := ConstantCoeffEqCoeffPderivTheory.qEqEvalEval hp hU extInProof
  have hSubsemiringDepIdentity_6 : T ∈ subsemiringDep p dep (submoduleInProof_113 p K T) := fun I => coeffMemSubmodule K T I
  have hSubsemiringDepEqProdMem : F ∈ subsemiringDep p dep (submoduleInProof_113 p K T) := prod_mem fun l _ => depMemSubsemiringDep hp (onePoint_30 l)
  refine ⟨ν, T', onePoint_30, onePoint_34, hT', fun I => ?_, by rw [hexpImpl, independentInProof_3]⟩
  rw [← coeff_expand_smul (p := p) (hp := hp0), hexpImpl, ← canonicalHeightsEq]
  exact MulMemClass.mul_mem hSubsemiringDepIdentity_6 (pow_mem hSubsemiringDepEqProdMem _) (p • I)

theorem DepConstantCoeffDepData.appIdentity_2 {c : ℕ → ℕ} (hc : WittVectorRangeCoeffToZModData p c) (K : Type) [Field K] [CharP K p] {A : Type}
    [CommRing A] [Algebra K A] {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p T) (M : ℕ)
    (hM : ∀ I l, p ^ M ≤ mapDomainEqDegree p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ submoduleInProof_113 p K T (Pi.single l (p ^ i))) ∧
      (∀ l i, ν l i ^ p ^ dep l = 0) ∧ T = ∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction M generalizing T with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ => zero_pow (pow_ne_zero _ hp0), ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := oneBound_100 (Fact.out : p.Prime).pos (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨measureInProof_22, T', hDivPosIdentity_3, hHTHcoeff, hT', hcoeff, hTeqImpl⟩ := h.depEqExpand hc K hp
    have hcp : ∀ w, submoduleInProof_113 p K T' w ≤ submoduleInProof_113 p K T (p • w) := fun w =>
      Submodule.span_le.2 fun x ⟨I, hI, hx⟩ => hx ▸ hI ▸ hcoeff I
    have hM' : ∀ I l, p ^ M ≤ mapDomainEqDegree p I l → T'.coeff I = 0 := fun I l hl => by
      have hbot : submoduleInProof_113 p K T (p • mapDomainEqDegree p I) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨J, hJImpl, rfl⟩
        refine hM J l ?_
        rw [hJImpl, Pi.smul_apply, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left p hl
      exact (Submodule.mem_bot K).1 (hbot ▸ hcoeff I)
    obtain ⟨ν', hν', hLine_5, hHTHM_2⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn (motive := fun _ => A) i (measureInProof_22 l) (ν' l), fun l i => ?_,
      fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hDivPosIdentity_3 l
      | succ i =>
        have hm := hcp _ (hν' l i)
        rwa [← Pi.single_smul', smul_eq_mul, ← pow_succ'] at hm
    · cases i with
      | zero => exact hHTHcoeff l
      | succ i => exact hLine_5 l i
    · rw [hTeqImpl, hHTHM_2, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, Finset.prod_range_succ']
      simp only [expandEqDep hp]
      rfl

variable (p dep) in
def depInProof_23 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : idealMvPowerSeries K dep :=
  ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1) (wittVector_2 p (idealMvPowerSeries K dep) z β.1.1) (X β)

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
