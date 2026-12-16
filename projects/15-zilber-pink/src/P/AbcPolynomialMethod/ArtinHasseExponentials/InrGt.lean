module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepExpand
public import P.AbcPolynomialMethod.ArtinHasseExponentials.WittVectorFrobenius
public import P.AbcPolynomialMethod.ArtinHasseExponentials.ComapSubmodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def inrGt_3 (l : ι) (k : ℕ) (h : k < dep l) : elimInr dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aevalIdentityEqElimInr (l : ι) {k : ℕ} (h : k < dep l) : (aevalIdentity p dep A l).coeff k = X (inrGt_3 l k h) := by
  simp [aevalIdentity, inrGt_3, h]

omit [Fintype ι] [DecidableEq ι] in
theorem prodMembership_3 {α : Type} (s : Finset α) {T : α → idealMvPowerSeries A dep} (h : ∀ i ∈ s, DepConstantCoeffDepData p (T i)) :
    DepConstantCoeffDepData p (∏ i ∈ s, T i) := by
  refine ⟨by rw [map_prod]; exact Finset.prod_eq_one fun i hi => (h i hi).zero, fun S _ _ x y => ?_⟩
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem prodCongrMemRangeEq {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    rangeCoeff_3 c n ξ ν = rangeCoeff_3 c n η ν := by
  unfold rangeCoeff_3; exact Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqZero_14 (hp : (p : A) = 0) : (p : idealMvPowerSeries A dep) = 0 := by
  simpa only [map_natCast, map_zero] using congrArg (C : A →+* idealMvPowerSeries A dep) hp

omit [Fintype ι] [DecidableEq ι] in
theorem valuationBoundEqInrGt (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l).coeff k = X (inrGt_3 l k hk) ^ p ^ i := by
  simp only [Pt.valuationBound_3]; rw [wittVectorFrobenius (depEqZero_14 hp), aevalIdentityEqElimInr l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem depIdentity_49 {S : Type} [CommRing S] [Algebra A S] (φ : idealMvPowerSeries A dep →ₐ[A] S) (l : ι) (i : ℕ)
    (ν : A) : φ (cardEqAlgebraMap p dep c l i ν) = rangeCoeff_3 c (dep l)
      (WittVector.map (φ : idealMvPowerSeries A dep →+* S) (Pt.valuationBound_3 (fun _ => i) (aevalIdentity p dep A) l))
      (algebraMap A S ν) := by
  unfold cardEqAlgebraMap; rw [← algHom_C φ ν]; exact rangeCoeffIdentity c (dep l) (φ : idealMvPowerSeries A dep →+* S) _ (C ν)

omit [Fintype ι] [DecidableEq ι] in
theorem depIdentity_16 (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (wittVector_2 p A z) (cardEqAlgebraMap p dep c l i ν) = rangeCoeff_3 c (dep l) (z l : WittVector p A) ν := by
  rw [depIdentity_49, Algebra.algebraMap_self, RingHom.id_apply]
  refine prodCongrMemRangeEq (fun k hk => ?_) ν
  have hz := congrArg (·.coeff k) (wittVectorFrobenius_2 (p := p) (S := A) (z l) i)
  simp only [wittVectorFrobenius hp] at hz
  rwa [WittVector.map_coeff, valuationBoundEqInrGt hp l i hk, RingHom.coe_coe, map_pow, depEqCoeff]

theorem aevalEqCoeff_11 {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∀ u, u ≠ v → a u = 0
    · obtain ⟨n, rfl⟩ : ∃ n, a = Finsupp.single v n := ⟨a v, Finsupp.ext fun u => if hu : u = v
        then by rw [hu, Finsupp.single_eq_same] else by rw [ha u hu, Finsupp.single_eq_of_ne hu]⟩
      rw [Finsupp.prod_single_index (by simp), if_pos rfl, Polynomial.coeff_X_pow]
      simp only [(Finsupp.single_injective v).eq_iff, eq_comm (a := e)]; split_ifs <;> simp
    push_neg at ha; obtain ⟨u, hu, hau⟩ := ha
    have h0 : (a.prod fun w k => (if w = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau)
        (by beta_reduce; rw [if_neg hu, zero_pow hau])
    rw [h0, Polynomial.coeff_zero, mul_zero,
      if_neg fun h => hau (by rw [h, Finsupp.single_eq_of_ne hu])]

omit [Fintype ι] in
theorem depIdentity_66 (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ)
    (ν : A) : (cardEqAlgebraMap p dep c l i ν).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) = ν := by
  rw [← aevalEqCoeff_11, depIdentity_49, rangeIdentity_59 hc.zero hl]
  · rw [WittVector.map_coeff, valuationBoundEqInrGt hp l i hl, RingHom.coe_coe, map_pow (aeval _),
      aeval_X, if_pos rfl, pow_zero, pow_one, Polynomial.algebraMap_eq, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1]
    · rw [hc.one, Nat.cast_one, one_mul, pow_one, mul_comm, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl]
    · refine fun s _ hs => ?_
      rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ (p ^ i * s)),
        Polynomial.coeff_natCast_mul, Polynomial.coeff_C_mul_X_pow, if_neg fun h => hs ?_, mul_zero]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (powNeZero_4 i))
        (h.symm.trans (mul_one _).symm)
    · simp [Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt]
  intro k hk; rw [WittVector.map_coeff]
  rcases lt_or_ge k (dep l) with hk' | hk'
  · rw [valuationBoundEqInrGt hp l i hk', RingHom.coe_coe, map_pow (aeval _), aeval_X,
      if_neg fun e => hk (congrArg (fun v : elimInr dep => v.1.2) e), zero_pow (powNeZero_4 i)]
  have h0 : (aevalIdentity p dep A l).coeff k = 0 := by simp [aevalIdentity, not_lt.2 hk']
  simp only [Pt.valuationBound_3]
  rw [wittVectorFrobenius (depEqZero_14 hp), h0, zero_pow (powNeZero_4 i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem addIdentity_15 (I J : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (I + J) = mapDomainEqDegree p I + mapDomainEqDegree p J := funext fun l => by simp [mapDomainEqDegree]

omit [Fact p.Prime] [Fintype ι] in
theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 := funext fun l => by simp [mapDomainEqDegree]

omit [Fact p.Prime] [Fintype ι] in
theorem finsuppEqSingle (v : elimInr dep) (e : ℕ) :
    mapDomainEqDegree p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  ext l; rw [mapDomainEqDegree, Finsupp.weight_single, smul_eq_mul]
  by_cases h : v.1.1 = l
  · subst h; rw [if_pos rfl, Pi.single_eq_same, mul_comm]
  · rw [if_neg h, mul_zero, Pi.single_eq_of_ne' h]

omit [Fact p.Prime] [Fintype ι] in
theorem finsuppEqSingle_4 {l : ι} (hl : 0 < dep l) (e : ℕ) :
    mapDomainEqDegree p (Finsupp.single (inrGt_3 l 0 hl) e) = Pi.single l e := by
  rw [finsuppEqSingle]; exact congrArg (Pi.single l) (by simp [inrGt_3])

omit [Fintype ι] in
theorem valueNeZero_259 {I : ProjectiveVarietiesCondition dep} (hI : I ≠ 0) : mapDomainEqDegree p I ≠ 0 := by
  obtain ⟨v, hvImpl⟩ := Finsupp.support_nonempty_iff.2 hI; intro h
  have key := congrFun (addIdentity_15 (p := p) (Finsupp.single v (I v)) (I.erase v)) v.1.1
  rw [Finsupp.single_add_erase, h, finsuppEqSingle, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at key
  exact Finsupp.mem_support_iff.1 hvImpl
    ((mul_eq_zero.1 (add_eq_zero.1 key.symm).1).resolve_left (powNeZero_4 _))

omit [Fintype ι] in
private theorem valueNeZero_681 {l : ι} {n : ℕ} (hn : n ≠ 0) : (Pi.single l n : ι → ℕ) ≠ 0 :=
  fun e => hn (by simpa using congrFun e l)

section submoduleIdentity
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : FamImpl K A W}
  {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem depGt_3 (hR : AddCommMonoidData R) : AddCommMonoidData fun I : ProjectiveVarietiesCondition dep => R (mapDomainEqDegree p I) :=
  ⟨by simpa only [depEqZero] using hR.zero,
    fun a b w w' h h' => by simpa only [addIdentity_15] using hR.add _ _ _ _ h h'⟩

theorem depInProof_45 (hp : (p : A) = 0) (hR : AddCommMonoidData R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) :
    F.IsLocalRingIdealCondition (fun I => R (mapDomainEqDegree p I)) (cardEqAlgebraMap p dep c l i ν) := by
  intro I
  by_cases h0 : (cardEqAlgebraMap p dep c l i ν).coeff I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := singleIdentity_34 c hp l i ν I h0; show _ ∈ F.G (R (mapDomainEqDegree p I))
  rw [hz, hs, mul_comm (p ^ i), ← smul_eq_mul s, Pi.single_smul]
  exact F.subfieldMemSubmoduleDep (F.comapLinearMap hR hν s) z

theorem depMemSingle_2 (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) (hR : AddCommMonoidData R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {l l' : ι} (hl : 0 < dep l) (i : ℕ) {i' : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (cardEqAlgebraMap p dep c l' i' ν).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) -
      (if l' = l ∧ i' = i then ν else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rw [depIdentity_66 hc hp, sub_self]; exact zero_mem _
  rw [sub_zero]
  by_cases h0 : (cardEqAlgebraMap p dep c l' i' ν).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := singleIdentity_34 c hp l' i' ν _ h0; rw [finsuppEqSingle_4] at hs
  have hll : l' = l := by
    by_contra hNeInProof; have h1 := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' hNeInProof] at h1; exact powNeZero_4 i h1
  subst hll
  have hi : p ^ i = p ^ i' * s := by
    have h1 := congrFun hs l'; rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  rw [hz]; rcases s with _ | _ | t
  · exact absurd (hi.trans (mul_zero _)) (powNeZero_4 i)
  · exact (h ⟨rfl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (hi.trans (mul_one _))).symm⟩).elim
  have hpowImpl : ν ^ (t + 1) ∈ F.G (R (Pi.single l' (p ^ i' * (t + 1)))) := by
    have h1 := F.comapLinearMap hR hν (t + 1); rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at h1
  rw [hi, mul_add, mul_one, Pi.single_add, pow_succ]
  exact F.subfieldMemSubmoduleDep (F.mul (fun w w' => hR' _ _ w w' (valueNeZero_681 (mul_ne_zero
    (powNeZero_4 _) t.succ_ne_zero)) (valueNeZero_681 (powNeZero_4 _))) hpowImpl hν) z

theorem depMemSingle (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : A) = 0) (hR : AddCommMonoidData R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w'))
    {α : Type} (s : Finset α) {L : α → ι} {e : α → ℕ} {ν : α → A}
    (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, cardEqAlgebraMap p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have hlinImpl := Submodule.sum_mem _ fun a (ha : a ∈ s) => depMemSingle_2 hc hp hR hR' hl i (hν a ha)
  rw [Finset.sum_sub_distrib] at hlinImpl
  have hprodImpl := FamImpl.IsLocalRingIdealCondition.coeffMembership_5 (P' := fun I => R' (mapDomainEqDegree p I)) (depGt_3 hR)
    (fun _ _ _ _ hI hJImpl => by rw [addIdentity_15]; exact hR' _ _ _ _ (valueNeZero_259 hI) (valueNeZero_259 hJImpl))
    s (fun a ha => depInProof_45 (c := c) hp hR (hν a ha))
    (fun a ha => (depInProof_39 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (inrGt_3 l 0 hl) (p ^ i)) (Finsupp.single_ne_zero.2 (powNeZero_4 i))
  rw [finsuppEqSingle_4] at hprodImpl
  convert add_mem hprodImpl hlinImpl using 1; ring
end submoduleIdentity

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
