module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def existsArithmeticAbelianHeights (l : ι) (k : ℕ) (h : k < dep l) : elimInr dep := ⟨(l, k), h⟩

theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 := funext fun l => by simp [mapDomainEqDegree]

theorem addIdentity_15 (I J : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (I + J) = mapDomainEqDegree p I + mapDomainEqDegree p J := funext fun l => by simp [mapDomainEqDegree]

theorem canonicalHeightsEq (n : ℕ) (I : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (n • I) = n • mapDomainEqDegree p I := funext fun l => by simp [mapDomainEqDegree]

theorem finsuppEqSingle (v : elimInr dep) (s : ℕ) :
    mapDomainEqDegree p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l; rcases eq_or_ne v.1.1 l with rfl | h
  · simp [mapDomainEqDegree, Finsupp.weight_single]
  · simp [mapDomainEqDegree, Finsupp.weight_single, Pi.single_apply, h, h.symm]

theorem finsuppEqSingle_3 (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    mapDomainEqDegree p (Finsupp.single (existsArithmeticAbelianHeights l k h) s) = Pi.single l (s * p ^ k) :=
  finsuppEqSingle (existsArithmeticAbelianHeights l k h) s

theorem oneBound_100 (hp : 0 < p) {I : ProjectiveVarietiesCondition dep} (hI : I ≠ 0) : ∃ l, 1 ≤ mapDomainEqDegree p I l := by
  obtain ⟨v, hvImpl⟩ := Finsupp.support_nonempty_iff.2 hI
  have e := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (le_refl (I v)))
  refine ⟨v.1.1, e ▸ ?_⟩; rw [addIdentity_15, finsuppEqSingle, Pi.add_apply, Pi.single_eq_same]
  exact le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvImpl)) (pow_pos hp _))

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def subsemiringDep (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (idealMvPowerSeries A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (mapDomainEqDegree p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => by rw [MvPolynomial.coeff_add]; exact add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rcases eq_or_ne I 0 with rfl | h
    · rw [coeff_zero_one, depEqZero]; exact SetLike.one_mem_graded Φ
    · rw [coeff_one, if_neg (Ne.symm h)]; exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]; refine sum_mem fun x hx => ?_
    have e : mapDomainEqDegree p x.1 + mapDomainEqDegree p x.2 = mapDomainEqDegree p I := by
      rw [← addIdentity_15, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    exact e ▸ SetLike.mul_mem_graded (hP x.1) (hQ x.2)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomialMemSubsemiringDep {J : ProjectiveVarietiesCondition dep} {a : A} (ha : a ∈ Φ (mapDomainEqDegree p J)) :
    monomial J a ∈ subsemiringDep p dep Φ := fun I => by
  rcases eq_or_ne J I with rfl | h <;> simp [coeff_monomial, *]

end iso

def addSubmonoidInProof_6 (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem gradedMonoidAddSubmonoid (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (addSubmonoidInProof_6 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, (zero_smul ℕ w₀).symm, (pow_zero ν).symm⟩
  mul_mem := fun w w' x y hx hy => by
    have h := AddSubmonoid.mul_mem_mul hx hy
    rw [addSubmonoidInProof_6, addSubmonoidInProof_6, AddSubmonoid.closure_mul_closure] at h
    refine AddSubmonoid.closure_mono ?_ h
    rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, by rw [hs, ht, add_smul], (pow_add ν s t).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (addSubmonoidInProof_6 w₀ ν) := gradedMonoidAddSubmonoid w₀ ν

omit [DecidableEq ι] in
theorem wEqPow {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A}
    (hx : x ∈ addSubmonoidInProof_6 w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
  suffices H : x = 0 ∨ ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s from H.resolve_left h0
  clear h0; unfold addSubmonoidInProof_6 at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact .inr ⟨s, 1, hs, by simp⟩
  | zero => exact .inl rfl
  | add a b _ _ iha ihb =>
    rcases iha with rfl | ⟨s, z, hs, rfl⟩
    · simpa using ihb
    rcases ihb with rfl | ⟨t, u, ht, rfl⟩
    · exact .inr ⟨s, z, hs, by simp⟩
    obtain rfl : s = t := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl)
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hs.symm.trans ht) l)
    exact .inr ⟨s, z + u, hs, by push_cast; ring⟩

omit [DecidableEq ι] in
theorem coeffIdentity_67 (v : elimInr dep) (P Q : idealMvPowerSeries A dep) :
    (P * Q).coeff (Finsupp.single v 1) = P.coeff (Finsupp.single v 1) * constantCoeff Q +
      constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : idealMvPowerSeries A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem coeffIdentity_63 {β : Type} (v : elimInr dep) (s : Finset β) {f : β → idealMvPowerSeries A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one, if_neg]
    exact fun h => Finsupp.single_ne_zero.2 one_ne_zero h.symm
  | insert b s hb ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeffIdentity_67, ih hf.2, hf.1, map_prod,
      Finset.prod_eq_one hf.2, mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def submonoidDep : Submonoid (idealMvPowerSeries A dep) where
  carrier := {T | DepConstantCoeffDepData p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp only [map_one, mul_one]⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, one_mul], fun S _ _ x y => by
      simp only [map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem submonoidDepIff {T : idealMvPowerSeries A dep} : T ∈ submonoidDep p dep A ↔ DepConstantCoeffDepData p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : idealMvPowerSeries A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeffMemSubmodule (T : idealMvPowerSeries A dep) (I : ProjectiveVarietiesCondition dep) : T.coeff I ∈ submoduleInProof_113 p K T (mapDomainEqDegree p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem gradedMonoidSubmodule (h : DepConstantCoeffDepData p T) : SetLike.GradedMonoid (submoduleInProof_113 p K T) where
  one_mem := by
    simpa only [show T.coeff 0 = 1 from h.zero, depEqZero] using coeffMemSubmodule (p := p) K T 0
  mul_mem := fun _ _ _ _ hx hy => h.mulMemIteratedPreimage K hx hy

theorem coeffIdentity_75 (hp : (p : A) = 0) (h : DepConstantCoeffDepData p T) (l : ι) (h0 : 0 < dep l) (k : ℕ)
    (hk : k < dep l) :
    T.coeff (Finsupp.single (existsArithmeticAbelianHeights l k hk) 1) = T.coeff (Finsupp.single (existsArithmeticAbelianHeights l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih =>
    calc _ = T.coeff (Finsupp.single (existsArithmeticAbelianHeights l k (by omega)) 1) ^ p := (h.coeffIdentity_40 hp l k 1 hk).symm
      _ = _ := by rw [ih, ← pow_mul, ← pow_succ]

theorem coeffEqZero_13 (hp : (p : A) = 0) (h : DepConstantCoeffDepData p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (existsArithmeticAbelianHeights l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = dep l := ⟨dep l - 1, by omega⟩
  have e : p ^ dep l = p ^ k * p := by rw [← hk, pow_succ]
  rw [e, pow_mul, ← coeffIdentity_75 hp h l h0 k (by omega)]
  exact h.coeffEqZero_16 hp (existsArithmeticAbelianHeights l k (by omega)) hk one_ne_zero

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
