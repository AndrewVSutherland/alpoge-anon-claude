module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace subsemiringDep
variable {p : ℕ} [Fact p.Prime]

def matrixGtEval {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem wittVectorIdentity_107 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (matrixGtEval x a) = matrixGtEval (f x) (WittVector.map f a) := by
  ext j
  simp only [matrixGtEval, WittVector.map_coeff, WittVector.coeff_mk, map_mul, map_pow]
theorem wittVectorIdentity_129 {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = matrixGtEval x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  funext n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply]
  rw [WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_apply,
    WittVector.ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial, Finset.mul_sum]
  simp only [matrixGtEval, WittVector.coeff_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : p ^ i * p ^ (n - i) = p ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [mul_pow, ← pow_mul, e]
  ring
theorem wittVectorIdentity_90 {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = matrixGtEval x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, wittVectorIdentity_107, wittVectorIdentity_129]
theorem wittVectorIdentity_97 {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = matrixGtEval x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hA : WittVector.map f (WittVector.mk p fun j => MvPolynomial.X (some j)) = a := by
    ext j
    simp [f, WittVector.map_coeff, WittVector.coeff_mk]
  have key := congrArg (WittVector.map f)
    (wittVectorIdentity_90 (p := p) (MvPolynomial.X none) (WittVector.mk p fun j => MvPolynomial.X (some j)))
  rw [map_mul, WittVector.map_teichmuller, wittVectorIdentity_107, hA] at key
  simpa [f] using key
end subsemiringDep

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MulCompatibleAddSubgroups S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem wittVectorEqCoeff (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [subsemiringDep.wittVectorIdentity_97]
  rfl
namespace subsemiringDep
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def fMemIdeal (Φ : MulCompatibleAddSubgroups S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

private theorem coeffIff_30 {Φ : MulCompatibleAddSubgroups S} {f : LaurentPolynomial S} :
    f ∈ fMemIdeal Φ ↔ ∀ x, f.coeff x ∈ Φ.F x :=
  Iff.rfl

theorem addMonoidAlgebraIff {Φ : MulCompatibleAddSubgroups S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ fMemIdeal Φ ↔ s ∈ Φ.F x := by
  rw [coeffIff_30]
  refine ⟨fun h => by
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using h x, fun h y => ?_⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with e
  · exact e ▸ h
  · exact zero_mem _
def subringWittVector_2 (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem coeffIff_24 {A : Subring S} {w : WittVector p S} : w ∈ subringWittVector_2 A ↔ ∀ j, w.coeff j ∈ A := by
  rw [subringWittVector_2, RingHom.mem_range]
  constructor
  · rintro ⟨v, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (v.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩
def mapDomainEqDegree (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem coeffIff_25 {Φ : MulCompatibleAddSubgroups S} {γ : ℤ} {c : WittVector p S} :
    mapDomainEqDegree γ c ∈ subringWittVector_2 (fMemIdeal Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [coeffIff_24]
  refine forall_congr' fun j => ?_
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [mapDomainEqDegree, wittVectorEqCoeff, WittVector.map_coeff, LaurentPolynomial.T_pow, e,
    mul_comm (LaurentPolynomial.T _), ← LaurentPolynomial.single_eq_C_mul_T, addMonoidAlgebraIff]
theorem addIdentity_15 (γ : ℤ) (c d : WittVector p S) : mapDomainEqDegree γ (c + d) = mapDomainEqDegree γ c + mapDomainEqDegree γ d := by
  simp only [mapDomainEqDegree, map_add, mul_add]
theorem mapNegMulNegEq (γ : ℤ) (c : WittVector p S) : mapDomainEqDegree γ (-c) = -mapDomainEqDegree γ c := by
  simp only [mapDomainEqDegree, map_neg, mul_neg]
theorem addEqMul_8 (γ δ : ℤ) (c d : WittVector p S) : mapDomainEqDegree (γ + δ) (c * d) = mapDomainEqDegree γ c * mapDomainEqDegree δ d := by
  simp only [mapDomainEqDegree, LaurentPolynomial.T_add, map_mul]
  ring
def algebraicIndependentEqZero (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem coeffIdentity_130 {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (algebraicIndependentEqZero m a).coeff j = a.coeff j := by
  rw [algebraicIndependentEqZero, WittVector.coeff_mk, if_pos h]
theorem existsSupport {Φ : MulCompatibleAddSubgroups S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : AnalyticAtCondition Φ γ m a) :
    mapDomainEqDegree γ (algebraicIndependentEqZero m a) ∈ subringWittVector_2 (fMemIdeal Φ) := by
  rw [coeffIff_25]
  intro j
  rw [algebraicIndependentEqZero, WittVector.coeff_mk]
  split_ifs with hj
  exacts [h j hj, zero_mem _]
theorem coeffIff_19 {Φ : MulCompatibleAddSubgroups S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : mapDomainEqDegree γ c ∈ subringWittVector_2 (fMemIdeal Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : AnalyticAtCondition Φ γ m a := by
  intro j hj
  rw [e j hj]
  exact coeffIff_25.1 h j
end subsemiringDep

open subsemiringDep

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MulCompatibleAddSubgroups S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem wittVectorIffCoeff : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
    simpa only [WittVector.coeff_truncate] using this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.1 i.2)
namespace subsemiringDep
theorem powerSeriesIdentity_4 {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b :=
  wittVectorIffCoeff.2 h
theorem wittVectorIdentity_26 (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (algebraicIndependentEqZero m a) = WittVector.truncate (m + 1) a :=
  powerSeriesIdentity_4 fun _ hj => coeffIdentity_130 a hj
end subsemiringDep

set_option linter.unusedSectionVars false
theorem AnalyticAtCondition.aevalIff : AnalyticAtCondition Φ γ m (0 : WittVector p S) := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _
theorem AnalyticAtCondition.ackMembership : AnalyticAtCondition Φ 0 m (1 : WittVector p S) := by
  intro j _
  rw [zero_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]
    exact Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
    exact zero_mem _
theorem AnalyticAtCondition.of_eqImpl (ha : AnalyticAtCondition Φ γ m a) (e : γ = δ) : AnalyticAtCondition Φ δ m a :=
  e ▸ ha
theorem AnalyticAtCondition.add (ha : AnalyticAtCondition Φ γ m a) (hb : AnalyticAtCondition Φ γ m b) : AnalyticAtCondition Φ γ m (a + b) := by
  refine coeffIff_19 (c := algebraicIndependentEqZero m a + algebraicIndependentEqZero m b) ?_ (wittVectorIffCoeff.1 ?_)
  · rw [addIdentity_15]
    exact add_mem (existsSupport ha) (existsSupport hb)
  · rw [map_add, map_add, wittVectorIdentity_26, wittVectorIdentity_26]
theorem AnalyticAtCondition.existsCharZeroIsAlgClosed (ha : AnalyticAtCondition Φ γ m a) : AnalyticAtCondition Φ γ m (-a) := by
  refine coeffIff_19 (c := -algebraicIndependentEqZero m a) ?_ (wittVectorIffCoeff.1 ?_)
  · rw [mapNegMulNegEq]
    exact neg_mem (existsSupport ha)
  · rw [map_neg, map_neg, wittVectorIdentity_26]
theorem AnalyticAtCondition.mul (ha : AnalyticAtCondition Φ γ m a) (hb : AnalyticAtCondition Φ δ m b) : AnalyticAtCondition Φ (γ + δ) m (a * b) := by
  refine coeffIff_19 (c := algebraicIndependentEqZero m a * algebraicIndependentEqZero m b) ?_ (wittVectorIffCoeff.1 ?_)
  · rw [addEqMul_8]
    exact mul_mem (existsSupport ha) (existsSupport hb)
  · rw [map_mul, map_mul, wittVectorIdentity_26, wittVectorIdentity_26]
theorem AnalyticAtCondition.pow (ha : AnalyticAtCondition Φ γ m a) (r : ℕ) : AnalyticAtCondition Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact AnalyticAtCondition.ackMembership.of_eqImpl (by simp)
  | succ r ih =>
    rw [pow_succ]
    exact (ih.mul ha).of_eqImpl (by push_cast; ring)
theorem AnalyticAtCondition.mprInProof {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, AnalyticAtCondition Φ γ m (c i)) :
    AnalyticAtCondition Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact AnalyticAtCondition.aevalIff
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem AnalyticAtCondition.lamWittVector {x : S} (hx : x ∈ Φ.F γ) : AnalyticAtCondition Φ γ m (WittVector.teichmuller p x) := by
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]
    exact zero_mem _
theorem AnalyticAtCondition.mono (hm : Monotone Φ.F) (ha : AnalyticAtCondition Φ γ m a) (h : γ ≤ δ) : AnalyticAtCondition Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)
theorem AnalyticAtCondition.coeffEqSupport {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : AnalyticAtCondition Φ 0 m (coeffEqSupport p k S c) := by
  intro j _
  rw [WittVectorDegrees.coeffEqSupport, WittVector.map_coeff, zero_mul]
  exact hk _
theorem AnalyticAtCondition.arithmeticActionImpl {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, AnalyticAtCondition Φ γ m (z i)) (i : Fin n) :
    AnalyticAtCondition Φ γ m (arithmeticActionImpl B z i) := by
  simp only [WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact AnalyticAtCondition.mprInProof fun j _ => ((AnalyticAtCondition.coeffEqSupport hk _).mul (hz j)).of_eqImpl (zero_add γ)
namespace subsemiringDep
theorem coeffIdentity_17 {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    ← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have e := fun z : WittVector p S => WittVector.iterate_verschiebung_coeff z j 0
  simp only [zero_add] at e
  rw [e, e, e, WittVector.add_coeff_zero]
end subsemiringDep

private theorem cEqWittVector (c : WittVector p S) (j : ℕ) :
    c = WittVector.mk p (fun l => if l < j then c.coeff l else 0) +
      WittVector.mk p (fun l => if l < j then 0 else c.coeff l) := by
  ext l
  rw [WittVector.coeff_add_of_disjoint l _ _ fun n => by
    simp only [WittVector.coeff_mk]; split_ifs <;> simp]
  simp only [WittVector.coeff_mk]
  split_ifs <;> simp

private theorem coeffIdentity_253 {L H : WittVector p S} {j : ℕ} (hH : ∀ l < j, H.coeff l = 0) :
    (L + H).coeff j = L.coeff j + H.coeff j := by
  obtain ⟨h0, hj⟩ := coeffIdentity_17 (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else L.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) hH
  have hd : ∀ n, (WittVector.mk p fun l => if l < j then L.coeff l else 0).coeff n = 0 ∨
      (WittVector.mk p (fun l => if l < j then 0 else L.coeff l) + H).coeff n = 0 := by
    intro n
    by_cases hn : n < j
    · exact Or.inr (h0 n hn)
    · left
      simp [WittVector.coeff_mk, hn]
  conv_lhs => rw [cEqWittVector L j, add_assoc, WittVector.coeff_add_of_disjoint j _ _ hd, hj]
  simp [WittVector.coeff_mk]

theorem coeffMemA (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A)
    (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  have hlo : ∀ c : WittVector p S, (∀ l < j, c.coeff l ∈ A) →
      (WittVector.mk p fun l => if l < j then c.coeff l else 0) ∈ subringWittVector_2 A := fun c hc =>
    coeffIff_24.2 fun l => by
      rw [WittVector.coeff_mk]
      split_ifs with hl
      exacts [hc l hl, zero_mem _]
  obtain ⟨h0, hj⟩ := coeffIdentity_17 (j := j)
    (x := WittVector.mk p fun l => if l < j then 0 else a.coeff l)
    (y := WittVector.mk p fun l => if l < j then 0 else b.coeff l)
    (fun l hl => by simp [WittVector.coeff_mk, hl]) (fun l hl => by simp [WittVector.coeff_mk, hl])
  have key := coeffIdentity_253 (L := (WittVector.mk p fun l => if l < j then a.coeff l else 0) +
    WittVector.mk p fun l => if l < j then b.coeff l else 0) h0
  rw [add_add_add_comm, ← cEqWittVector a j, ← cEqWittVector b j, hj] at key
  rw [key]
  simp only [WittVector.coeff_mk, lt_self_iff_false, if_false]
  convert coeffIff_24.1 (add_mem (hlo a ha) (hlo b hb)) j using 1
  ring
end WittVectorDegrees
