module
public import P.ThetaIntegralModels.UniformCechExactness.LinearOrderIsEmptyCondition

@[expose] public section

noncomputable section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial RankTwistDiffVertexData

variable {ι B : Type*} [CommRing B]

private def addMonoidAlgebraSingle_9 [DecidableEq ι] (J : Finset ι) (z : ℤ) : addMonoidAlgebra_2 ι B :=
  AddMonoidAlgebra.single (fun i => if i ∈ J then z else 0) 1

private theorem mulEqAdd_96 [DecidableEq ι] (J : Finset ι) (a b : ℤ) :
    (addMonoidAlgebraSingle_9 J a : addMonoidAlgebra_2 ι B) * addMonoidAlgebraSingle_9 J b = addMonoidAlgebraSingle_9 J (a + b) := by
  rw [addMonoidAlgebraSingle_9, addMonoidAlgebraSingle_9, AddMonoidAlgebra.single_mul_single, mul_one, addMonoidAlgebraSingle_9]
  congr 1
  funext i
  split_ifs <;> simp_all

private theorem oneIdentity_364 [DecidableEq ι] (J : Finset ι) :
    (addMonoidAlgebraSingle_9 J 0 : addMonoidAlgebra_2 ι B) = 1 := by
  rw [addMonoidAlgebraSingle_9, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  simp

private theorem emptyEqOne_2 [DecidableEq ι] (z : ℤ) :
    (addMonoidAlgebraSingle_9 ∅ z : addMonoidAlgebra_2 ι B) = 1 := by
  rw [addMonoidAlgebraSingle_9, AddMonoidAlgebra.one_def]
  congr 1

private theorem mulEqG_2 [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (g : addMonoidAlgebra_2 ι B) : addMonoidAlgebraSingle_9 J (-z) * (addMonoidAlgebraSingle_9 J z * g) = g := by
  rw [← mul_assoc, mulEqAdd_96, neg_add_cancel, oneIdentity_364, one_mul]

private theorem eraseIdentity_7 [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J)
    (z : ℤ) : (addMonoidAlgebraSingle_9 J z : addMonoidAlgebra_2 ι B) = addMonoidAlgebraSingle_9 {j} z * addMonoidAlgebraSingle_9 (J.erase j) z := by
  rw [addMonoidAlgebraSingle_9, addMonoidAlgebraSingle_9, addMonoidAlgebraSingle_9, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [h]

private theorem powIdentity_567 [DecidableEq ι] (i : ι) (n : ℕ) :
    mvPolynomialInProof_123 ι B (X i ^ n) = addMonoidAlgebraSingle_9 {i} n := by
  rw [map_pow, addMonoidAlgebraSingle_9]
  simp only [mvPolynomialInProof_123, X, AddMonoidAlgebra.mapDomainRingHom_apply]
  erw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow]
  congr 1
  · funext k
    by_cases h : k = i <;> simp [toFunMapZero, h]
  · simp

private theorem prodIdentity_119 [DecidableEq ι] (J : Finset ι) (n : ℕ) :
    mvPolynomialInProof_123 ι B (∏ i ∈ J, X i ^ n) = addMonoidAlgebraSingle_9 J n := by
  induction J using Finset.induction_on with
  | empty => simp [emptyEqOne_2]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, powIdentity_567,
      eraseIdentity_7 (Finset.mem_insert_self a s), Finset.erase_insert ha]

private theorem injectiveInProof_56 : Function.Injective (toFunMapZero ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [toFunMapZero] using congrFun h i

private theorem injectiveInProof_87 : Function.Injective (mvPolynomialInProof_123 ι B) :=
  AddMonoidAlgebra.mapDomain_injective injectiveInProof_56

private theorem coeffIdentity_169 (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (mvPolynomialInProof_123 ι B p).coeff (toFunMapZero ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective injectiveInProof_56 _ _

private theorem aIdentity_94 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvPolynomialInProof_123 ι B p).coeff.support) :
    ∃ d ∈ p.support, toFunMapZero ι d = a := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support ha)

private theorem fIdentity_18 [Finite ι] (f : addMonoidAlgebra_2 ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mvPolynomialInProof_123 ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ injectiveInProof_56 f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [toFunMapZero, hf a ha i]

private theorem addMemCoeff {b a : ι → ℤ} {f : addMonoidAlgebra_2 ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

private theorem aIdentityAddMonoidHom [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (p : MvPolynomial ι B) : RenamingDisjointCondition J (addMonoidAlgebraSingle_9 J z * mvPolynomialInProof_123 ι B p) := fun a ha i hi => by
  obtain ⟨d, -, hd⟩ := aIdentity_94 (addMemCoeff ha)
  have := congrFun hd i
  simp only [toFunMapZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, hi,
    ↓reduceIte, neg_zero, zero_add] at this
  omega

private theorem cardInProof_117 [Fintype ι] [DecidableEq ι] {d : ℤ}
    {g : addMonoidAlgebra_2 ι B} (hg : CoeffSupportCondition_2 d g) (J : Finset ι) (z : ℤ) :
    CoeffSupportCondition_2 (d + z * J.card) (addMonoidAlgebraSingle_9 J z * g) := fun a ha => by
  have := hg _ (addMemCoeff ha)
  have hs : ∑ i, (if i ∈ J then z else 0) = z * J.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
  linarith

private theorem aIdentityFinsupp [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) : CoeffSupportCondition_2 n (mvPolynomialInProof_123 ι B p) := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := aIdentity_94 ha
  have h := hp (Finsupp.mem_support_iff.1 hd)
  change Finsupp.weight (fun _ => 1) d = n at h
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
  simp only [toFunMapZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast h

private theorem pMemHomogeneousSubmodule [Fintype ι] {p : MvPolynomial ι B}
    {n : ℕ} (h : CoeffSupportCondition_2 n (mvPolynomialInProof_123 ι B p)) : p ∈ homogeneousSubmodule ι B n := by
  rw [mem_homogeneousSubmodule]
  intro d hd
  have h' := h _ (by rwa [Finsupp.mem_support_iff, coeffIdentity_169])
  change Finsupp.weight (fun _ => 1) d = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [toFunMapZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  exact_mod_cast h'

private theorem mulIdentity_1162 [Finite ι] [DecidableEq ι] {K : Finset ι}
    {g : addMonoidAlgebra_2 ι B} (hg : RenamingDisjointCondition K g) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ r, mvPolynomialInProof_123 ι B r = addMonoidAlgebraSingle_9 K n * g := by
  have := Fintype.ofFinite ι
  refine ⟨g.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat,
    fun n hn => fIdentity_18 _ fun a ha i => ?_⟩
  have ha' := addMemCoeff ha
  have h1 := (Finset.le_sup
    (f := fun i => (-(-(fun i => if i ∈ K then (n : ℤ) else 0) + a) i).toNat)
    (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha')
  by_cases hi : i ∈ K
  · simp only [Pi.add_apply, Pi.neg_apply, hi, ↓reduceIte] at h1
    omega
  · have := hg _ ha' i hi
    simpa [hi] using this

private theorem rangeBound_13 {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℕ) (a : α) (b : β) :
    F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private theorem linearMapEqIdeal [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (I : Finset ι)
    (n : ℕ) (v : MvPolynomial ι B ⧸ 𝔞) :
    (endInProof_7 (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) I ^ n) v =
      Ideal.Quotient.mk 𝔞 (∏ i ∈ I, X i ^ n) * v := by
  have hlist : ∀ l : List ι,
      (l.map fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (l.map X).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one]; rfl
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  have hSortEqMvPolynomial : ((I.sort (· ≤ ·)).map X).prod = ∏ i ∈ I, (X i : MvPolynomial ι B) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe]
  rw [endInProof_7, hlist, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, hSortEqMvPolynomial,
    Finset.prod_pow]

private theorem filterCardEqIdeal [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (N : ℕ)
    (r : Finset ι → MvPolynomial ι B) (J : Finset ι) :
    filterCard (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N
        (fun K => Ideal.Quotient.mk 𝔞 (r K)) J =
      Ideal.Quotient.mk 𝔞
        (∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * r (J.erase j))) := by
  simp [filterCard, LinearMap.pow_mulLeft, map_sum]

private theorem mulEqFilter [LinearOrder ι] (g : Finset ι → addMonoidAlgebra_2 ι B)
    (J : Finset ι) (z : ℤ) :
    addMonoidAlgebraSingle_9 J z * filterCard_2 g J = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
      (addMonoidAlgebraSingle_9 {j} z * (addMonoidAlgebraSingle_9 (J.erase j) z * g (J.erase j))) := by
  rw [filterCard_2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, eraseIdentity_7 hj, mul_assoc]

theorem hrankHtwist : LinearOrderIdealCondition_4.{u} := by
  intro ι B _ _ _ C 𝔞 hrank htwist hpres q m hex N c hc hIdealIdentity_4
  set L := mvPolynomialInProof_123 ι B
  set k₀ : Fin (C.rank 0) := ⟨0, by omega⟩
  have hlift : ∀ I : Finset ι, ∃ p : MvPolynomial ι B, p ∈ homogeneousSubmodule ι B (m + q * N) ∧
      (I.card = q → Ideal.Quotient.mk 𝔞 p = c I) ∧ (I.card ≠ q → p = 0) := by
    intro I
    by_cases hI : I.card = q
    · obtain ⟨⟨p, hp⟩, hpc⟩ := LinearMap.mem_range.1 (hc I hI)
      exact ⟨p, hp, fun _ => hpc, fun h => (h hI).elim⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hI h).elim, fun _ => rfl⟩
  choose P hIsHomogeneousEqAevalIdentity hPc hP0 using hlift
  set g : Finset ι → MvPolynomial ι B := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * P (J.erase j))
  have hg0 : ∀ J : Finset ι, J.card ≠ q + 1 → g J = 0 := fun J hJImpl =>
    Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [hP0 _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, smul_zero]
  have hRedIdentity_4 : ∀ J : Finset ι, ∃ (M : ℕ) (U : Fin (C.rank 1) → MvPolynomial ι B),
      (J.card ≠ q + 1 → U = 0) ∧ (C.diff 0).mulVec U = fun _ => (∏ i ∈ J, X i ^ M) * g J := by
    intro J
    by_cases hJImpl : J.card = q + 1
    · obtain ⟨M, hM⟩ := hIdealIdentity_4 J hJImpl
      have hk : filterCard (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N c J =
          Ideal.Quotient.mk 𝔞 (g J) := by
        rw [← filterCardEqIdeal]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        rw [hPc _ (by rw [Finset.card_erase_of_mem hj, hJImpl]; rfl)]
      have hmem : (∏ i ∈ J, X i ^ M) * g J ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← linearMapEqIdeal, ← hk, hM]
      obtain ⟨U, hU⟩ := (hpres fun _ => (∏ i ∈ J, X i ^ M) * g J).2 fun _ => hmem
      exact ⟨M, U, fun h => (h hJImpl).elim, hU⟩
    · exact ⟨0, 0, fun _ => rfl, by rw [Matrix.mulVec_zero, hg0 J hJImpl, mul_zero]; rfl⟩
  choose M U hU0Impl hU using hRedIdentity_4
  set c' : Finset ι → Fin (C.rank 0) → addMonoidAlgebra_2 ι B := fun I _ => addMonoidAlgebraSingle_9 I (-N) * L (P I)
  set e : Finset ι → Fin (C.rank 1) → addMonoidAlgebra_2 ι B :=
    fun J => (addMonoidAlgebraSingle_9 J (-(N + M J : ℤ)) : addMonoidAlgebra_2 ι B) • (L ∘ U J)
  have hc' : CardEqCardRenamingZIdentityVertex q c' :=
    ⟨fun I hI => by_contra fun h => hI (funext fun _ => by simp [c', hP0 I h]),
      fun I _ => aIdentityAddMonoidHom _ _ _⟩
  have hRankIdentity_2 : VertexCondition (C.rankInProof 0 m) c' := fun I k => by
    by_cases hI : I.card = q
    · have := cardInProof_117
        (aIdentityFinsupp ((mem_homogeneousSubmodule _ _).1 (hIsHomogeneousEqAevalIdentity I))) I (-N)
      convert this using 1
      simp [RankTwistDiffVertexData.rankInProof, htwist, hI]
      ring
    · simp [c', hP0 I hI, CoeffSupportCondition_2]
  have he : CardEqCardRenamingZIdentityVertex (q + 1) e :=
    ⟨fun J hJImpl => by_contra fun h => hJImpl (funext fun l => by simp [e, hU0Impl J h]),
      fun J l => show RenamingDisjointCondition J (addMonoidAlgebraSingle_9 J _ * L (U J l)) from aIdentityAddMonoidHom _ _ _⟩
  have hAddLeL : ∀ J, addMonoidAlgebraSingle_9 J N * filterCard_2 (fun I => addMonoidAlgebraSingle_9 I (-N) * L (P I)) J = L (g J) := by
    intro J
    rw [mulEqFilter]
    simp only [g, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [powIdentity_567, ← mul_assoc (addMonoidAlgebraSingle_9 (J.erase j) _), mulEqAdd_96,
      add_neg_cancel, oneIdentity_364, one_mul]
  have hcd : filterCard_2 c' = C.rankInProof_2 0 e := by
    funext J k
    have h1 : filterCard_2 c' J k = filterCard_2 (fun I => addMonoidAlgebraSingle_9 I (-N) * L (P I)) J := by
      simp [filterCard_2, c', Finset.sum_apply]
    rw [h1, ← mulEqG_2 J N (filterCard_2 _ J), hAddLeL, rankInProof_2, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hU, map_mul, prodIdentity_119,
      ← mul_assoc, mulEqAdd_96]
    congr 3
    ring
  obtain ⟨b', f, hb', hHbHc_2, hf, -, hcf⟩ := hex c' e hc' hRankIdentity_2 he hcd
  choose mulIdentity hMulIdentityEqSqrt using fun K l => mulIdentity_1162 (hb'.renamingZIdentity K l)
  choose Nf hEvalEqNorm using fun K l => mulIdentity_1162 (hf.renamingZIdentity K l)
  set N' := ∑ K, ∑ l, mulIdentity K l + ∑ K, ∑ l, Nf K l
  choose r hr using fun K l => hMulIdentityEqSqrt K l (N + N') (by have := rangeBound_13 mulIdentity K l; omega)
  choose s hs using fun K l => hEvalEqNorm K l (N + N') (by have := rangeBound_13 Nf K l; omega)
  refine ⟨N', fun K => Ideal.Quotient.mk 𝔞 (r K k₀), fun K _ => ?_, fun I hI => ?_⟩
  · refine LinearMap.mem_range.2 ⟨⟨r K k₀, pMemHomogeneousSubmodule ?_⟩, rfl⟩
    rw [hr]
    convert cardInProof_117 (hHbHc_2 K k₀) K (N + N' : ℕ) using 1
    simp [RankTwistDiffVertexData.rankInProof, htwist]
    ring
  ·
    have key : L ((∏ i ∈ I, X i ^ N') * P I) = L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (X j ^ (N + N') * r (I.erase j) k₀) + (C.diff 0).mulVec (s I) k₀) := by
      have h := congrArg (addMonoidAlgebraSingle_9 I (N + N' : ℕ) * ·) (congrFun (congrFun hcf I) k₀)
      simp only [Pi.add_apply, mul_add] at h
      have hAddEqProd_2 : addMonoidAlgebraSingle_9 I (N + N' : ℕ) * c' I k₀ = L ((∏ i ∈ I, X i ^ N') * P I) := by
        rw [map_mul, prodIdentity_119, ← mul_assoc, mulEqAdd_96]
        congr 2
        push_cast
        ring
      have hFilterCardIdentity : addMonoidAlgebraSingle_9 I (N + N' : ℕ) * filterCard_2 b' I k₀ =
          L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
            (X j ^ (N + N') * r (I.erase j) k₀)) := by
        have : filterCard_2 b' I k₀ = filterCard_2 (fun K => b' K k₀) I := by
          simp [filterCard_2, Finset.sum_apply]
        rw [this, mulEqFilter, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_mul, powIdentity_567, hr]
      have hfI : addMonoidAlgebraSingle_9 I (N + N' : ℕ) * C.rankInProof_2 0 f I k₀ =
          L ((C.diff 0).mulVec (s I) k₀) := by
        have : (addMonoidAlgebraSingle_9 I (N + N' : ℕ) : addMonoidAlgebra_2 ι B) • f I = L ∘ s I :=
          funext fun l => (hs I l).symm
        rw [rankInProof_2, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, this,
          ← RingHom.map_mulVec]
      rw [map_add, ← hAddEqProd_2, ← hFilterCardIdentity, ← hfI, h]
    have aevalEqEvalEval := injectiveInProof_87 key
    rw [linearMapEqIdeal, ← hPc I hI, ← map_mul, filterCardEqIdeal, aevalEqEvalEval, map_add, add_eq_left.2]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hpres _).1 ⟨s I, rfl⟩ k₀

end Arithmetic.AbelianHeights.UniformCechExactness
