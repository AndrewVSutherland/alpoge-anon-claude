module
public import P.ThetaIntegralModels.UniformCechExactness.LinearOrderIdealCondition
public import P.ThetaIntegralModels.UniformCechExactness.SmulSumSmulSmul
public import P.ThetaIntegralModels.UniformCechExactness.UnfoldExistsNeZeroOfSumNeZero
public import P.ThetaIntegralModels.UniformCechExactness.MatrixMulVecSum
public import Mathlib.Algebra.DirectSum.Module

public section

noncomputable section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial RankTwistDiffVertexData

variable {ι B : Type u} [CommRing B]

private lemma aIdentity_94 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mvPolynomialInProof_123 ι B p).coeff.support) : ∃ e ∈ p.support, toFunMapZero ι e = a := by
  classical
  simpa [mvPolynomialInProof_123] using Finsupp.mapDomain_support ha

private lemma aIdentity_60 (J : Finset ι) (p : MvPolynomial ι B) :
    RenamingDisjointCondition J (mvPolynomialInProof_123 ι B p) := by
  intro a ha i _
  obtain ⟨e, -, rfl⟩ := aIdentity_94 ha
  simp [toFunMapZero]

private lemma arithmeticAbelianHeights_199 (J : Finset ι) : RenamingDisjointCondition J (0 : addMonoidAlgebra_2 ι B) := by
  intro a ha
  simp at ha

private lemma arithmeticAbelianHeights_192 [Fintype ι] (d : ℤ) :
    CoeffSupportCondition_2 d (0 : addMonoidAlgebra_2 ι B) := by
  intro a ha
  simp at ha

private lemma injectiveInProof_56 : Function.Injective (toFunMapZero ι) := by
  intro e e' h
  ext i
  simpa [toFunMapZero] using congrFun h i

private lemma injectiveInProof_87 : Function.Injective (mvPolynomialInProof_123 ι B) :=
  AddMonoidAlgebra.mapDomain_injective injectiveInProof_56

private lemma fIdentity_18 [Finite ι] {g : addMonoidAlgebra_2 ι B} (hg : RenamingDisjointCondition ∅ g) :
    ∃ p, mvPolynomialInProof_123 ι B p = g := by
  refine ⟨AddMonoidAlgebra.comapDomain _ injectiveInProof_56 g,
    AddMonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro a ha
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [toFunMapZero, hg a ha i (Finset.notMem_empty i)]

private lemma homogeneousSubmoduleIff [Fintype ι] (p : MvPolynomial ι B) (d : ℤ) :
    CoeffSupportCondition_2 d (mvPolynomialInProof_123 ι B p) ↔
      p ∈ if 0 ≤ d then homogeneousSubmodule ι B d.toNat else ⊥ := by
  classical
  have hsupp : (mvPolynomialInProof_123 ι B p).coeff.support = p.support.image (toFunMapZero ι) :=
    Finsupp.mapDomain_support_of_injective injectiveInProof_56 _
  have hsum (e : ι →₀ ℕ) : ∑ i, toFunMapZero ι e i = (e.degree : ℤ) := by
    simp [toFunMapZero, Finsupp.degree_eq_sum]
  have hdegImpl (e : ι →₀ ℕ) : e.degree = Finsupp.weight 1 e := by
    rw [Finsupp.degree_eq_weight_one]
    rfl
  simp only [CoeffSupportCondition_2, hsupp, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hsum]
  split_ifs with hd
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h e (mem_support_iff.2 he)
      rw [← hdegImpl]
      omega
    · have := h (mem_support_iff.1 he)
      rw [← hdegImpl] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h e he => ?_⟩
    · by_contra hp
      obtain ⟨e, he⟩ := support_nonempty.2 hp
      have := h e he
      omega
    · simp [h] at he

private def mvPolynomialInProof_746 (κ : Type*) : (κ → MvPolynomial ι B) →ₗ[B] κ → addMonoidAlgebra_2 ι B :=
  LinearMap.pi fun l =>
    AddMonoidAlgebra.mapDomainLinearMap B B (toFunMapZero ι) ∘ₗ LinearMap.proj l

private lemma mvPolynomialIdentity_487 {κ : Type*} (v : κ → MvPolynomial ι B) :
    mvPolynomialInProof_746 κ v = fun l => mvPolynomialInProof_123 ι B (v l) :=
  rfl

private lemma valueEqZero_1138 {κ : Type*} {n : ℕ} {c : Finset ι → κ → addMonoidAlgebra_2 ι B}
    (hc : CardEqCardRenamingZIdentityVertex n c) {J : Finset ι} (hJImpl : J.card ≠ n) : c J = 0 :=
  by_contra fun h => hJImpl (hc.card_eq J h)

private lemma cEqZero_20 [Fintype ι] {κ : Type*} {n : ℕ}
    {c : Finset ι → κ → addMonoidAlgebra_2 ι B} (hc : CardEqCardRenamingZIdentityVertex n c) (hn : Fintype.card ι < n) :
    c = 0 :=
  funext fun J => valueEqZero_1138 hc fun h => by
    have := Finset.card_le_univ J
    omega

private def toFunMapAdd_48 [LinearOrder ι] (M : Type*) [AddCommGroup M] [Module B M] :
    (Finset ι → M) →ₗ[B] Finset ι → M where
  toFun := filterCard_2
  map_add' c c' := by
    ext J
    simp [filterCard_2, Finset.sum_add_distrib]
  map_smul' b c := by
    ext J
    simp [filterCard_2, Finset.smul_sum, smul_comm b]

private lemma singleEqCard [LinearOrder ι] {M : Type*} [AddCommGroup M] (w : M)
    (J : Finset ι) : filterCard_2 (Pi.single ∅ w) J = if J.card = 1 then w else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp [filterCard_2, Finset.filter_singleton]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro he
    have h₁ := Finset.card_erase_of_mem hj
    have h₂ := Finset.card_pos.2 ⟨j, hj⟩
    rw [he, Finset.card_empty] at h₁
    omega

namespace RankTwistDiffVertexData

variable (C : RankTwistDiffVertexData ι B)

private def rankInProof_5 : (Finset ι → Fin (C.rank 1) → addMonoidAlgebra_2 ι B) →ₗ[B]
    Finset ι → Fin (C.rank 0) → addMonoidAlgebra_2 ι B :=
  LinearMap.pi fun J =>
    ((Matrix.mulVecLin ((C.diff 0).map (mvPolynomialInProof_123 ι B))).restrictScalars B) ∘ₗ LinearMap.proj J

private lemma rankIdentity_20 (e : Finset ι → Fin (C.rank 1) → addMonoidAlgebra_2 ι B) :
    C.rankInProof_5 e = C.rankInProof_2 0 e :=
  rfl

variable [Fintype ι]

private lemma twistIff {j : ℕ} {J : Finset ι} {d : ℤ}
    {v : Fin (C.rank j) → addMonoidAlgebra_2 ι B} :
    v ∈ C.submoduleRank j J d ↔ ∀ l, RenamingDisjointCondition J (v l) ∧ CoeffSupportCondition_2 (d - C.twist j l) (v l) :=
  Iff.rfl

private def submoduleRank_4 (j n : ℕ) (m : ℤ) :
    Submodule B (Finset ι → Fin (C.rank j) → addMonoidAlgebra_2 ι B) :=
  Submodule.pi Set.univ fun J => if J.card = n then C.submoduleRank j J m else ⊥

variable {C} in
private lemma submoduleRankIff {j n : ℕ} {m : ℤ}
    {c : Finset ι → Fin (C.rank j) → addMonoidAlgebra_2 ι B} :
    c ∈ C.submoduleRank_4 j n m ↔ CardEqCardRenamingZIdentityVertex n c ∧ VertexCondition (C.rankInProof j m) c := by
  simp only [submoduleRank_4, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨⟨fun J hJImpl => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;> have hc := h J <;>
      split_ifs at hc with hn
    · exact hn
    · exact absurd ((Submodule.mem_bot B).1 hc) hJImpl
    · exact (C.twistIff.1 hc l).1
    · simpa [(Submodule.mem_bot B).1 hc] using arithmeticAbelianHeights_199 J
    · exact (C.twistIff.1 hc l).2
    · simpa [(Submodule.mem_bot B).1 hc] using arithmeticAbelianHeights_192 _
  · rintro ⟨hc, hh⟩ J
    split_ifs with hn
    · exact fun l => ⟨hc.renamingZIdentity J l, hh J l⟩
    · exact (Submodule.mem_bot B).2 (valueEqZero_1138 hc hn)

private def submoduleSubmoduleRank (n : ℕ) (m : ℤ) : Submodule B (C.submoduleRank_4 0 n m) :=
  ((C.submoduleRank_4 1 n m).map C.rankInProof_5).comap (C.submoduleRank_4 0 n m).subtype

private abbrev SubmoduleRankCarrier (n : ℕ) (m : ℤ) : Type u :=
  C.submoduleRank_4 0 n m ⧸ C.submoduleSubmoduleRank n m

variable {C} in
private lemma subsingletonInProof_2 {m : ℤ} {p : ℕ} (hp : Fintype.card ι < p) :
    Subsingleton (C.SubmoduleRankCarrier p m) := by
  have : Subsingleton (C.submoduleRank_4 0 p m) := ⟨fun x y => Subtype.ext <| by
    rw [cEqZero_20 (submoduleRankIff.1 x.2).1 hp,
      cEqZero_20 (submoduleRankIff.1 y.2).1 hp]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

private def mvPolynomialDomain (n : ℕ) (m : ℤ) (J : {J : Finset ι // J.card = n}) :
    C.submoduleRank_4 0 n m →ₗ[B] C.submoduleRank 0 J.1 m :=
  ((LinearMap.proj J.1).comp (C.submoduleRank_4 0 n m).subtype).codRestrict _ fun c => by
    have := Submodule.mem_pi.1 c.2 J.1 (Set.mem_univ _)
    split_ifs at this with h
    · exact this
    · exact absurd J.2 h

private def submoduleRankCard (n : ℕ) (m : ℤ) :
    C.submoduleRank_4 0 n m →ₗ[B] (J : {J : Finset ι // J.card = n}) → C.SubmoduleRankSubmoduleCarrier J.1 m :=
  LinearMap.pi fun J => (Submodule.mkQ _) ∘ₗ C.mvPolynomialDomain n m J

private lemma surjectiveInProof_34 (n : ℕ) (m : ℤ) : Function.Surjective (C.submoduleRankCard n m) := by
  classical
  intro g
  choose r hr using fun J => Submodule.mkQ_surjective _ (g J)
  have hmem : (fun K => if h : K.card = n then (r ⟨K, h⟩ : Fin (C.rank 0) → addMonoidAlgebra_2 ι B)
      else 0) ∈ C.submoduleRank_4 0 n m := by
    refine Submodule.mem_pi.2 fun K _ => ?_
    dsimp only
    split_ifs with h
    · exact (r ⟨K, h⟩).2
    · exact zero_mem _
  refine ⟨⟨_, hmem⟩, funext fun J => ?_⟩
  rw [← hr J]
  simp only [submoduleRankCard, LinearMap.pi_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [mvPolynomialDomain, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  split_ifs with h
  · rfl
  · exact absurd J.2 h

private lemma linearMapIdentity_48 (n : ℕ) (m : ℤ) :
    LinearMap.ker (C.submoduleRankCard n m) = C.submoduleSubmoduleRank n m := by
  classical
  ext ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hJImpl : ∀ J : {J : Finset ι // J.card = n}, ∃ u ∈ C.submoduleRank 1 J.1 m,
        ((C.diff 0).map (mvPolynomialInProof_123 ι B)).mulVec u = c J.1 := by
      intro J
      have := congrFun h J
      simp only [submoduleRankCard, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_map] at this
      exact this
    choose u hu huc using hJImpl
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨fun K => if h : K.card = n then u ⟨K, h⟩ else 0, ?_, funext fun K => ?_⟩)
    · refine Submodule.mem_pi.2 fun K _ => ?_
      split_ifs with h
      · exact hu _
      · exact zero_mem _
    · rw [rankIdentity_20, rankInProof_2]
      split_ifs with h
      · exact huc ⟨K, h⟩
      · simp [valueEqZero_1138 (submoduleRankIff.1 hc).1 h]
  · intro h
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    funext J
    simp only [submoduleRankCard, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨e J.1, ?_, ?_⟩
    · have := Submodule.mem_pi.1 he J.1 (Set.mem_univ _)
      split_ifs at this with h'
      · exact this
      · exact absurd J.2 h'
    · exact congrFun hce J.1

variable {C}

private lemma flatInProof_10 {m : ℤ}
    (hcharts : ∀ J : Finset ι, J.Nonempty → Module.Flat B (C.SubmoduleRankSubmoduleCarrier J m)) {p : ℕ}
    (hp : 1 ≤ p) : Module.Flat B (C.SubmoduleRankCarrier p m) := by
  classical
  have (J : {J : Finset ι // J.card = p}) : Module.Flat B (C.SubmoduleRankSubmoduleCarrier J.1 m) :=
    hcharts J.1 (Finset.card_pos.1 (by rw [J.2]; omega))
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ (C.linearMapIdentity_48 p m).symm).trans
      ((C.submoduleRankCard p m).quotKerEquivOfSurjective (C.surjectiveInProof_34 p m))).trans
      (DirectSum.linearEquivFunOnFintype B _ _).symm)

variable (C)

variable [LinearOrder ι]

private lemma submoduleRankMembership {j n : ℕ} {m : ℤ} {c : Finset ι → Fin (C.rank j) → addMonoidAlgebra_2 ι B}
    (hc : c ∈ C.submoduleRank_4 j n m) : filterCard_2 c ∈ C.submoduleRank_4 j (n + 1) m := by
  rw [submoduleRankIff] at hc ⊢
  have h := unfoldExistsNeZeroOfSumNeZero ι B _ n (C.rankInProof j m) c
  exact ⟨h.1 hc.1, h.2 hc.2⟩

private def submoduleRank_3 (n : ℕ) (m : ℤ) :
    C.submoduleRank_4 0 n m →ₗ[B] C.submoduleRank_4 0 (n + 1) m :=
  (toFunMapAdd_48 _).restrict fun _ hc => C.submoduleRankMembership hc

private def mapQSubmoduleRank (n : ℕ) (m : ℤ) : C.SubmoduleRankCarrier n m →ₗ[B] C.SubmoduleRankCarrier (n + 1) m :=
  (C.submoduleSubmoduleRank n m).mapQ (C.submoduleSubmoduleRank (n + 1) m) (C.submoduleRank_3 n m) fun x hx => by
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨filterCard_2 e, C.submoduleRankMembership he, ?_⟩)
    rw [rankIdentity_20, (matrixMulVecSum ι B C 0).1, ← rankIdentity_20, hce]
    rfl

variable {C}

private lemma cMemSubmoduleRank {m : ℤ} (h₀ : C.RankFilterCardCondition 0 0 m)
    {c : Finset ι → Fin (C.rank 0) → addMonoidAlgebra_2 ι B} (hc : c ∈ C.submoduleRank_4 0 0 m)
    {e : Finset ι → Fin (C.rank 1) → addMonoidAlgebra_2 ι B} (he : CardEqCardRenamingZIdentityVertex 1 e)
    (hce : filterCard_2 c = C.rankInProof_2 0 e) : c ∈ (C.submoduleRank_4 1 0 m).map C.rankInProof_5 := by
  rw [submoduleRankIff] at hc
  obtain ⟨b, f, -, -, hf, hfh, hMapQApply⟩ := h₀ c e hc.1 hc.2 he hce
  refine Submodule.mem_map.2 ⟨f, submoduleRankIff.2 ⟨hf, hfh⟩, funext fun J => ?_⟩
  rcases eq_or_ne J ∅ with rfl | hJImpl
  · rw [hMapQApply]
    simp [filterCard_2, rankIdentity_20]
  · have hJ' : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hJImpl)
    rw [rankIdentity_20, valueEqZero_1138 hc.1 hJ']
    simp [rankInProof_2, valueEqZero_1138 hf hJ']

private lemma injectiveInProof_159 {m : ℤ} (h₀ : C.RankFilterCardCondition 0 0 m) :
    Function.Injective (C.mapQSubmoduleRank 0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, mapQSubmoduleRank, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2
    (cMemSubmoduleRank h₀ hc (submoduleRankIff.1 he).1 hce.symm)

private lemma linearMapIdentity_54 {m : ℤ} (hex : ∀ n ≤ Fintype.card ι, C.RankFilterCardCondition 0 n m)
    (p : ℕ) : LinearMap.range (C.mapQSubmoduleRank p m) = LinearMap.ker (C.mapQSubmoduleRank (p + 1) m) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, mapQSubmoduleRank, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : C.submoduleRank_3 (p + 1) m (C.submoduleRank_3 p m ⟨c, hc⟩) = 0 :=
      Subtype.ext (smulSumSmulSmul ι _ c)
    rw [h]
    exact zero_mem _
  · intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, mapQSubmoduleRank, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    have hc' := submoduleRankIff.1 hc
    by_cases hp : p + 1 ≤ Fintype.card ι
    · obtain ⟨b, f, hb, tendstoInProof_16, hf, hfh, hMapQApply⟩ :=
        hex (p + 1) hp c e hc'.1 hc'.2 (submoduleRankIff.1 he).1 hce.symm
      refine ⟨Submodule.Quotient.mk ⟨b, submoduleRankIff.2 ⟨hb, tendstoInProof_16⟩⟩, ?_⟩
      rw [mapQSubmoduleRank, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Submodule.mem_comap.2 (Submodule.mem_map.2
        ⟨-f, neg_mem (submoduleRankIff.2 ⟨hf, hfh⟩), ?_⟩)
      change C.rankInProof_5 (-f) = filterCard_2 b - c
      rw [map_neg, rankIdentity_20, hMapQApply]
      abel
    · obtain rfl : c = 0 := cEqZero_20 hc'.1 (by omega)
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact zero_mem _


variable (C) in
private def iteratedPreimageSubmoduleRank (m : ℤ) : C.iteratedPreimage 0 m →ₗ[B] C.submoduleRank_4 0 0 m :=
  (LinearMap.single B (fun _ : Finset ι => Fin (C.rank 0) → addMonoidAlgebra_2 ι B) ∅ ∘ₗ
    mvPolynomialInProof_746 _ ∘ₗ (C.iteratedPreimage 0 m).subtype).codRestrict _ fun v => by
    refine submoduleRankIff.2 ⟨⟨fun J hJImpl => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;>
      rcases eq_or_ne J ∅ with rfl | hJ'
    · rfl
    · simp [hJ'] at hJImpl
    · simpa [mvPolynomialIdentity_487] using aIdentity_60 ∅ (v.1 l)
    · simpa [hJ'] using arithmeticAbelianHeights_199 J
    · simpa [mvPolynomialIdentity_487, RankTwistDiffVertexData.rankInProof] using
        (homogeneousSubmoduleIff _ _).2 (Submodule.mem_pi.1 v.2 l (Set.mem_univ _))
    · simpa [hJ'] using arithmeticAbelianHeights_192 _

private lemma singleIdentity_150 {m : ℤ} (v : C.iteratedPreimage 0 m) :
    (C.iteratedPreimageSubmoduleRank m v : Finset ι → Fin (C.rank 0) → addMonoidAlgebra_2 ι B) =
      Pi.single ∅ fun l => mvPolynomialInProof_123 ι B (v.1 l) :=
  rfl

variable (C) in
private def iteratedPreimage_8 (m : ℤ) : C.iteratedPreimage 0 m →ₗ[B] C.SubmoduleRankCarrier 0 m :=
  (C.submoduleSubmoduleRank 0 m).mkQ ∘ₗ C.iteratedPreimageSubmoduleRank m

private lemma surjectiveIteratedPreimage_2 {m : ℤ} :
    Function.Surjective (C.iteratedPreimage_8 m) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc' := submoduleRankIff.1 hc
  choose p hp using fun l => fIdentity_18 (hc'.1.renamingZIdentity ∅ l)
  have hvImpl : p ∈ C.iteratedPreimage 0 m := Submodule.mem_pi.2 fun l _ =>
    (homogeneousSubmoduleIff _ _).1 (by rw [hp]; exact hc'.2 ∅ l)
  refine ⟨⟨p, hvImpl⟩, ?_⟩
  change (C.submoduleSubmoduleRank 0 m).mkQ (C.iteratedPreimageSubmoduleRank m ⟨p, hvImpl⟩) = _
  congr 1
  apply Subtype.ext
  funext J
  rw [singleIdentity_150]
  rcases eq_or_ne J ∅ with rfl | hJImpl
  · rw [Pi.single_eq_same]
    exact funext hp
  · rw [Pi.single_eq_of_ne hJImpl]
    exact (valueEqZero_1138 hc'.1
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hJImpl))).symm

private lemma linearMapIdentity_46 {m : ℤ} (h₀ : C.RankFilterCardCondition 0 0 m) :
    LinearMap.ker (C.iteratedPreimage_8 m) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.iteratedPreimage 0 m).subtype := by
  ext v
  rw [LinearMap.mem_ker, iteratedPreimage_8, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, submoduleSubmoduleRank, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := Submodule.mem_map.1 h
    have hf' := submoduleRankIff.1 hf
    choose u hu using fun l => fIdentity_18 (hf'.1.renamingZIdentity ∅ l)
    have hfu : f ∅ = fun l => mvPolynomialInProof_123 ι B (u l) := funext fun l => (hu l).symm
    refine ⟨u, funext fun k => injectiveInProof_87 ?_⟩
    have := congrFun (congrFun hfv ∅) k
    rw [singleIdentity_150, Pi.single_eq_same, rankIdentity_20, rankInProof_2, hfu] at this
    rw [← this]
    simp [RingHom.map_mulVec, Function.comp_def]
  · rintro ⟨u, hu⟩
    refine cMemSubmoduleRank h₀ (C.iteratedPreimageSubmoduleRank m v).2
      (e := fun J => if J.card = 1 then fun l => mvPolynomialInProof_123 ι B (u l) else 0)
      ⟨fun J hJImpl => ?_, fun J l => ?_⟩ ?_
    · by_contra h
      simp [h] at hJImpl
    · split_ifs
      · exact aIdentity_60 J (u l)
      · exact arithmeticAbelianHeights_199 J
    · funext J
      rw [singleIdentity_150, singleEqCard, rankInProof_2]
      split_ifs
      · funext k
        rw [← hu]
        simp [RingHom.map_mulVec, Function.comp_def]
      · simp

private def submoduleIdentity_200 {m : ℤ} (h₀ : C.RankFilterCardCondition 0 0 m) : C.submoduleIdentity m ≃ₗ[B] C.SubmoduleRankCarrier 0 m :=
  (Submodule.quotEquivOfEq _ _ (linearMapIdentity_46 h₀).symm).trans
    ((C.iteratedPreimage_8 m).quotKerEquivOfSurjective surjectiveIteratedPreimage_2)

end RankTwistDiffVertexData

theorem hflatHcharts : ArithmeticAbelianHeightsCondition_350 := by
  intro hflatImpl ι B _ _ _ _ C m hex hcharts
  have h₀ := hex 0 (Nat.zero_le _)
  have : Module.Flat B (C.SubmoduleRankCarrier 0 m) :=
    hflatImpl B (fun p => C.SubmoduleRankCarrier p m) (fun p => C.mapQSubmoduleRank p m) (Fintype.card ι)
      (injectiveInProof_159 h₀) (linearMapIdentity_54 hex)
      (fun _ hp => subsingletonInProof_2 hp) (fun _ hp => flatInProof_10 hcharts hp)
  exact Module.Flat.of_linearEquiv (submoduleIdentity_200 h₀)

end Arithmetic.AbelianHeights.UniformCechExactness


