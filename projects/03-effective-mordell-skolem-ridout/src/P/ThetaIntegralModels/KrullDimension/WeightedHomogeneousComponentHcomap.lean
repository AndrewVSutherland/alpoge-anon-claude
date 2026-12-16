module
public import P.ThetaIntegralModels.KrullDimension.WeightedHomogeneousComponentEqZeroWeightedHomogeneousComponent
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g : ℕ}

abbrev algebraMapExp (M : ℕ) (a : CharZeroDerivationRankGermData g M) : FractionRingSubalgebraOpensCarrier g :=
  algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_5 M a)

structure GenRootAlgebraMapWeightedData (g M : ℕ) where
  η : Type
  [hSubringIdentity_5 : Fintype η]
  [hPowBoundIdentity : DecidableEq η]
  wt : η → ℕ
  gen : η → FractionRingSubalgebraOpensCarrier g
  root : η
  generalPosition : gen root = algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M)
  hRootEqZero : wt root = 0
  genInProof_5 : ∀ y, SubalgebraOpensAlgebraMapCondition (wt y) (gen y)
  hGenMembership : ∀ y, gen y ∈ subfieldInProof_29 g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) (gen y) = 0
  hAdjoinBound : subalgebraInProof_38 g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (algebraMapExp M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (algebraMapExp M) gen)))

attribute [instance] GenRootAlgebraMapWeightedData.hSubringIdentity_5 GenRootAlgebraMapWeightedData.hPowBoundIdentity

namespace GenRootAlgebraMapWeightedData

variable {M : ℕ} (P : GenRootAlgebraMapWeightedData g M)

abbrev CardCarrier : Type := CharZeroDerivationRankGermData g M ⊕ P.η

def cardCarrier : P.CardCarrier → FractionRingSubalgebraOpensCarrier g := Sum.elim (algebraMapExp M) P.gen

def expBound : P.CardCarrier → ℕ := Sum.elim (fun _ => 1) P.wt

def idealIdentity_3 : Ideal (MvPolynomial P.CardCarrier ℤ) :=
  RingHom.ker (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g)

def ring : Subalgebra ℚ (FractionRingSubalgebraOpensCarrier g) := Algebra.adjoin ℚ (Set.range P.cardCarrier)

end GenRootAlgebraMapWeightedData



private theorem subalgebraOpens_52 : MatrixOpensCondition 0 (1 : subalgebraOpens g) := by
  simpa using algebraMapSubalgebraOpens_2 (g := g) 1

private theorem succPowSucc_21 {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) (n : ℕ) :
    MatrixOpensCondition (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using subalgebraOpens_52 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem finsuppWeight_31 {σ : Type*} {w : σ → ℕ} {v : σ → subalgebraOpens g}
    (hvImpl : ∀ s, MatrixOpensCondition (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    MatrixOpensCondition (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : MatrixOpensCondition (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using subalgebraOpens_52 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (succPowSucc_21 (hvImpl a) (u a)).mul ih
  have h' := (algebraMapSubalgebraOpens_2 (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (subalgebraOpens g)] at h'

private theorem aevalInProof_48 {σ : Type*} {w : σ → ℕ} {v : σ → subalgebraOpens g}
    (hvImpl : ∀ s, MatrixOpensCondition (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : MatrixOpensCondition m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (MatrixOpensCondition m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact finsuppWeight_31 hvImpl u _

private theorem supportEqP_2 {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra mulIdentity_8
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => mulIdentity_8 ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aevalEqZero_58 {σ : Type*} {w : σ → ℕ}
    {v : σ → subalgebraOpens g} (hvImpl : ∀ s, MatrixOpensCondition (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, supportEqP_2, hP]
    exact MatrixOpensCondition.valueEqZero_56
      (fun k _ => aevalInProof_48 hvImpl (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem weightedHomogeneousComponentInProof_7 {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
    (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w (w i + n) (X i * p) = X i * weightedHomogeneousComponent w n p := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hw := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hi)
    simp only [hi, ite_true]
    have h : (Finsupp.weight w m = w i + n) ↔ (Finsupp.weight w (m - Finsupp.single i 1) = n) := by
      omega
    simp only [h]
  · simp only [hi, ite_false, ite_self]

private theorem weightedHomogeneousComponentEq_7 {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have finrankInProof_23 : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c finrankInProof_23)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem coeffEqMvPolynomial_5 {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem polynomialMvPolynomial_61 {M : ℕ} {x : FractionRingSubalgebraOpensCarrier g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M)) ((n : FractionRingSubalgebraOpensCarrier g) * x) = 0 := by
  classical
  set adjoinRange_35 := Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp (g := g) M)
  have hφ : ∀ w : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ,
      φ w = aeval (algebraMapExp M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, hpmImpl, hp⟩ := hx
  have hcoefImpl : ∀ i, ∃ r : MvPolynomial (CharZeroDerivationRankGermData g M) ℚ,
      aeval (algebraMapExp M) r = ((p.coeff i : adjoinRange_35) : FractionRingSubalgebraOpensCarrier g) := fun i => by
    simpa [adjoinRange_35, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using hcoefImpl
  choose Ni hNi existsEqNegOfNatSmul hzi using fun i => coeffEqMvPolynomial_5 (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, Ni i
  have hN : 0 < N := Finset.prod_pos fun i _ => hNi i
  set pB := p.map (algebraMap adjoinRange_35 (FractionRingSubalgebraOpensCarrier g))
  have hpB : pB.Monic := hpmImpl.map _
  have hNatDegreeIdentity_38 : pB.natDegree = p.natDegree := hpmImpl.natDegree_map _
  have oneLeExpExp : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : FractionRingSubalgebraOpensCarrier g)
  have hEvalIdentity_41 : q'.eval₂ (RingHom.id _) ((N : FractionRingSubalgebraOpensCarrier g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : FractionRingSubalgebraOpensCarrier g)) oneLeExpExp
  have hPolynomialIdentity_10 : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hpB
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, hNatDegreeIdentity_38]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : Ni i ∣ N := Finset.dvd_prod_of_mem Ni (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * existsEqNegOfNatSmul i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : adjoinRange_35) : FractionRingSubalgebraOpensCarrier g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← hNatDegreeIdentity_38]
      exact hpB.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, hResidueEqMinpoly, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hPolynomialIdentity_10
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← hEvalIdentity_41, ← hResidueEqMinpoly, Polynomial.eval₂_map, RingHom.id_comp]

private theorem adjoinRange_13 {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M)) ≤ subalgebraInProof_38 g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨expInProof_5 M a, expMembership_3 M a, rfl⟩)

private theorem algebraMapAdjoin_3 {M : ℕ} {r : subalgebraOpens g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))) :
    algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) r ∈ Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem submoduleAdjoin {M : ℕ} {s : Finset (subalgebraOpens g)}
    (hs : (subalgebraSubalgebraOpens g M : Set (subalgebraOpens g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))) (s : Set (subalgebraOpens g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) (FractionRingSubalgebraOpensCarrier g))
    (hN : ∀ F ∈ s, algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F ∈ N) {y : FractionRingSubalgebraOpensCarrier g}
    (hy : y ∈ subalgebraInProof_38 g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, algebraMapAdjoin_3 a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem isIntegralAdjoin_24 {M : ℕ} (hfin : SubalgebraOpensSubmoduleCondition g M) {x : FractionRingSubalgebraOpensCarrier g}
    (hx : x ∈ subalgebraInProof_38 g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set adjoinRange_35 := Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  set N : Submodule adjoinRange_35 (FractionRingSubalgebraOpensCarrier g) := Submodule.span adjoinRange_35 (f '' (s : Set (subalgebraOpens g)))
  have hsub₁ : ∀ y ∈ subalgebraInProof_38 g M, y ∈ N := fun y hy =>
    submoduleAdjoin hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have hTotalDegreeEqBy_3 : ∀ y ∈ N, y ∈ subalgebraInProof_38 g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoinRange_13 a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (hTotalDegreeEqBy_3 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem isIntegralAdjoin_60 {M : ℕ} (hfin : SubalgebraOpensSubmoduleCondition g M) {R : Type*}
    [CommRing R] (f : R →+* FractionRingSubalgebraOpensCarrier g) (hf : ∀ r, f r ∈ subalgebraInProof_38 g M) {x : FractionRingSubalgebraOpensCarrier g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) x := by
  set adjoinRange_35 := Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))
  set C := integralClosure adjoinRange_35 (FractionRingSubalgebraOpensCarrier g)
  have hC : ∀ r, f r ∈ C := fun r => isIntegralAdjoin_24 hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, hpmImpl, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', hpmImpl.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem ringHomCongrFunEq_3 {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem isIntegrallyClosedNeAlgebraMap (hN : SubringCarrier.IdealMvPolynomialCondition_33) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → subalgebraOpens g} (hvImpl : ∀ s, MatrixOpensCondition (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → FractionRingSubalgebraOpensCarrier g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (v s)) Y))) ∧
      (∀ y, SubalgebraOpensAlgebraMapCondition (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (aeval v P) /
          algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] subalgebraOpens g := aeval v with mvPolynomialSubalgebraOpens
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with idealMvPolynomial_74
  have hWeightedHomogeneousComponent : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (aevalEqZero_58 hvImpl (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, hJImpl, hcomap, hHcomapHclosed, hint, hValuationIdentity, hclosed⟩ := hN σ w 𝔭 hWeightedHomogeneousComponent hhom
  choose P Q hQ hPQ using hValuationIdentity
  let ιR : subalgebraOpens g →+* FractionRingSubalgebraOpensCarrier g := algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  have hInjectiveEqIsFractionRing_2 : Function.Injective ιR := IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  let mvPolynomialInProof_1049 : MvPolynomial σ ℚ ⧸ 𝔭 →+* FractionRingSubalgebraOpensCarrier g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have matrixInProof_956 : Function.Injective mvPolynomialInProof_1049 := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR hInjectiveEqIsFractionRing_2).mp (RingHom.mem_ker.mp ha))
  let existsSingle_2 := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let existsSingle := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let existsSingleIsFractionRing_2 : existsSingle_2 →+* FractionRingSubalgebraOpensCarrier g := IsFractionRing.lift matrixInProof_956
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let mvPolynomialInProof_1032 : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have hInjectiveEqIdeal : Function.Injective mvPolynomialInProof_1032 := Ideal.quotientMap_injective' hcomap.le
  let mvPolynomialInProof_56 : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* existsSingle := algebraMap _ existsSingle
  have hMvPolynomialLeMax : Function.Injective mvPolynomialInProof_56 := IsFractionRing.injective _ _
  let existsSingleIsFractionRing : existsSingle_2 →+* existsSingle := IsFractionRing.lift (g := mvPolynomialInProof_56.comp mvPolynomialInProof_1032) (hMvPolynomialLeMax.comp hInjectiveEqIdeal)
  let mvPolynomialCodRestrict : MvPolynomial σ ℚ ⧸ 𝔭 →+* existsSingle_2 := algebraMap _ existsSingle_2
  let W : σ ⊕ η → existsSingle_2 := Sum.elim (fun s => mvPolynomialCodRestrict (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => mvPolynomialCodRestrict (Ideal.Quotient.mk 𝔭 (P y)) / mvPolynomialCodRestrict (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* existsSingle_2 := eval₂Hom (mvPolynomialCodRestrict.comp (algebraMap ℚ _)) W
  have hQne : ∀ y, mvPolynomialInProof_56 (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff mvPolynomialInProof_56 hMvPolynomialLeMax).mp h))
  have hAlgebraMapEqIsLocalization_2 : existsSingleIsFractionRing.comp ψ = mvPolynomialInProof_56.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => ringHomCongrFunEq_3 _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, existsSingleIsFractionRing, mvPolynomialCodRestrict, IsFractionRing.lift_algebraMap, mvPolynomialInProof_1032, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, existsSingleIsFractionRing, mvPolynomialCodRestrict,
        IsFractionRing.lift_algebraMap, mvPolynomialInProof_1032, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (hQne y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have hAlgebraMapEqBy_7 : ∀ G ∈ J, ψ G = 0 := fun G hG => existsSingleIsFractionRing.injective (by
    rw [map_zero, ← RingHom.comp_apply, hAlgebraMapEqIsLocalization_2, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* existsSingle_2 := Ideal.Quotient.lift J ψ hAlgebraMapEqBy_7
  have hInjectiveEqBy_44 : Function.Injective ψ' := by
    have h : existsSingleIsFractionRing.comp ψ' = mvPolynomialInProof_56 := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun hAlgebraMapEqIsLocalization_2 G)
    exact Function.Injective.of_comp (f := existsSingleIsFractionRing) (by rw [← RingHom.coe_comp, h]; exact hMvPolynomialLeMax)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* FractionRingSubalgebraOpensCarrier g := existsSingleIsFractionRing_2.comp ψ'
  have hInjectiveEqBas : Function.Injective Φ := existsSingleIsFractionRing_2.injective.comp hInjectiveEqBy_44
  let V : σ ⊕ η → FractionRingSubalgebraOpensCarrier g := fun i => existsSingleIsFractionRing_2 (W i)
  have hIdealEqAeval_3 : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : existsSingleIsFractionRing_2.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => ringHomCongrFunEq_3 _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have hVJ : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← hIdealEqAeval_3, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, existsSingleIsFractionRing_2, mvPolynomialCodRestrict, IsFractionRing.lift_algebraMap, mvPolynomialInProof_1049, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, existsSingleIsFractionRing_2, mvPolynomialCodRestrict, map_div₀, IsFractionRing.lift_algebraMap, mvPolynomialInProof_1049, ιR]
  have hAevalIdentity_204 : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (hIdealEqAeval_3 G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (hIdealEqAeval_3 G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom hInjectiveEqBas).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← supportEqP_2 w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := hHcomapHclosed _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      weightedHomogeneousComponentInProof_7, weightedHomogeneousComponentEq_7,
      weightedHomogeneousComponentEq_7] at hcomp
    have h0 := hVJ _ hcomp
    rw [map_sub, map_mul, aeval_X, hAevalIdentity_204, hAevalIdentity_204, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      aevalInProof_48 hvImpl (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      aevalInProof_48 hvImpl (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := hVJ _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] FractionRingSubalgebraOpensCarrier g) :
        MvPolynomial (σ ⊕ η) ℚ →+* FractionRingSubalgebraOpensCarrier g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using hAevalIdentity_204 R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem xMemS_4 {S : Subalgebra ℚ (FractionRingSubalgebraOpensCarrier g)} {x : FractionRingSubalgebraOpensCarrier g} {n : ℕ}
    (hn : 0 < n) (h : (n : FractionRingSubalgebraOpensCarrier g) * x ∈ S) : x ∈ S := by
  have hn' : (n : FractionRingSubalgebraOpensCarrier g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem monicEqZero_13 (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M))
        (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [expInProof_7]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [expInProof_7, ← map_pow, h]

theorem rangeMemCoe (hN : SubringCarrier.IdealMvPolynomialCondition_33) {M : ℕ} (hfin : SubalgebraOpensSubmoduleCondition g M)
    (hgr : SubalgebraOpensRangeCondition g M) : Nonempty (GenRootAlgebraMapWeightedData g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have hIsIntegralEqBy_6 : ∀ f : s, ∃ (D : ℕ) (G : ℕ → subalgebraOpens g),
      (∀ d, G d ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d (G d)) ∧ (f : subalgebraOpens g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using hIsIntegralEqBy_6
  set ιR : subalgebraOpens g →+* FractionRingSubalgebraOpensCarrier g := algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  let v : CharZeroDerivationRankGermData g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → subalgebraOpens g :=
    Sum.elim (expInProof_5 M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (subalgebraOpens g) (expInProof_7 M))
  let w : CharZeroDerivationRankGermData g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have hvImpl : ∀ i, MatrixOpensCondition (w i) (v i) := by
    rintro (a | p | _)
    exacts [expInProof_23 M a, (hG p.1 p.2).2, algebraMapSubalgebraOpens_2 _]
  have aevalPderiv_4 : ∀ i, v i ∈ subalgebraSubalgebraOpens g M := by
    rintro (a | p | _)
    exacts [expMembership_3 M a, (hG p.1 p.2).1, algebraMapMembership_5 M]
  have hAevalIdentity_123 : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ subalgebraSubalgebraOpens g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr aevalPderiv_4)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ subalgebraSubalgebraOpens g M, ιR F ∈ subalgebraInProof_38 g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', existsCongr, maxAbsoluteValue, Y, hclosed, hExistsCongrHclosed, hExistsCongrHclosed_2, hAlgebraMapEqBy_12⟩ := isIntegrallyClosedNeAlgebraMap hN hvImpl
  choose oneLeMulOfOneLeOfOneLe_2 weightedHomogeneousComponentInProof_9 weightedHomogeneousComponentInProof_10 using fun p : Σ f : s, Fin (D f) =>
    polynomialMvPolynomial_61 (isIntegralAdjoin_24 hfin (hsub _ (hG p.1 p.2).1))
  choose oneLeMulOfOneLeOfOneLe hValueNonneg_106 weightedHomogeneousComponentInProof_12 using fun y => polynomialMvPolynomial_61
    (isIntegralAdjoin_60 hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (hAevalIdentity_123 r)) (hAlgebraMapEqBy_12 y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → FractionRingSubalgebraOpensCarrier g :=
    Sum.elim (Sum.elim (fun p => (oneLeMulOfOneLeOfOneLe_2 p : FractionRingSubalgebraOpensCarrier g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M)) fun y => (oneLeMulOfOneLeOfOneLe y : FractionRingSubalgebraOpensCarrier g) * Y y
  have oneLeExpExp : algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M) = ιR (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) :=
    IsScalarTower.algebraMap_apply ℂ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) _
  have hAdjoinIdentity_5 : Algebra.adjoin ℚ (Set.range (Sum.elim (algebraMapExp M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), oneLeExpExp.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact xMemS_4 (weightedHomogeneousComponentInProof_9 p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), oneLeExpExp⟩
      · exact xMemS_4 (hValueNonneg_106 y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    hSubringIdentity_5 := inferInstance
    hPowBoundIdentity := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) maxAbsoluteValue
    gen := gen
    root := Sum.inl (Sum.inr ())
    generalPosition := rfl
    hRootEqZero := rfl
    genInProof_5 := ?_
    hGenMembership := ?_
    integral := ?_
    hAdjoinBound := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (algebraMapSubalgebraOpens_3 (hG p.1 p.2).2).subalgebraOpens_17 (oneLeMulOfOneLeOfOneLe_2 p : ℤ)
      rwa [Int.cast_natCast] at h
    · show SubalgebraOpensAlgebraMapCondition 0 (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M))
      rw [oneLeExpExp]
      exact algebraMapSubalgebraOpens_3 (algebraMapSubalgebraOpens_2 _)
    · have h := (hExistsCongrHclosed y).subalgebraOpens_17 (oneLeMulOfOneLeOfOneLe y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (subalgebraSubsetSubfield g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M) ∈ subfieldInProof_29 g M
      rw [oneLeExpExp]
      exact subalgebraSubsetSubfield g M (hsub _ (algebraMapMembership_5 M))
    · obtain ⟨P, Q, -, hPQ⟩ := hExistsCongrHclosed_2 y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (subalgebraSubsetSubfield g M (hsub _ (hAevalIdentity_123 P)))
        (subalgebraSubsetSubfield g M (hsub _ (hAevalIdentity_123 Q)))
  · rintro ((p | _) | y)
    exacts [weightedHomogeneousComponentInProof_10 p, monicEqZero_13 M, weightedHomogeneousComponentInProof_12 y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (algebraMapExp M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (algebraMapExp (g := g) M))) (FractionRingSubalgebraOpensCarrier g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (algebraMapExp M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine submoduleAdjoin hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : subalgebraOpens g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => xMemS_4 (weightedHomogeneousComponentInProof_9 ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [hAdjoinIdentity_5]
    exact hclosed

end Arithmetic.AbelianHeights
