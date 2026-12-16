module
public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionMvPolynomial
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Support

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.CardConditionCondition.HidentIsIntegerTheory

open MvPolynomial Arithmetic.V.EffectiveForm Fintype Arithmetic.EffectiveAlgebra.CoeffIsAdmissibleCondition Matrix

variable {N m : ℕ}

def equations {κ : Type} (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N) :
    κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)
  | .inl j => map C (f j)
  | .inr i => X (b i) - C (X i)

def matrixCard {ν : Type} (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ) :
    Matrix (piFinsetRange (Fin N) E) ((ν × piFinsetRange (Fin N) D) ⊕ Unit) (MvPolynomial (Fin m) ℤ) :=
  fun e q => match q with
    | .inl q => (monomial (q.2 : Fin N →₀ ℕ) 1 * F q.1).coeff e
    | .inr _ => if (e : Fin N →₀ ℕ) = 0 then -1 else 0

theorem monomialIdentity_46 {R : Type} [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R) (s e : Fin N →₀ ℕ)
    (a : R) (F : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) :
    (monomial s a * map φ F).coeff e = a * φ ((monomial s 1 * F).coeff e) := by
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> simp [coeff_map]

theorem matrixCardEqAevalIdentity {ν R : Type} [Fintype ν] [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R)
    (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ)
    (v : (ν × piFinsetRange (Fin N) D) ⊕ Unit → R) (e : piFinsetRange (Fin N) E) :
    ((matrixCard F D E).map φ *ᵥ v) e = (∑ j, aevalIdentity_20 D (fun q => v (.inl q)) j * map φ (F j)).coeff e -
      if (e : Fin N →₀ ℕ) = 0 then v (.inr ()) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, matrixCard, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, aevalIdentity_20, Finset.sum_mul, coeff_sum, monomialIdentity_46]
  split_ifs <;> simp [mul_comm, sub_eq_add_neg]

theorem coeffEqZero_10 {R : Type} [CommRing R] {p q : MvPolynomial (Fin N) R} {D g : ℕ}
    (hp : ∀ s ∈ p.support, s ∈ piFinsetRange (Fin N) D) (hq : q.totalDegree ≤ g) {e : Fin N →₀ ℕ}
    (he : e ∉ piFinsetRange (Fin N) (D + g)) : (p * q).coeff e = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra h
  apply he
  have h1 := hp _ (mem_support_iff.2 (left_ne_zero_of_mul h))
  have h2 := sMembership_29 hq (mem_support_iff.2 (right_ne_zero_of_mul h))
  rw [iffMemMapEquivMemPiFinset] at h1 h2 ⊢
  intro i
  have hx' : x.1 + x.2 = e := by simpa using hx
  rw [← hx', Finsupp.add_apply]
  exact Nat.add_le_add (h1 i) (h2 i)

theorem sMembership_36 {R ν : Type} [CommRing R] {D : ℕ} (c : ν × piFinsetRange (Fin N) D → R) (j : ν) :
    ∀ s ∈ (aevalIdentity_20 D c j).support, s ∈ piFinsetRange (Fin N) D := by
  intro s hs
  by_contra h
  apply mem_support_iff.1 hs
  simp only [aevalIdentity_20, coeff_sum, coeff_monomial]
  exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.2 fun ht => absurd (ht ▸ t.2) h

theorem algebraMapLeTotalDegree {R S σ : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

def mvPolynomialFractionRing : MvPolynomial (Fin m) ℤ →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
  (algebraMap (MvPolynomial (Fin m) ℚ) _).comp (map (Int.castRingHom ℚ))

theorem mvPolynomialMemIdeal {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N}
    {r : MvPolynomial (Fin m) ℚ} (hr0 : r ≠ 0) (hr : rename b r ∈ EffectiveAlgebra.idealMvPolynomial_13 ℚ f) :
    (1 : MvPolynomial (Fin N) (FractionRing (MvPolynomial (Fin m) ℚ))) ∈ Ideal.span (Set.range fun j =>
      map (mvPolynomialFractionRing (m := m)) (equations f b j)) := by
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set τ : Fin m → k := fun i => algebraMap (MvPolynomial (Fin m) ℚ) k (X i) with hτ
  set J := Ideal.span (Set.range fun j => map (mvPolynomialFractionRing (m := m)) (equations f b j))
  have hinr : ∀ i, X (b i) - C (τ i) ∈ J := fun i =>
    Ideal.subset_span ⟨.inr i, by simp [equations, mvPolynomialFractionRing, τ] <;> rfl⟩
  have hind : ∀ p : MvPolynomial (Fin m) k, rename b p - C (aeval τ p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact J.add_mem hp hq
    | mul_X p i hp =>
      have : rename b (p * X i) - C (aeval τ (p * X i)) =
          (rename b p - C (aeval τ p)) * X (b i) + C (aeval τ p) * (X (b i) - C (τ i)) := by
        simp only [map_mul, rename_X, aeval_X]; ring
      rw [this]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hinr i))
  have loopInProof : map (algebraMap ℚ k) (rename b r) ∈ J := by
    have h1 := Ideal.mem_map_of_mem (map (algebraMap ℚ k) : MvPolynomial (Fin N) ℚ →+* _) hr
    rw [EffectiveAlgebra.idealMvPolynomial_13, Ideal.map_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨.inl j, ?_⟩
    show map mvPolynomialFractionRing (map C (f j)) = map (algebraMap ℚ k) (map (Int.castRingHom ℚ) (f j))
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    rw [RingHom.ext_int (mvPolynomialFractionRing.comp C) ((algebraMap ℚ k).comp (Int.castRingHom ℚ))]
  have hAevalEqAlgebraMap_5 : aeval τ r = algebraMap (MvPolynomial (Fin m) ℚ) k r := by
    have : (aeval τ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] k).toRingHom = algebraMap (MvPolynomial (Fin m) ℚ) k := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [eq_ratCast (algebraMap ℚ k), ← RingHom.comp_apply, eq_ratCast ((algebraMap _ k).comp C)]
      · simp [τ]
    exact DFunLike.congr_fun this r
  have hNeInProof : aeval τ r ≠ 0 := by
    rw [hAevalEqAlgebraMap_5]; exact fun h => hr0 (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k (by rw [h, map_zero]))
  have hC : C (aeval τ r) ∈ J := by
    have h2 := hind (map (algebraMap ℚ k) r)
    rw [aeval_map_algebraMap, ← map_rename] at h2
    have := J.sub_mem loopInProof h2
    rwa [sub_sub_cancel] at this
  have : (1 : MvPolynomial (Fin N) k) = C (aeval τ r)⁻¹ * C (aeval τ r) := by
    rw [← map_mul, inv_mul_cancel₀ hNeInProof, map_one]
  rw [this]
  exact J.mul_mem_left _ hC

theorem boundedDegree_95 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem equationsLeG {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g : ℕ}
    (hg : m ≤ g) (hf : ∀ j, Bounded g (f j)) (j : κ ⊕ Fin m) : (equations f b j).totalDegree ≤ g := by
  rcases j with j | i
  · exact (algebraMapLeTotalDegree _ _).trans (hf j).1
  · have h1 : (X (b i) - C (X i) : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have : 1 ≤ g := by have := i.2; omega
    exact h1.trans this

theorem boundedDegreeMatrixCard {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g D E : ℕ}
    (hf : ∀ j, Bounded g (f j)) (e : piFinsetRange (Fin N) E) (q : ((κ ⊕ Fin m) × piFinsetRange (Fin N) D) ⊕ Unit) :
    Bounded (g + 2) (matrixCard (equations f b) D E e q) := by
  have L := boundedDegree_2 (Fin m) (Fin m)
  have hC : ∀ (a : ℤ), a.natAbs ≤ 2 ^ g → Bounded (g + 2) (C a : MvPolynomial (Fin m) ℤ) := fun a ha =>
    boundedDegree_95 (by omega) ((L g g 0 0).2.2.2.1 a ha)
  have h0 : Bounded (g + 2) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 2) 0 0 0).2.1
  rcases q with ⟨j | i, s⟩ | _
  · simp only [matrixCard, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_map]
      exact hC _ (coeffLeSupport (hf j) _)
    · exact h0
  · simp only [matrixCard, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_sub, coeff_X', coeff_C]
      have hX : Bounded (g + 1) (X i : MvPolynomial (Fin m) ℤ) := boundedDegree_95 (by omega) ((L 1 1 0 0).2.2.1 i)
      have h1 : Bounded (g + 1) (1 : MvPolynomial (Fin m) ℤ) := by
        have := (L (g + 1) (g + 1) 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using this
      have h0Impl : Bounded (g + 1) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 1) 0 0 0).2.1
      have hA : Bounded (g + 1) (if Finsupp.single (b i) 1 = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (1 : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      have hB : Bounded (g + 1) (if (0 : Fin N →₀ ℕ) = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (X i : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      rw [sub_eq_add_neg]
      exact (L (g + 1) (g + 1) _ _).2.2.2.2.2.1 hA ((L (g + 1) (g + 1) _ 0).2.2.2.2.1 hB)
    · exact h0
  · simp only [matrixCard]
    split_ifs
    · simpa using hC (-1) (by simp [Nat.one_le_two_pow])
    · exact h0

theorem powLeLog {G : ℕ → ℕ} (hG : ValuationCondition G) {g N m c : ℕ} (h : N + m + c ≤ g) :
    m + (G g + g + 1) ^ N + ((c + m) * (G g + 1) ^ N + 1) ≤ G^[7] g := by
  have h1 : G g ≤ G^[1] g := le_rfl
  have hg1 : g ≤ G^[1] g := hG.bLePow 1 g
  have h2 : G g + g ≤ G^[2] g := hG.add_memInProof h1 hg1
  have h3 : G g + g + 1 ≤ G^[3] g := (hG.valuationStrictBound_2 _).trans_le (hG.powBoundInProof_4 h2)
  have hN : N ≤ G^[3] g := (by omega : N ≤ g).trans (hG.bLePow 3 g)
  have h4 : (G g + g + 1) ^ N ≤ G^[4] g := hG.derivIdealSheafIterate_pow_le h3 hN
  have h4Impl : (G g + 1) ^ N ≤ G^[4] g := (Nat.pow_le_pow_left (by omega) N).trans h4
  have hc : c + m ≤ G^[4] g := (by omega : c + m ≤ g).trans (hG.bLePow 4 g)
  have h5 : (c + m) * (G g + 1) ^ N ≤ G^[5] g := hG.mulLeMax hc h4Impl
  have h6Impl : (c + m) * (G g + 1) ^ N + 1 ≤ G^[6] g := (hG.valuationStrictBound_2 _).trans_le (hG.powBoundInProof_4 h5)
  have h5' : m + (G g + g + 1) ^ N ≤ G^[6] g :=
    hG.up (hG.add_memInProof ((by omega : m ≤ g).trans (hG.bLePow 4 g)) h4) (by norm_num)
  exact hG.up (hG.add_memInProof h5' h6Impl) (by norm_num)

public theorem linHcard : ValuationConditionMvPolynomial := by
  intro G hG lin g N m κ _ f b hcard hf ⟨r, hr0, hr⟩
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set F := equations f b with hArgIdentity
  set fkImpl : κ ⊕ Fin m → MvPolynomial (Fin N) k := fun j => map (mvPolynomialFractionRing (m := m)) (F j) with hfkImpl
  have hNatDegreeIdentity_3 : ∀ j, (F j).totalDegree ≤ g := equationsLeG (by omega) hf
  have hMapRingHomEqNatDegree : ∀ j, (fkImpl j).totalDegree ≤ g := fun j => (algebraMapLeTotalDegree _ _).trans (hNatDegreeIdentity_3 j)
  obtain ⟨a, -, c, hc, hFinrankIntermediateField⟩ := lin.2.2.2.2.1 g k (Fin N) (κ ⊕ Fin m) fkImpl 1 1
    (by simp only [Fintype.card_fin, Fintype.card_sum]; omega) hMapRingHomEqNatDegree (by simp)
    ⟨0, by simpa using mvPolynomialMemIdeal hr0 hr⟩
  simp only [one_pow, mul_one, totalDegree_one, zero_add] at hc hFinrankIntermediateField
  set D := G g with hD
  obtain ⟨⟨Q, hQ⟩, hAevalEqHmono⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) (Finset.univ.biUnion fun j => (c j).support.image fun e => (c j).coeff e)
  have hint : ∀ j e, IsLocalization.IsInteger (MvPolynomial (Fin m) ℚ) (Q • (c j).coeff e) := by
    intro j e
    by_cases he : e ∈ (c j).support
    · exact hAevalEqHmono _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩)
    · rw [notMem_support_iff.1 he, smul_zero]; exact ⟨0, map_zero _⟩
  choose y hy using hint
  set c' : κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℚ) :=
    fun j => ∑ e ∈ (c j).support, monomial e (y j e) with hc'
  have hTotalDegreeEqBy_4 : ∀ j, (c' j).totalDegree ≤ D := by
    intro j
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    exact (le_totalDegree he).trans (hFinrankIntermediateField j)
  have hAlgebraMapIdentity_226 : ∀ j, map (algebraMap _ k) (c' j) = C (algebraMap _ k Q) * c j := by
    intro j
    conv_rhs => rw [← support_sum_monomial_coeff (c j)]
    simp only [hc', map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, hy, Algebra.smul_def]
  have iteratedDerivInProof_2 : ∀ j, map (algebraMap _ k) (map (EffectiveAlgebra.mvPolynomialInProof_39 ℚ) (F j)) = fkImpl j := by
    intro j
    simp only [hfkImpl, MvPolynomial.map_map]
    rfl
  have hident : ∑ j, c' j * map (EffectiveAlgebra.mvPolynomialInProof_39 ℚ) (F j) = C Q := by
    apply map_injective _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k)
    simp only [map_sum, map_mul, hAlgebraMapIdentity_226, iteratedDerivInProof_2, map_C, mul_assoc, ← Finset.mul_sum, ← hc, mul_one]
  set v : ((κ ⊕ Fin m) × piFinsetRange (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℚ :=
    fun q => match q with
      | .inl q => supportInProof D c' q
      | .inr _ => Q with hvImpl
  have hvl : aevalIdentity_20 D (fun q => v (.inl q)) = c' := aevalIdentityEqX hTotalDegreeEqBy_4
  have hkerImpl : (matrixCard F D (D + g)).map (EffectiveAlgebra.mvPolynomialInProof_39 ℚ) *ᵥ v = 0 := by
    funext e
    rw [matrixCardEqAevalIdentity, Pi.zero_apply, hvl, hident, coeff_C]
    split_ifs with h1 h2 h2
    · simp [hvImpl]
    · exact absurd h1.symm h2
    · exact absurd h2 (Ne.symm h1)
    · simp
  have finsuppSingle_53 : EffectiveAlgebra.MatrixDerivationCondition (G^[7] g) (matrixCard F D (D + g)) := by
    refine ⟨?_, fun e q => boundedDegree_95 ?_ (boundedDegreeMatrixCard hf e q)⟩
    · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, cardIdentity_63,
        Fintype.card_unit]
      exact powLeLog hG hcard
    · exact (hG.addBound_4 g).trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
  obtain ⟨M', B, hB, hAB, hLinearMapIdentity_5⟩ := lin.1 (G^[7] g) (Fin m) _ _ (matrixCard F D (D + g)) finsuppSingle_53
  obtain ⟨z, hz⟩ := hLinearMapIdentity_5 ℚ trivial (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit v hkerImpl
  have hAevalGtElim : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  obtain ⟨l, hl⟩ : ∃ l, B (.inr ()) l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h := congrFun hz (.inr ())
    simp [Matrix.mulVec, dotProduct, hcon, hvImpl] at h
    exact hAevalGtElim h.symm
  refine ⟨B (.inr ()) l, hl, boundedDegree_95 ?_ (hB.2 _ _), ?_⟩
  · rw [← Function.iterate_succ_apply' G 7 g]
    exact hG.powLeSize (by norm_num) le_rfl
  set w : ((κ ⊕ Fin m) × piFinsetRange (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℤ := fun q => B q l with hw
  have hMem_22 : ∀ e, (matrixCard F D (D + g) *ᵥ w) e = 0 := fun e => by
    have := congrFun (congrFun hAB e) l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hw] using this
  set P := ∑ j, aevalIdentity_20 D (fun q => w (.inl q)) j * F j with hPdef
  have hP : P = C (w (.inr ())) := by
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_C]
    by_cases he : e ∈ piFinsetRange (Fin N) (D + g)
    · have h1 := matrixCardEqAevalIdentity (RingHom.id _) F D (D + g) w ⟨e, he⟩
      simp only [RingHom.coe_id, Matrix.map_id, MvPolynomial.map_id] at h1
      rw [hMem_22] at h1
      have h2 := sub_eq_zero.1 h1.symm
      rw [← hPdef] at h2
      rw [h2]
      by_cases h0 : e = 0 <;> simp [h0, eq_comm]
    · have h0 : e ≠ 0 := fun h => he (h ▸ iffMemMapEquivMemPiFinset.2 fun i => Nat.zero_le _)
      rw [ite_eq_right_iff.2 fun h => absurd h.symm h0, hPdef, coeff_sum]
      exact Finset.sum_eq_zero fun j _ => coeffEqZero_10 (sMembership_36 _ j) (hNatDegreeIdentity_3 j) he
  let ψ : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ) →+* MvPolynomial (Fin N) ℤ :=
    eval₂Hom (rename b).toRingHom X
  have hMvPolynomialEqAlgebraMap : ∀ a, ψ (C a) = rename b a := fun a => eval₂Hom_C _ _ _
  have hAlgebraMapIdentity_51 : ∀ j, ψ (F (.inl j)) = f j := by
    intro j
    show eval₂ (rename b).toRingHom X (map C (f j)) = f j
    rw [eval₂_map, RingHom.ext_int ((rename b).toRingHom.comp C) C, eval₂_eta]
  have hRenameIdentity_3 : ∀ i, ψ (F (.inr i)) = 0 := by
    intro i
    show eval₂ (rename b).toRingHom X (X (b i) - C (X i)) = 0
    simp
  rw [← hMvPolynomialEqAlgebraMap, ← hP, hPdef, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [map_mul]
  rcases j with j | i
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, (hAlgebraMapIdentity_51 j).symm⟩)
  · rw [hRenameIdentity_3 i, mul_zero]; exact zero_mem _

end Arithmetic.AbelianHeights.ThetaNullHeight.CardConditionCondition.HidentIsIntegerTheory
