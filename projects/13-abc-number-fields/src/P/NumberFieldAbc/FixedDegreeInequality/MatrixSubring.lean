import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

namespace NumberFieldMatrixCondition_20

variable {F : Type} [Field F] [NumberField F]

theorem sumLeOne {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem oneBound_76 {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem oneBound_12 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem isIntegralInProof_22 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have hvImpl := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hvImpl
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast hvImpl)
  exact RingOfIntegers.isIntegral_coe y

end NumberFieldMatrixCondition_20

open scoped Classical in
open NumberFieldMatrixCondition_20 in
theorem defsMemCoe : NumberFieldMatrixCondition_20 := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ defsInProof M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ defsInProof M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ defsInProof M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have hwTImpl : ∀ v ∈ T, v ≠ w := fun v hvImpl h => hw (h ▸ hvImpl)
  have hContinuousWithinAtGt := hΦ w (Finset.mem_insert_self w T)
  have hGetIdentity : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v hvImpl =>
    hΦ v (Finset.mem_insert_of_mem hvImpl)
  have hint : ∀ a ∈ addSubgroupInProof_13 F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    oneBound_12 v (ha k)
  have hA₁ : addSubgroupInProof_13 F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v hvImpl l => oneBound_76 v _ a (hGetIdentity v hvImpl) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : addSubgroupInProof_13 F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v hvImpl l => by
      rw [Finset.mem_singleton.1 hvImpl]
      exact oneBound_76 w _ a hContinuousWithinAtGt (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨hinImpl, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v hvImpl l => ?_, fun v hvImpl k => hout v (fun h => hvImpl
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 hvImpl with rfl | hvImpl
    · exact oneBound_76 v _ a hContinuousWithinAtGt (hout v hw) l
    · exact hinImpl v hvImpl l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨hinImpl, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v hvImpl l => ?_, fun v hvImpl k => hout v (fun h => hvImpl
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 hvImpl with rfl | hvImpl
    · exact hinImpl v (Finset.mem_singleton_self v) l
    · exact oneBound_76 v _ a (hGetIdentity v hvImpl)
        (hout v fun h => hwTImpl v hvImpl (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = addSubgroupInProof_13 F n := by
    refine le_antisymm (fun a ha k => isIntegralInProof_22 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, hRelIndex_2⟩ := (m₂ a).1 ha.1
    obtain ⟨-, idealInProof_72⟩ := (m₁ a).1 ha.2
    by_cases hvImpl : v ∈ T
    · exact hRelIndex_2 v (fun h => hwTImpl v hvImpl (Finset.mem_singleton.1 h)) k
    · exact idealInProof_72 v hvImpl k
  change (addSubgroupInProof_13 F n).relIndex G₁ * (addSubgroupInProof_13 F n).relIndex G₂ ≤
    (addSubgroupInProof_13 F n).relIndex G₃
  have e₁ : (addSubgroupInProof_13 F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (addSubgroupInProof_13 F n).relIndex G₁ * (addSubgroupInProof_13 F n).relIndex G₂
      = (addSubgroupInProof_13 F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (addSubgroupInProof_13 F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma algebraMapLeOne_6 (v : FinitePlace F) (r : 𝓞 F) :
    v (algebraMap (𝓞 F) F r) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal v) r

private lemma oneBound_212 (v : FinitePlace F) {z : F} {s t : 𝓞 F}
    (hs : s ∉ (FinitePlace.maximalIdeal v).asIdeal)
    (h : z * algebraMap (𝓞 F) F s = algebraMap (𝓞 F) F t) : v z ≤ 1 := by
  have hs1 : v (algebraMap (𝓞 F) F s) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := FinitePlace.maximalIdeal v) s).2 hs
  have ht := algebraMapLeOne_6 v t
  rwa [← h, map_mul, hs1, mul_one] at ht

private lemma idealEqAsIdeal (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊤) {m : 𝓞 F}
    (hm : m ≠ 0) : ∃ (e : ℕ) (I : Ideal (𝓞 F)), Ideal.span {m} = P ^ e * I ∧ ¬ I ≤ P := by
  have hex : ∃ n, m ∉ P ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hmem : m ∈ ⨅ n, P ^ n := (Submodule.mem_iInf (fun n : ℕ => P ^ n)).2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP] at hmem
    exact hm (Ideal.mem_bot.1 hmem)
  classical
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top (R := 𝓞 F)
  have hme : m ∈ P ^ e := by
    have := Nat.find_min hex (show e < Nat.find hex by omega)
    simpa using this
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hme)
  refine ⟨e, I, hI, fun hle => Nat.find_spec hex ?_⟩
  rw [he, pow_succ]
  have hle' : Ideal.span {m} ≤ P ^ e * P := hI ▸ Ideal.mul_mono_right hle
  exact hle' (Ideal.mem_span_singleton_self m)

theorem isFractionRingDivSurjective_2 : NumberFieldFinitePlaceCondition_16 := by
  intro F _ _ w x
  obtain ⟨y, m, hm0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hm : m ≠ 0 := nonZeroDivisors.ne_zero hm0
  have isHomogeneousGt : algebraMap (𝓞 F) F m ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hm
  set submoduleInProof_12 := FinitePlace.maximalIdeal w with hMvPolynomialEqZero_2
  have hmax : submoduleInProof_12.asIdeal.IsMaximal := submoduleInProof_12.isMaximal
  obtain ⟨e, I, hI, hIP⟩ := idealEqAsIdeal submoduleInProof_12.asIdeal hmax.ne_top hm
  have hsup : I ⊔ submoduleInProof_12.asIdeal = ⊤ :=
    hmax.out.2 _ (lt_of_le_not_ge le_sup_right fun h => hIP (le_sup_left.trans h))
  have hLeTransIdentity_33 : I ⊔ submoduleInProof_12.asIdeal ^ e = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hsup).pow_right)
  obtain ⟨c, hc, p, hp, hcp⟩ :=
    Submodule.mem_sup.1 (show (1 : 𝓞 F) ∈ I ⊔ submoduleInProof_12.asIdeal ^ e by rw [hLeTransIdentity_33]; trivial)
  have hmul : ∀ q ∈ submoduleInProof_12.asIdeal ^ e, ∀ i ∈ I, ∃ t, q * i = t * m := by
    intro q hq i hi
    have hDegreeOfNeZero : q * i ∈ Ideal.span {m} := hI ▸ Ideal.mul_mem_mul hq hi
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hDegreeOfNeZero
    exact ⟨t, ht.symm⟩
  refine ⟨algebraMap (𝓞 F) F c * (algebraMap (𝓞 F) F y / algebraMap (𝓞 F) F m), ?_, ?_⟩
  · obtain ⟨i, hi, hHomogeneousIdentity⟩ := Set.not_subset.1 hIP
    obtain ⟨t, ht⟩ := hmul p hp i hi
    refine oneBound_212 w (s := i) (t := t * y) hHomogeneousIdentity ?_
    have hp' : algebraMap (𝓞 F) F p = 1 - algebraMap (𝓞 F) F c := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, hcp, map_one]
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul, hp'] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'
  · intro v hvImpl
    have hnle : ¬ submoduleInProof_12.asIdeal ^ e ≤ (FinitePlace.maximalIdeal v).asIdeal := by
      intro hle
      have hle' := Ideal.IsPrime.le_of_pow_le hle
      have heq := hmax.eq_of_le (FinitePlace.maximalIdeal v).isPrime.ne_top hle'
      apply hvImpl
      rw [← FinitePlace.maximalIdeal_inj, ← hMvPolynomialEqZero_2]
      exact (HeightOneSpectrum.ext heq).symm
    obtain ⟨q, hq, hqv⟩ := Set.not_subset.1 hnle
    obtain ⟨t, ht⟩ := hmul q hq c hc
    refine oneBound_212 v (s := q) (t := t * y) hqv ?_
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField IsDedekindDomain HeightOneSpectrum Matrix

namespace NumberFieldFinitePlaceCondition_20

variable {F : Type} [Field F] [NumberField F]

theorem maximalIdealIff_6 (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).le_iff_le

theorem maximalIdealIff_5 (w : FinitePlace F) (x y : F) :
    w x < w y ↔ w.maximalIdeal.valuation F x < w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).lt_iff_lt

theorem finitePlaceIff (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  simpa using maximalIdealIff_6 w x 1

theorem maximalIdealIff_12 (w : FinitePlace F) (x : F) :
    1 ≤ w x ↔ 1 ≤ w.maximalIdeal.valuation F x := by
  simpa using maximalIdealIff_6 w 1 x

theorem oneBound_135 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 :=
  (finitePlaceIff w _).2 (valuation_le_one (K := F) _ x)

theorem maximalIdealIff_10 (w : FinitePlace F) (x n : 𝓞 F) (hn : n ≠ 0) :
    w (x : F) ≤ w (n : F) ↔ x ∈ w.maximalIdeal.asIdeal ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {n}) := by
  rw [maximalIdealIff_6]
  change w.maximalIdeal.valuation F (algebraMap (𝓞 F) F x) ≤
    w.maximalIdeal.valuation F (algebraMap (𝓞 F) F n) ↔ _
  rw [valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_exp_neg_multiplicity _ hn, intValuation_le_pow_iff_mem]

theorem iffForallFinOne (w : FinitePlace F) (a : Fin 1 → F) :
    a ∈ addSubgroupInProof_17 1 w ↔ w (a 0) ≤ 1 := by
  change (∀ k, w (a k) ≤ 1) ↔ _
  simp [Fin.forall_fin_one]

theorem mulIff_27 (w : FinitePlace F) (d : F) (a : Fin 1 → F) :
    a ∈ addSubgroupInProof_19 w !![d] ↔ w (d * a 0) ≤ 1 := by
  change (∀ k, w ((!![d] *ᵥ a) k) ≤ 1) ↔ _
  simp [Matrix.mulVec, dotProduct]

end NumberFieldFinitePlaceCondition_20

open NumberFieldFinitePlaceCondition_20 in
theorem maximalIdealValuation : NumberFieldFinitePlaceCondition_20 := by
  intro F _ _ w d hd hWLeD
  set v := w.maximalIdeal
  have hValuationPolynomial : v.valuation F d ≤ 1 := (finitePlaceIff w d).1 hWLeD
  obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer d hValuationPolynomial
  have hs1 : w (s : F) = 1 := by
    have h := (valuation_eq_one_iff_notMem (K := F) (v := v)).2 hs
    exact le_antisymm (oneBound_135 w s) ((maximalIdealIff_12 w _).2 h.ge)
  have hwn : w (n : F) = w d := by
    change w (algebraMap (𝓞 F) F n) = w d
    rw [← hns, map_mul]
    change w d * w (s : F) = w d
    rw [hs1, mul_one]
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    have : w ((0 : 𝓞 F) : F) = 0 := by simp
    rw [hwn] at this
    exact hd (by simpa using this)
  let g : 𝓞 F →+ addSubgroupInProof_19 w !![d] :=
    { toFun := fun x => ⟨fun _ => (x : F) / d, by
        rw [mulIff_27, mul_div_cancel₀ _ hd]
        exact oneBound_135 w x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_div] }
  let H := (addSubgroupInProof_17 1 w).addSubgroupOf (addSubgroupInProof_19 w !![d])
  let Φ : 𝓞 F →+ addSubgroupInProof_19 w !![d] ⧸ H := (QuotientAddGroup.mk' H).comp g
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (x := d * (a : Fin 1 → F) 0)
      ((finitePlaceIff w _).1 ((mulIff_27 w d a).1 a.2))
      (Units.mk0 (v.valuation F d) (by simpa using hd))
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk (g x) : addSubgroupInProof_19 w !![d] ⧸ H) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, iffForallFinOne]
    have hlt : w ((x : F) - d * (a : Fin 1 → F) 0) < w d :=
      (maximalIdealIff_5 w _ _).2 (by simpa using hx)
    have hDPos : 0 < w d := FinitePlace.pos_iff.2 hd
    have heq : -((x : F) / d) + (a : Fin 1 → F) 0 = (d * (a : Fin 1 → F) 0 - x) / d := by
      field_simp; ring
    change w (-((x : F) / d) + (a : Fin 1 → F) 0) ≤ 1
    rw [heq, map_div₀, div_le_one hDPos, map_sub_rev]
    exact hlt.le
  have hkerImpl : Φ.ker = (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← maximalIdealIff_10 w x n hn0Impl, hwn]
    change (QuotientAddGroup.mk (g x) : addSubgroupInProof_19 w !![d] ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, iffForallFinOne]
    change w ((x : F) / d) ≤ 1 ↔ _
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.2 hd)]
  have hidx : equivFinInfinitePlace w !![d] =
      Ideal.absNorm (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})) := by
    rw [equivFinInfinitePlace, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv, hkerImpl,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [hidx, map_pow, Nat.cast_pow, ← hwn]
  exact eq_inv_of_mul_eq_one_right (FinitePlace.apply_mul_absNorm_pow_eq_one w hn0Impl)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical

namespace NumberFieldFinitePlaceCondition_17
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def subringInProof_162 (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def matrixSubring_27 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (subringInProof_162 w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma subringEqM (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (subringInProof_162 w).subtype.mapMatrix (matrixSubring_27 w M hM) = M := by
  ext i k; rfl

lemma adjugateLeOne (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← subringEqM w M hM, ← RingHom.map_adjugate]
  exact ((matrixSubring_27 w M hM).adjugate i k).2

lemma matrixNeZero_4 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCondition_4 w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma oneBound_85 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCondition_4 w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact adjugateLeOne w U hU.1 i k

lemma matrixMulVecMem {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ addSubgroupInProof_17 n w) :
    M *ᵥ y ∈ addSubgroupInProof_17 n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (subringInProof_162 w).sum_mem fun j _ => (subringInProof_162 w).mul_mem (hM i j) (hy j)

lemma iffOneBoundMulVecMulVec {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCondition_4 w U) {y : Fin n → F} : U *ᵥ y ∈ addSubgroupInProof_17 n w ↔ y ∈ addSubgroupInProof_17 n w := by
  refine ⟨fun h => ?_, matrixMulVecMem hU.1⟩
  have := matrixMulVecMem (oneBound_85 hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matrixNeZero_4 hU)),
    one_mulVec] at this

end NumberFieldFinitePlaceCondition_17

open NumberFieldFinitePlaceCondition_17 in
theorem hunitIsUnit : NumberFieldFinitePlaceCondition_17 := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (matrixNeZero_4 hU)
  constructor
  · have hpre : addSubgroupInProof_19 w (U * B) = addSubgroupInProof_19 w B := by
      ext a
      simp only [addSubgroupInProof_19, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact iffOneBoundMulVecMulVec hU
    show (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w (U * B)) = (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : addSubgroupInProof_19 w (B * U) = (addSubgroupInProof_19 w B).comap f := by
      ext a
      simp [addSubgroupInProof_19, f, mulVec_mulVec]
    have hint : addSubgroupInProof_17 n w = (addSubgroupInProof_17 n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (iffOneBoundMulVecMulVec hU).symm
    show (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w (B * U)) = (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end Arithmetic.FixedDegree

end
