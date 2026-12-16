module

public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial

namespace LiftCondition_29

section cardinalInProof_3

variable {σ : Type}

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem boundedDegreeMvPolynomial_2 : Bounded 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffEqOne]; rfl

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]; norm_num

theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (-P) ≤ 2 ^ g
  rw [Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffIdentity]; exact hP.2

theorem boundedDegree_3 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem boundedDegreeMembership_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, Bounded a (f i)) :
    Bounded (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPolynomial_2
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact boundedDegree_3 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem boundedDegree_4 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P) (k : ℕ) : Bounded (k * a) (P ^ k) := by
  simpa using boundedDegreeMembership_3 (Finset.range k) (fun _ => P) fun _ _ => hP

theorem polynomialIdentity_38 {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem polynomialInProof_54 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded g (b k)) :
    NatDegreeBoundedDegreeCondition g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [polynomialIdentity_38]
  split_ifs
  · exact hb _
  · exact boundedDegreeMvPolynomial_3 g

theorem polynomialInProof_97 {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded g (b k)) :
    NatDegreeBoundedDegreeCondition g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (polynomialInProof_54 b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, polynomialIdentity_38]
  split_ifs with h₁ h₂
  · omega
  · simpa using boundedDegree (Nat.zero_le g) boundedDegreeMvPolynomial_2
  · simpa using boundedDegree_5 (hb _)
  · simpa using boundedDegreeMvPolynomial_3 g

end cardinalInProof_3

section relationsInProof_3

variable {G : ℕ → ℕ}

theorem addBound_9 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem powLeSize (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact addBound_9 hG _)

theorem monotoneGtPow (hG : ValuationCondition G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem cardLeAnalyticAt (hG : ValuationCondition G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem addLePow_236 (hG : ValuationCondition G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (cardLeAnalyticAt hG _)

end relationsInProof_3

section Algebra

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

theorem isAlgebraicInProof_21 {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem isAlgebraicGen (X : FieldCharZeroCharZeroContractionData) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact isAlgebraicInProof_21 _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem submoduleMembership_19 {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (p %ₘ minpoly L t).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem intermediateFieldIdentity_46 {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def mvPolynomialGen : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem algebraMapEqDerivation_3 (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (mvPolynomialGen c x P) = derivationInProof_2 c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem derivationEqAeval (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationInProof_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationInProof_2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem evalDerivationEqAeval (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x t a = Polynomial.aeval t (a.map (mvPolynomialGen c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (mvPolynomialGen c x) = derivationInProof_2 c x from
      RingHom.ext (algebraMapEqDerivation_3 c x)]
  rfl

end Evaluation

section PairFilterLogUpdateCommData

variable {G : ℕ → ℕ}

theorem algOfSizeEmptyElim_2 (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {N : ℕ} {t : E.K} (ht : AlgOfSize N E.y t) {k : ℕ}
    (hk : k ≤ N) : AlgOfSize (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, boundedDegree (by simpa using hk) (boundedDegree_4 (boundedDegreeMvPolynomial ()) k),
      boundedDegree (Nat.zero_le N) boundedDegreeMvPolynomial_2, by simp, by simp⟩

theorem algOfSizeAeval (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {N : ℕ} {ι : Type} (v : ι → E.K)
    (hvImpl : ∀ i, AlgOfSize N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : Bounded N P) :
    AlgOfSize (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ hvImpl ⟨P, 1, hP, boundedDegree (Nat.zero_le N) boundedDegreeMvPolynomial_2, by simp, by simp⟩

theorem mvPolynomialEqBoundedDegree (hG : ValuationCondition G) (hSp : SizeCalculus.Span G) (hQ : SizeCalculus.Quot G) (E : FieldCharZeroCharZeroQuotData) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (hvImpl : E.FamImpl N v) (hz : E.FamImpl N z)
    (hx : AlgOfSize N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, Bounded (G (G N)) (p k) ∧
      Bounded (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x hvImpl hz hx hmem
  have h := addBound_9 hG N
  have hv' : E.FamImpl (G N) v := ⟨hvImpl.1.trans h, hvImpl.2.1.trans h, fun l => algOfSize h (hvImpl.2.2 l)⟩
  have hq : ∀ k, QuotOfSize (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end PairFilterLogUpdateCommData

theorem aevalIdentity_846 {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem boundedDegreeMemUniv {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, Bounded m (p k))
    (hq : ∀ k, Bounded m (q k)) (k : Fin n) : Bounded (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  boundedDegree (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (boundedDegree_3 (hp k) (boundedDegreeMembership_3 _ _ fun i _ => hq i))

theorem boundedDegreeCol {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, Bounded m (q k)) :
    Bounded (n * m) (∏ k, q k) := by
  simpa using boundedDegreeMembership_3 Finset.univ q fun k _ => hq k

end LiftCondition_29

open LiftCondition_29 in
theorem liftCondition_3 : LiftCondition_29 := by
  intro G G' hL logHeightInProof_12 g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨phiInProof_4, hR, -, -, hQ, hSp, -, -, -, -, -, primeInProof_32⟩ := logHeightInProof_12
  classical
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => powLeSize hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hcTImpl : ∀ i, AlgOfSize g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have hFamIdentity_4 : ∀ N, g ≤ N → E.FamImpl N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => algOfSize h (hcTImpl i)⟩
  obtain ⟨germInProof_16, -, hLeTransIdentity_21, hLeRfl_3, hd, hAevalIdentity_54⟩ := primeInProof_32 E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (hFamIdentity_4 g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => isAlgebraicGen X c hS.base (w l)
  obtain ⟨d, hSubEqD⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) germInProof_16).natDegree = d := ⟨_, rfl⟩
  rw [hSubEqD] at hd
  have hd1Impl : d ≤ G^[1] g := hd
  have hAlgOfSizeIdentity_27 : AlgOfSize (G^[1] g) y germInProof_16 := hLeTransIdentity_21
  have hSystemIdentity : ∀ k ≤ d, AlgOfSize (G^[2] g) y (germInProof_16 ^ k) := fun k hk =>
    algOfSizeEmptyElim_2 hR E hAlgOfSizeIdentity_27 (hk.trans hd1Impl)
  have isIrreducibleOfMemIntersection : germInProof_16 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => germInProof_16 ^ (k : ℕ)) :=
    submoduleMembership_19 hLeRfl_3 hSubEqD.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ germInProof_16) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := mvPolynomialEqBoundedDegree hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => germInProof_16 ^ (k : ℕ)) (germInProof_16 ^ d) (hFamIdentity_4 _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => hSystemIdentity k k.2.le⟩ (hSystemIdentity d le_rfl) isIrreducibleOfMemIntersection
  have hp : ∀ k, Bounded (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, Bounded (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := hd1Impl.trans (it (by norm_num))
  have toIntegerInProof : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    addLePow_236 hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have hbbImpl : ∀ k, Bounded (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine boundedDegree ?_ (boundedDegree_3 (boundedDegreeMemUniv p q hp hq k) (boundedDegree_4 (boundedDegreeCol q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have hsizeInProof_2 : NatDegreeBoundedDegreeCondition (G^[5] g) W := hW ▸ polynomialInProof_97 b (hd1Impl.trans (it (by norm_num))) hbbImpl
  have hNatDegreeIdentity : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have hMonicEqPolynomial_2 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have hAevalGtElim : derivationInProof_2 c X.T (∏ i, q i) ≠ 0 := by
    rw [derivationEqAeval, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, hValuePos_4⟩ : ∃ ϑ, ϑ = derivationInProof_2 c X.T (∏ i, q i) * germInProof_16 := ⟨_, rfl⟩
  have hδ : AlgOfSize (G^[6] g) y (derivationInProof_2 c X.T (∏ i, q i)) := by
    rw [derivationEqAeval]
    exact algOfSizeAeval hR E (N := G^[5] g) _ (fun i => algOfSize (h0 5) (hcTImpl i))
      (boundedDegree (by omega) (boundedDegreeCol q hq))
  have hAlgOfSizeEqBy_3 : AlgOfSize (G^[7] g) y ϑ := by
    rw [hValuePos_4]
    exact (phiInProof_4 E (G^[6] g) _ _ hδ (algOfSize (it (by norm_num)) hAlgOfSizeIdentity_27)).2.1
  have hpowImpl : ∀ k ≤ d, AlgOfSize (G^[8] g) y (ϑ ^ k) := fun k hk =>
    algOfSizeEmptyElim_2 hR E hAlgOfSizeEqBy_3 (hk.trans (hd1Impl.trans (it (by norm_num))))
  have hIsIntegralIdentity_23 : IsIntegral (gen (Sum.elim c X.T)) germInProof_16 := hLeRfl_3.isIntegral
  have hIsAlgebraicEqBase : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := isAlgebraicGen X c hS.base ϑ
  have hIsIntegralIdentity_32 := hIsAlgebraicEqBase.isIntegral
  have hMvPolynomialIdentity_30 : mvPolynomialGen c X.T (∏ i, q i) ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapEqDerivation_3, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {germInProof_16} := by
    rw [hValuePos_4, ← algebraMapEqDerivation_3]
    exact intermediateFieldIdentity_46 _ hMvPolynomialIdentity_30 germInProof_16
  have hdegImpl : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← hSubEqD, ← IntermediateField.adjoin.finrank hIsIntegralIdentity_32, ← IntermediateField.adjoin.finrank hIsIntegralIdentity_23, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {germInProof_16}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (hAevalIdentity_54 l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have hPolynomialGtAlgebraMap : evalDerivation c X.T ϑ W = 0 := by
    have htermImpl : ∀ k : Fin d, derivationInProof_2 c X.T (b k) * ϑ ^ (k : ℕ) =
        derivationInProof_2 c X.T (∏ i, q i) ^ d * (a k * germInProof_16 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : derivationInProof_2 c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = derivationInProof_2 c X.T (∏ i, q i) * a k := by
        rw [derivationEqAeval, derivationEqAeval]
        exact aevalIdentity_846 _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (derivationInProof_2 c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, hValuePos_4, mul_pow]
      calc _ = derivationInProof_2 c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * germInProof_16 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => htermImpl k, ← Finset.mul_sum, ← hsum, hValuePos_4, mul_pow, sub_self]
  have hNatDegreeIdentity_34 : (W.map (mvPolynomialGen c X.T)).natDegree = d := by
    rw [hMonicEqPolynomial_2.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some hNatDegreeIdentity]
  have hMinpolyIdentity_29 : W.map (mvPolynomialGen c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hIsIntegralIdentity_32) (hMonicEqPolynomial_2.map _)
      (minpoly.dvd _ _ (by rw [← evalDerivationEqAeval]; exact hPolynomialGtAlgebraMap)) (by rw [hNatDegreeIdentity_34, hdegImpl])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, algOfSize ((it (by norm_num)).trans (hG' g)) hAlgOfSizeEqBy_3,
    ⟨hsizeInProof_2.1.trans h5, fun k => boundedDegree h5 (hsizeInProof_2.2 k)⟩, hMonicEqPolynomial_2, hPolynomialGtAlgebraMap, ?_, ?_, ?_⟩
  · rw [evalDerivationEqAeval, ← Polynomial.derivative_map, hMinpolyIdentity_29]
    exact (minpoly.irreducible hIsIntegralIdentity_32).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra hNeInProof
    have hmapImpl : a'.map (mvPolynomialGen c X.T) ≠ 0 := fun h => hNeInProof (by
      rw [← algebraMapEqDerivation_3, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ hmapImpl (by rw [← evalDerivationEqAeval]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hIsIntegralIdentity_32), hdegImpl] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq hNatDegreeIdentity))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => powLeSize hG h g'
    have h0Impl : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => monotoneGtPow hG i hg'
    have hPowIdentity_128 : d ≤ G^[8] g' := hd1Impl.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, hMaxCard, hElim_9⟩ := mvPolynomialEqBoundedDegree hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (hFamIdentity_4 _ (hg'.trans (h0Impl 8)))
      ⟨by show Fintype.card τ ≤ _; have := h0Impl 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => algOfSize (hgg 8) (hpowImpl k k.2.le)⟩ (algOfSize (h0Impl 8) hx)
      (submoduleMembership_19 hIsAlgebraicEqBase hdegImpl.le (htop x))
    have hp₂ : ∀ k, Bounded (G^[10] g') (p₂ k) := fun k => (hElim_9 k).1
    have hq₂ : ∀ k, Bounded (G^[10] g') (q₂ k) := fun k => (hElim_9 k).2.1
    have hMemSingletonIdentity_2 : d ≤ G^[10] g' := hPowIdentity_128.trans (it' (by norm_num))
    have hCardIdentity_53 : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      addLePow_236 hG g' le_rfl
    have h1Impl : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ hMemSingletonIdentity_2
    have h11Impl : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      boundedDegree (by omega) (boundedDegreeCol q₂ hq₂),
      polynomialInProof_54 _ (by omega) fun k => boundedDegree (by omega) (boundedDegreeMemUniv p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [derivationEqAeval, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (hElim_9 k).2.2.1
    · rw [hMaxCard, Finset.mul_sum]
      simp only [evalDerivation, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [derivationEqAeval, derivationEqAeval, aevalIdentity_846 _ a₂ p₂ q₂ (fun k => (hElim_9 k).2.2.2) k]
      ring

end Arithmetic.V.EffectiveForm.Field
