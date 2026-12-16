module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}

private theorem subalgebraOpens_53 : MatrixOpensCondition 0 (1 : subalgebraOpens g) := by
  simpa using algebraMapSubalgebraOpens_2 (g := g) 1

private theorem oneNeZeroSubalgebraOpens_2 (d : ℕ) : SubalgebraOpensAlgebraMapCondition d (0 : FractionRingSubalgebraOpensCarrier g) :=
  ⟨0, 0, 1, one_ne_zero, subalgebraOpens_10 _, subalgebraOpens_53, by rw [zero_mul, map_zero]⟩

private theorem sumMembership_62 {ι : Type*} (t : Finset ι) {d : ℕ} {x : ι → FractionRingSubalgebraOpensCarrier g}
    (hx : ∀ i ∈ t, SubalgebraOpensAlgebraMapCondition d (x i)) : SubalgebraOpensAlgebraMapCondition d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact oneNeZeroSubalgebraOpens_2 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private def subringPolynomial_4 (g : ℕ) : Subring (Polynomial (FractionRingSubalgebraOpensCarrier g)) where
  carrier := {P | ∀ n, SubalgebraOpensAlgebraMapCondition n (P.coeff n)}
  mul_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_mul]
    refine sumMembership_62 _ fun p hp => ?_
    have h := (hP p.1).mul (hQ p.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at h
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 := algebraMapSubalgebraOpens_3 (g := g) subalgebraOpens_53
      rwa [map_one] at h1
    · exact oneNeZeroSubalgebraOpens_2 n
  add_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_add]
    exact (hP n).add (hQ n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact oneNeZeroSubalgebraOpens_2 n
  neg_mem' {P} hP n := by
    rw [Polynomial.coeff_neg]
    have h := (hP n).subalgebraOpens_17 (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

private theorem subringPolynomialIffCoeff {P : Polynomial (FractionRingSubalgebraOpensCarrier g)} :
    P ∈ subringPolynomial_4 g ↔ ∀ n, SubalgebraOpensAlgebraMapCondition n (P.coeff n) :=
  ⟨fun h => h, fun h => h⟩

private theorem polynomialMemSubringPolynomial {k : ℕ} {c : FractionRingSubalgebraOpensCarrier g} (hc : SubalgebraOpensAlgebraMapCondition k c) :
    Polynomial.C c * Polynomial.X ^ k ∈ subringPolynomial_4 g := subringPolynomialIffCoeff.mpr fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact hc
  · exact oneNeZeroSubalgebraOpens_2 n

private theorem aevalMemSubringPolynomial {σ : Type*} {f : σ → Polynomial (FractionRingSubalgebraOpensCarrier g)}
    (hf : ∀ i, f i ∈ subringPolynomial_4 g) (p : MvPolynomial σ ℤ) : aeval f p ∈ subringPolynomial_4 g := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (hf i)

private theorem pEqZero_31 {P : Polynomial (FractionRingSubalgebraOpensCarrier g)}
    (hP : P ∈ subringPolynomial_4 g) (h : P.eval 1 = 0) : P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  have hz := SubalgebraOpensAlgebraMapCondition.valueEqZero_56 (fun d _ => subringPolynomialIffCoeff.mp hP d) h
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < P.natDegree + 1
  · exact hz n (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem aevalIdentity_102 {σ K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (p : MvPolynomial σ ℤ) : aeval (fun i => f (v i)) p = f (aeval v p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

private theorem aevalIdentity_610 {σ K : Type*} [CommRing K] (c : σ → ℤ) (v : σ → K) (p : MvPolynomial σ ℤ) :
    aeval v (aeval (fun i => C (c i) * X i) p) = aeval (fun i => (c i : K) * v i) p := by
  rw [show aeval (fun i => C (c i) * X i) p = bind₁ (fun i => C (c i) * X i) p from rfl, aeval_bind₁]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp

private theorem mvPolynomialLeB {σ R : Type*} [CommRing R] {f : σ → Polynomial R} {K : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ K) (p : MvPolynomial σ ℤ) : (aeval f p).natDegree ≤ p.totalDegree * K := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast, Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i * K :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * K := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * K := Nat.mul_le_mul_right _ (le_totalDegree hm)

private theorem frameInProof_68
    (o : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) :
    SubalgebraOpensAlgebraMapCondition (frameInProof_41 g M o) (frameInProof_32 g M o) := by
  rcases o with _ | a | f | E
  · exact algebraMapSubalgebraOpens_3 (algebraMapSubalgebraOpens_2 _)
  · exact algebraMapSubalgebraOpens_3 (expInProof_23 M a)
  · exact algebraMapSubalgebraOpens_3 (subalgebraOpens_18 M f)
  · exact algebraMapSubalgebraOpens_3 (subalgebraOpens_16 M E)

private theorem boundedDegree_129 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded a P) :
    Bounded b P :=
  (boundedDegree_2 σ σ a b P 0).1 h hP

private theorem boundedDegreeMvPolynomial_72 {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_55 {σ : Type} {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded a (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ a a 0 0).2.2.2.1 m h

private theorem boundedDegree_77 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  (boundedDegree_2 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeAeval_5 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded b (f i)) : Bounded (a + a * b) (aeval f P) :=
  (boundedDegree_2 σ τ a b P 0).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem boundedDegreeMembership_12 {σ ι : Type} {a : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, Bounded a (f i)) : Bounded (a + t.card) (∑ i ∈ t, f i) :=
  ((boundedDegree_2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {z : K} {a b : ℕ} (h : AlgOfSize a y z)
    (hab : a ≤ b) : AlgOfSize b y z := by
  obtain ⟨H, hH, boundedDegree_138, cardFinset⟩ := h
  exact ⟨H, hH, boundedDegree_129 hab boundedDegree_138, cardFinset⟩

private theorem addLePow_138 (L : ℕ) (hL : 7 ≤ L) :
    L + L * ((L * L + 1 + L * L) * L + 1) ≤ (L + 2) ^ (L + 2) ∧
      (L * L + 1) * (L * L + 1) + (L * L + 1 + L * L) * (L * L + 1) * (L * L + 1) + 1 + (L * L + 1) ≤
        (L + 2) ^ (L + 2) := by
  have h7 : (L + 2) ^ 7 ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 7 := ⟨L - 7, by omega⟩
  constructor <;> refine le_trans ?_ h7 <;> ring_nf <;> nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7)]

theorem algOfSizeIdentity_2 {G : ℕ → ℕ} (hS : PairFilterLogUpdateCommData G) (hG : ValuationCondition G) (E : FieldCharZeroCharZeroQuotData) (ψ : FractionRingSubalgebraOpensCarrier g →+* E.K) {s : ℕ}
    (hs : g + M ≤ s) (hw : E.FamImpl s fun o => ψ (frameInProof_32 g M o)) {x : FractionRingSubalgebraOpensCarrier g}
    (hx : x ∈ subfieldInProof_36 g M) (hxs : AlgOfSize s E.y (ψ x)) {D : ℕ} {xs : ℕ → FractionRingSubalgebraOpensCarrier g}
    (hxd : ∀ d, SubalgebraOpensAlgebraMapCondition d (xs d) ∧ xs d ∈ subfieldInProof_36 g M) (hsum : x = ∑ d ∈ Finset.range D, xs d) :
    (∀ d < D, G^[4] s ≤ d → xs d = 0) ∧ ∀ d < D, AlgOfSize (G^[4] s) E.y (ψ (xs d)) := by
  classical
  obtain ⟨⟨-, toSInProof, -, -, quotInProof_4, -⟩, -⟩ := hS
  have hs1 : 1 ≤ s := by
    have h := hw.2.1
    rw [Fintype.card_option] at h
    omega
  set L := G s with hL
  have hBaseChangeIdentity_2 : (s + 2) ^ (s + 2) ≤ L := hG.2 s
  have memComplSingletonIff_3 : 27 ≤ L := by
    have h3 : 27 ≤ (s + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hBaseChangeIdentity_2)
  have hG2Impl : (L + 2) ^ (L + 2) ≤ G^[2] s := hG.2 L
  have hPowEqPowLePowRight_75 : G^[2] s < G^[3] s := ValuationCondition.valuationStrictBound_2 hG (G^[2] s)
  have hPowEqPowLePowRight_32 : G^[3] s < G^[4] s := ValuationCondition.valuationStrictBound_2 hG (G^[3] s)
  have hlength : L * L ≤ (L + 2) ^ (L + 2) := by
    calc L * L ≤ (L + 2) ^ 2 := by nlinarith
      _ ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsL : s ≤ G^[2] s := (ValuationCondition.valuationStrictBound_2 hG s).le.trans ((Nat.le_mul_self L).trans (hlength.trans hG2Impl))
  set m0 := L * L with hm0
  have hK : arithmeticAbelianHeights_2 g + g + 2 ≤ L := by
    have hgs : g ≤ s := by omega
    have h1 : g * (g + 1) / 2 ≤ s * (s + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hgs (by omega))
    have h2 : s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ (s + 2) := by
      calc s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ 3 := by ring_nf; nlinarith
        _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold arithmeticAbelianHeights_2
    generalize g * (g + 1) / 2 = q at h1 ⊢
    generalize s * (s + 1) = r at h1 h2
    generalize (s + 2) ^ (s + 2) = e at h2 hBaseChangeIdentity_2
    omega
  have hwt : ∀ o, frameInProof_41 g M o ≤ L := by
    rintro (_ | _ | _ | _) <;> simp only [frameInProof_41, Option.elim, Sum.elim] <;> omega
  set w := frameInProof_32 g M with algebraMapInProof_188
  set W : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) → E.K := fun o => ψ (w o)
    with spaceInProof_39
  have hGenEqBy_4 : ψ x ∈ gen W := by
    have hle : subfieldInProof_36 g M ≤ (gen W).toSubfield.comap ψ :=
      Subfield.closure_le.mpr (by
        rintro _ ⟨o, rfl⟩
        exact Subfield.mem_comap.mpr (IntermediateField.subset_adjoin ℚ (Set.range W) ⟨o, rfl⟩))
    exact hle hx
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := quotInProof_4 E s _ W (ψ x) hw hxs hGenEqBy_4
  have hW : ∀ p : MvPolynomial _ ℤ, aeval W p = ψ (aeval w p) := fun p => aevalIdentity_102 ψ w p
  have hAlgebraMapNeMapNeZero : aeval w b ≠ 0 := fun h => hb0Impl (by rw [hW, h, map_zero])
  have hab' : aeval w b * x = aeval w a := ψ.injective (by rw [map_mul, ← hW, ← hW, hab])
  set lift : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) → Polynomial (FractionRingSubalgebraOpensCarrier g) :=
    fun o => Polynomial.C (w o) * Polynomial.X ^ frameInProof_41 g M o with polynomialFrame
  have hlift : ∀ o, lift o ∈ subringPolynomial_4 g := fun o =>
    polynomialMemSubringPolynomial (frameInProof_68 o)
  have hMvPolynomial_23 : ∀ (t : FractionRingSubalgebraOpensCarrier g) (p : MvPolynomial _ ℤ),
      (aeval lift p).eval t = aeval (fun o => w o * t ^ frameInProof_41 g M o) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom]
    refine (aevalIdentity_102 (Polynomial.evalRingHom t) lift p).symm.trans ?_
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [polynomialFrame]
  have hAevalIdentity_173 : ∀ p : MvPolynomial _ ℤ, (aeval lift p).eval 1 = aeval w p := fun p => by
    rw [hMvPolynomial_23]
    simp only [one_pow, mul_one]
  set ExpCastNonnegCondition : Polynomial (FractionRingSubalgebraOpensCarrier g) := ∑ d ∈ Finset.range D, Polynomial.C (xs d) * Polynomial.X ^ d with polynomialRange_2
  have hUnderIdentity : ExpCastNonnegCondition ∈ subringPolynomial_4 g := sum_mem fun d _ => polynomialMemSubringPolynomial (hxd d).1
  have hEvalEqPolynomial_3 : ExpCastNonnegCondition.eval 1 = x := by simp [ExpCastNonnegCondition, hsum, Polynomial.eval_finsetSum]
  have hprodImpl : ExpCastNonnegCondition * aeval lift b = aeval lift a := by
    have h0 := pEqZero_31
      (sub_mem (mul_mem hUnderIdentity (aevalMemSubringPolynomial hlift b)) (aevalMemSubringPolynomial hlift a))
      (by rw [Polynomial.eval_sub, Polynomial.eval_mul, hEvalEqPolynomial_3, hAevalIdentity_173, hAevalIdentity_173, mul_comm, hab', sub_self])
    exact sub_eq_zero.mp h0
  have hLiftEqPolynomial : ∀ o, (lift o).natDegree ≤ L := fun o => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hwt o)
  have hAevalEqMulLeMulRight : (aeval lift a).natDegree ≤ m0 := (mvPolynomialLeB hLiftEqPolynomial a).trans (Nat.mul_le_mul_right _ ha.1)
  have hAevalEqMulLeMulRight_2 : (aeval lift b).natDegree ≤ m0 := (mvPolynomialLeB hLiftEqPolynomial b).trans (Nat.mul_le_mul_right _ hb.1)
  have hB0 : aeval lift b ≠ 0 := fun h => hAlgebraMapNeMapNeZero (by rw [← hAevalIdentity_173, h, Polynomial.eval_zero])
  have hNatDegreeEqBy_30 : ExpCastNonnegCondition.natDegree ≤ m0 := by
    by_cases hX : ExpCastNonnegCondition = 0
    · rw [hX, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have h := Polynomial.natDegree_mul hX hB0
      rw [hprodImpl] at h
      omega
  have hcoeff : ∀ d < D, ExpCastNonnegCondition.coeff d = xs d := by
    intro d hd
    simp [ExpCastNonnegCondition, Polynomial.finsetSum_coeff, hd]
  have hAddBound_17 : ∀ d, m0 < d → ExpCastNonnegCondition.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun d hd distInProof_14 => by rw [← hcoeff d hd]; exact hAddBound_17 d (by omega), fun d hd => ?_⟩
  by_cases hdn : m0 < d
  · rw [← hcoeff d hd, hAddBound_17 d hdn, map_zero]
    refine ⟨X none, X_ne_zero _, boundedDegree_129 (by omega) (boundedDegreeMvPolynomial_72 none), by simp⟩
  push Not at hdn
  have : CharZero (FractionRingSubalgebraOpensCarrier g) := RingHom.charZero ψ
  set n := m0 + 1 with hn
  set T := m0 + 1 + m0 with hT
  set B := aeval lift b with hB
  set S := (Finset.range T).filter (fun t : ℕ => B.eval (t : FractionRingSubalgebraOpensCarrier g) ≠ 0) with consInProof_35
  have hRootsIdentity : n ≤ S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun t : ℕ => B.eval (t : FractionRingSubalgebraOpensCarrier g) ≠ 0)
    have h2 : ((Finset.range T).filter (fun t : ℕ => ¬ B.eval (t : FractionRingSubalgebraOpensCarrier g) ≠ 0)).card ≤ m0 := by
      calc _ ≤ B.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun t : ℕ => (t : FractionRingSubalgebraOpensCarrier g))
              (fun t ht => by
                rw [Finset.mem_coe, Finset.mem_filter, not_not] at ht
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB0, Polynomial.IsRoot.def]
                exact ht.2)
              (fun t _ t' _ h => Nat.cast_injective h)
        _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
        _ ≤ B.natDegree := Polynomial.card_roots' _
        _ ≤ m0 := hAevalEqMulLeMulRight_2
    rw [Finset.card_range, ← consInProof_35] at h1
    omega
  obtain ⟨S', hHSIdentity_2, hFilterEqBy_5⟩ := Finset.exists_subset_card_eq hRootsIdentity
  set existsSubalgebraIsAlgebraic : Fin n → ℕ := fun i => S'.orderEmbOfFin hFilterEqBy_5 i with htsImpl
  have hInjectiveEqOrderEmbOfFin : Function.Injective existsSubalgebraIsAlgebraic := (S'.orderEmbOfFin hFilterEqBy_5).injective
  have hInsertRange_2 : ∀ i, existsSubalgebraIsAlgebraic i ∈ S := fun i => hHSIdentity_2 (Finset.orderEmbOfFin_mem S' hFilterEqBy_5 i)
  have hMemRangeIdentity_4 : ∀ i, existsSubalgebraIsAlgebraic i < T := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (hInsertRange_2 i)).1
  have hEvalNeMemFilter : ∀ i, B.eval (existsSubalgebraIsAlgebraic i : FractionRingSubalgebraOpensCarrier g) ≠ 0 := fun i => (Finset.mem_filter.mp (hInsertRange_2 i)).2
  have hMvPolynomial_29 : ∀ (t : ℕ) (p : MvPolynomial _ ℤ),
      aeval W (aeval (fun o => C ((t : ℤ) ^ frameInProof_41 g M o) * X o) p) = ψ ((aeval lift p).eval (t : FractionRingSubalgebraOpensCarrier g)) := by
    intro t p
    rw [aevalIdentity_610, hMvPolynomial_23, ← aevalIdentity_102]
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [spaceInProof_39, mul_comm]
  have hCBound_2 : ∀ t < T, ∀ o, ((t : ℤ) ^ frameInProof_41 g M o).natAbs ≤ 2 ^ (T * L) := by
    intro t ht o
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc t ^ frameInProof_41 g M o ≤ T ^ L :=
          (Nat.pow_le_pow_left ht.le _).trans (Nat.pow_le_pow_right (by omega) (hwt o))
      _ ≤ (2 ^ T) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (T * L) := (pow_mul _ _ _).symm
  have hMvPolynomialBoundedDegree_4 : ∀ t < T, ∀ p : MvPolynomial _ ℤ, Bounded L p →
      Bounded (G^[2] s) (aeval (fun o => C ((t : ℤ) ^ frameInProof_41 g M o) * X o) p) := by
    intro t ht p hp
    have h1 := boundedDegreeAeval_5 hp _ fun o => boundedDegree_77 (boundedDegreeMvPolynomial_55 (hCBound_2 t ht o)) (boundedDegreeMvPolynomial_72 o)
    exact boundedDegree_129 ((addLePow_138 L (by omega)).1.trans hG2Impl) h1
  have hxt : ∀ i, AlgOfSize (G^[3] s) E.y (ψ (ExpCastNonnegCondition.eval (existsSubalgebraIsAlgebraic i : FractionRingSubalgebraOpensCarrier g))) := by
    intro i
    have hq : QuotOfSize (G^[2] s) W (ψ (ExpCastNonnegCondition.eval (existsSubalgebraIsAlgebraic i : FractionRingSubalgebraOpensCarrier g))) := by
      refine ⟨_, _, hMvPolynomialBoundedDegree_4 _ (hMemRangeIdentity_4 i) a ha, hMvPolynomialBoundedDegree_4 _ (hMemRangeIdentity_4 i) b hb, ?_, ?_⟩
      · rw [hMvPolynomial_29]
        exact (map_ne_zero ψ).mpr (hEvalNeMemFilter i)
      · rw [hMvPolynomial_29, hMvPolynomial_29, ← map_mul, ← Polynomial.eval_mul, mul_comm, hprodImpl]
    exact (toSInProof E (G^[2] s) _).1 W _ (fun l => algOfSize (hw.2.2 l) hsL) hq
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => (existsSubalgebraIsAlgebraic i : ℤ) with hV
  have hDetNeMatrix : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => hInjectiveEqOrderEmbOfFin (by exact_mod_cast h)
  have hNormLeX : ∀ i k, |V i k| ≤ 2 ^ (T * n) := by
    intro i k
    rw [hV, Matrix.vandermonde_apply]
    have h : existsSubalgebraIsAlgebraic i ^ (k : ℕ) ≤ 2 ^ (T * n) :=
      calc existsSubalgebraIsAlgebraic i ^ (k : ℕ) ≤ T ^ n := (Nat.pow_le_pow_left (hMemRangeIdentity_4 i).le _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
        _ ≤ (2 ^ T) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (T * n) := (pow_mul _ _ _).symm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have hGenEqHcard : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i k, |A i k| ≤ 2 ^ (T * n)) →
      A.det.natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro A hA
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    have h' : A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := by exact_mod_cast h
    calc A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := h'
      _ ≤ (2 ^ n) ^ n * (2 ^ (T * n)) ^ n :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (n * n + T * n * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hGenEqBy_2 : ∀ j i, (V.adjugate j i).natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine hGenEqHcard _ fun i' k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · exact hNormLeX _ _
  set matrixCastRingHom_2 : Matrix (Fin n) (Fin n) E.K := (Int.castRingHom E.K).mapMatrix V with hVK
  set comapIffValuation : Fin n → E.K := fun k => ψ (ExpCastNonnegCondition.coeff k) with hcvImpl
  set matrixInProof_30 : Fin n → E.K := fun i => ψ (ExpCastNonnegCondition.eval (existsSubalgebraIsAlgebraic i : FractionRingSubalgebraOpensCarrier g)) with matrixEval
  have hMatrixEqMulVec : matrixInProof_30 = matrixCastRingHom_2.mulVec comapIffValuation := by
    funext i
    simp only [matrixEval, Matrix.mulVec, dotProduct, hVK, RingHom.mapMatrix_apply, Matrix.map_apply, hV,
      Matrix.vandermonde_apply, hcvImpl]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by omega), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hkeyImpl : matrixCastRingHom_2.adjugate.mulVec matrixInProof_30 = matrixCastRingHom_2.det • comapIffValuation := by
    rw [hMatrixEqMulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAdjugateEqCastRingHom : matrixCastRingHom_2.adjugate = (Int.castRingHom E.K).mapMatrix V.adjugate := (RingHom.map_adjugate _ _).symm
  have hMapMatrixNeMatrix : matrixCastRingHom_2.det = (V.det : E.K) := (RingHom.map_det _ _).symm
  set j : Fin n := ⟨d, by omega⟩ with hj
  have hq : QuotOfSize (G^[3] s) matrixInProof_30 (ψ (xs d)) := by
    refine ⟨∑ i : Fin n, C (V.adjugate j i) * X i, C V.det, ?_, ?_, ?_, ?_⟩
    · have h := boundedDegreeMembership_12 (a := n * n + T * n * n + 1) Finset.univ
        (fun i : Fin n => (C (V.adjugate j i) * X i : MvPolynomial (Fin n) ℤ))
        fun i _ => boundedDegree_77 (boundedDegreeMvPolynomial_55 (hGenEqBy_2 j i)) (boundedDegreeMvPolynomial_72 i)
      refine boundedDegree_129 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact (addLePow_138 L (by omega)).2.trans (hG2Impl.trans hPowEqPowLePowRight_75.le)
    · refine boundedDegree_129 ?_ (boundedDegreeMvPolynomial_55 (hGenEqHcard V hNormLeX))
      have := (addLePow_138 L (by omega)).2
      exact ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ n)).trans (this.trans (hG2Impl.trans hPowEqPowLePowRight_75.le))
    · rw [aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr hDetNeMatrix
    · have h := congrFun hkeyImpl j
      rw [hAdjugateEqCastRingHom, hMapMatrixNeMatrix] at h
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, hcvImpl, eq_intCast] at h
      rw [aeval_C, map_sum, eq_intCast, ← hcoeff d hd]
      simp only [map_mul, aeval_X, eq_intCast, map_intCast]
      have hjd : (j : ℕ) = d := rfl
      rw [hjd] at h
      exact h.symm
  exact (toSInProof E (G^[3] s) (Fin n)).1 matrixInProof_30 _ hxt hq

end Arithmetic.AbelianHeights.SizedThetaPresentations
