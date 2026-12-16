import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace UniformPoints.AllUncountableTheory.Y
open MvPolynomial Set BoundedComplexity
open ValuationHeightToolkit (colLeSpan)
open FunctionFieldHeights (AlgebraicClosureCarrier)
open Fintype (card)
open scoped Classical

section poly
variable {K L ν δ : Type} [Field K] [Field L] {M : Finset (ν →₀ ℕ)}

def natDegreeNeEval_2 {A : Type} [CommRing A] (e : M → A) : MvPolynomial ν A := ∑ m : M, monomial m.1 (e m)

theorem coeffEqA_2 {A : MvPolynomial ν K} (h : A.support ⊆ M) : natDegreeNeEval_2 (fun m : M => A.coeff m.1) = A := by
  rw [natDegreeNeEval_2, Finset.sum_coe_sort M (fun m => monomial m (A.coeff m))]
  conv_rhs => rw [A.as_sum]
  exact (Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm, map_zero]).symm

theorem mapMonomialEq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (e : M → A) : map f (natDegreeNeEval_2 e) = natDegreeNeEval_2 (f ∘ e) := by
  simp [natDegreeNeEval_2, map_monomial]

theorem aevalEqEval_43 [Algebra K L] (ξ : ν → L) (e : M → K) : aeval ξ (natDegreeNeEval_2 e) = eval ξ (natDegreeNeEval_2 (algebraMap K L ∘ e)) := by
  rw [← mapMonomialEq, eval_map, aeval_def]

theorem degreeOfLeD {A : Type} [CommRing A] (e : M → A) {i : ν} {D : ℕ} (h : ∀ m ∈ M, m i ≤ D) : (natDegreeNeEval_2 e).degreeOf i ≤ D :=
  degreeOf_le_iff.2 fun m hm => by
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 (support_sum hm)
    rw [Finset.mem_singleton.1 (support_monomial_subset hq)]
    exact h _ q.2

theorem aevalIdentity_343 [Algebra K L] (e : M → L) : map (aeval e : MvPolynomial M K →ₐ[K] L).toRingHom (natDegreeNeEval_2 X) = natDegreeNeEval_2 e :=
  (mapMonomialEq _ _).trans (congrArg natDegreeNeEval_2 (_root_.funext fun m => aeval_X e m))

theorem comapIdentity_7 {E : Type} [Field E] [Algebra K E] [Algebra K L] (φ : E →ₐ[K] L) (ζ : ν → E) : colLeSpan K (φ ∘ ζ) = colLeSpan K ζ :=
  Ideal.ext fun P => by
    rw [colLeSpan, colLeSpan, RingHom.mem_ker, RingHom.mem_ker, show aeval (φ ∘ ζ) P = φ (aeval ζ P) from (comp_aeval_apply ζ φ P).symm,
      map_eq_zero]

theorem finrankLeNcard [Fintype ν] {B : ℕ} (h : ∀ m ∈ M, m.degree ≤ B) : card M ≤ (B + 1) ^ card ν := by
  have := Fintype.card_le_of_injective (fun (m : M) (i : ν) =>
    (⟨m.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i m.1).trans (h _ m.2))⟩ : Fin (B + 1))) fun m m' e =>
      Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))
  simpa using this

theorem box {Q : Type} [Fintype Q] {B : ℕ} (f : Q → MvPolynomial ν K) (h : ∀ q, (f q).totalDegree ≤ B) :
    ∃ (M : Finset (ν →₀ ℕ)) (e : Q → M → K), (∀ m ∈ M, m.degree ≤ B ∧ ∃ q, m ∈ (f q).support) ∧ ∀ q, natDegreeNeEval_2 (e q) = f q :=
  ⟨Finset.univ.biUnion fun q => (f q).support, fun q m => (f q).coeff m.1, fun m hm => by
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hm
    exact ⟨(le_totalDegree hq).trans (h q), q, hq⟩,
    fun q => coeffEqA_2 (Finset.subset_biUnion_of_mem (fun q => (f q).support) (Finset.mem_univ q))⟩

theorem valuationEqAeval (a : δ → MvPolynomial ν K) (b : MvPolynomial ν K) (P : MvPolynomial δ K) : ∃ (n : ℕ) (Q : MvPolynomial ν K),
    ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), aeval ξ b ≠ 0 →
      aeval ξ Q = aeval ξ b ^ n * aeval (fun o => aeval ξ (a o) / aeval ξ b) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ _ ξ _ => by simp⟩
  | add P P' h h' =>
    obtain ⟨n, Q, h⟩ := h
    obtain ⟨n', Q', h'⟩ := h'
    refine ⟨n + n', Q * b ^ n' + Q' * b ^ n, fun L _ _ ξ h0 => ?_⟩
    simp only [map_add, map_mul, map_pow, h L ξ h0, h' L ξ h0]
    ring
  | mul_X P o h =>
    obtain ⟨n, Q, h⟩ := h
    refine ⟨n + 1, Q * a o, fun L _ _ ξ h0 => ?_⟩
    simp only [map_mul, h L ξ h0, aeval_X]
    rw [pow_succ]
    field_simp

theorem totalDegreeEqAeval [Algebra K L] {X : Set (ν → K)} {ξ : ν → L} (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0)
    (a : δ → MvPolynomial ν K) {b : MvPolynomial ν K} (b0Impl : aeval ξ b ≠ 0) (P : MvPolynomial δ K) :
    aeval (fun o => aeval ξ (a o) / aeval ξ b) P = 0 ↔
      ∀ x ∈ X, eval x b ≠ 0 → eval (fun o => eval x (a o) / eval x b) P = 0 := by
  obtain ⟨n, Q, h⟩ := valuationEqAeval a b P
  have h1 := hξ (b * Q)
  rw [map_mul, h L ξ b0Impl, mul_eq_zero_iff_left b0Impl, mul_eq_zero_iff_left (pow_ne_zero n b0Impl)] at h1
  refine h1.trans (forall₂_congr fun x _ => ?_)
  have h2 := h K x
  simp only [aeval_eq_eval] at h2
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact forall_congr' fun h0 => by rw [h2 h0, mul_eq_zero_iff_left (pow_ne_zero n h0)]

theorem mvPolynomialIdentity_8 (p : Ideal (MvPolynomial ν K)) [p.IsPrime] : ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (ζ : ν → E),
    colLeSpan K ζ = p ∧ (Countable K → Countable ν → Countable E) ∧ ∀ (F : Type) [Field F] [Algebra K F] (x : ν → F), colLeSpan K x = p →
      ∃ φ : E →+* F, ∀ P : MvPolynomial ν K, φ (aeval ζ P) = aeval x P := by
  have e : ∀ P : MvPolynomial ν K, aeval (fun i => algebraMap (MvPolynomial ν K ⧸ p) (FractionRing (MvPolynomial ν K ⧸ p))
      (Ideal.Quotient.mk p (X i))) P = algebraMap (MvPolynomial ν K ⧸ p) _ (Ideal.Quotient.mk p P) := fun P =>
    DFunLike.congr_fun (algHom_ext (f := aeval _) (g := (IsScalarTower.toAlgHom K (MvPolynomial ν K ⧸ p)
      (FractionRing (MvPolynomial ν K ⧸ p))).comp (Ideal.Quotient.mkₐ K p)) fun i => aeval_X _ i) P
  refine ⟨FractionRing (MvPolynomial ν K ⧸ p), inferInstance, inferInstance,
    fun i => algebraMap (MvPolynomial ν K ⧸ p) _ (Ideal.Quotient.mk p (X i)), Ideal.ext fun P => ?_, fun _ _ => ?_,
    fun F _ _ x hx => ?_⟩
  rotate_left
  · have : Countable (MvPolynomial ν K) := Cardinal.mk_le_aleph0_iff.1
      (cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have : Countable (MvPolynomial ν K ⧸ p) := Ideal.Quotient.mk_surjective.countable
    exact Cardinal.mk_le_aleph0_iff.1
      ((IsLocalization.cardinalMk_le (nonZeroDivisors (MvPolynomial ν K ⧸ p))).trans Cardinal.mk_le_aleph0)
  · have h1 : ∀ a ∈ p, (aeval x : MvPolynomial ν K →ₐ[K] F).toRingHom a = 0 := fun a ha => hx.ge ha
    exact ⟨IsFractionRing.lift (RingHom.lift_injective_of_ker_le_ideal p h1 hx.le), fun P =>
      (congrArg _ (e P)).trans (IsFractionRing.lift_algebraMap _ _)⟩
  · rw [colLeSpan, RingHom.mem_ker, e, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {τ : Type} [Algebra AlgebraicClosureCarrier K]

def ev (z : τ → K) (P : MvPolynomial (τ ⊕ δ) AlgebraicClosureCarrier) : MvPolynomial δ K := aeval (Sum.elim (C ∘ z) X) P

theorem aevalIdentity_609 [Algebra K L] [Algebra AlgebraicClosureCarrier L] [IsScalarTower AlgebraicClosureCarrier K L] (z : τ → K) (w : δ → L) (P : MvPolynomial (τ ⊕ δ) AlgebraicClosureCarrier) :
    aeval w (ev z P) = aeval (Sum.elim (algebraMap K L ∘ z) w) P :=
  DFunLike.congr_fun (algHom_ext (f := ((aeval w : MvPolynomial δ K →ₐ[K] L).restrictScalars AlgebraicClosureCarrier).comp (aeval (Sum.elim (C ∘ z) X)))
    (g := aeval _) fun i => by cases i <;> simp) P

theorem evalEqAeval_20 (z : τ → K) (u : δ → K) (P : MvPolynomial (τ ⊕ δ) AlgebraicClosureCarrier) : eval u (ev z P) = aeval (Sum.elim z u) P :=
  aevalIdentity_609 z u P

theorem totalDegreeBound_4 (z : τ → K) (P : MvPolynomial (τ ⊕ δ) AlgebraicClosureCarrier) : (ev z P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [ev, P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
  cases i <;> simp

def detNeAlgebraMap (i : M → τ) (j : ν → τ) : MvPolynomial τ AlgebraicClosureCarrier := ∑ m : M, monomial (Finsupp.single (i m) 1 + m.1.mapDomain j) 1

theorem aevalEqEval_57 (z : τ → K) (i : M → τ) (j : ν → τ) : aeval z (detNeAlgebraMap i j) = eval (z ∘ j) (natDegreeNeEval_2 (z ∘ i)) := by
  rw [detNeAlgebraMap, natDegreeNeEval_2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [monomial_single_add, ← rename_monomial, map_mul, aeval_rename, aeval_monomial, eval_monomial]
  simp
end poly

section pass
variable (mNePolynomial : MvPolynomialTotalDegreeCondition_3) {K L σ ι ν : Type} [Field K] [Field L] [Algebra AlgebraicClosureCarrier K] [Algebra AlgebraicClosureCarrier L] [Fintype σ] {g : ℕ}
  {M : Finset (ν →₀ ℕ)} {z : σ → L} {z' : σ → K}
include mNePolynomial

theorem matrixInProof_872 (c : card σ + card M + 2 ≤ g) (d : ∀ m ∈ M, m.degree < g) (i : M → σ) (j : ν → σ) : matrixInProof_9 (U 1 g) (detNeAlgebraMap i j) :=
  ((mNePolynomial AlgebraicClosureCarrier σ M g (by omega)).2.1 _ fun m => submoduleMonomial (by omega) (matrixInProof_268 (by omega)) (by
    have h1 : (m.1.mapDomain j).degree = m.1.degree :=
      Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
    have := d _ m.2
    rw [map_add, Finsupp.degree_single, h1]
    omega)).1

theorem starIdentity (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ AlgebraicClosureCarrier} (p : matrixInProof_9 g P) (q : matrixInProof_9 g Q) :
    matrixInProof_9 (U 1 g) (P + Q) ∧ matrixInProof_9 (U 1 g) (P * Q) := by
  simpa using (mNePolynomial AlgebraicClosureCarrier σ (Fin 2) g (by simpa using c)).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)

variable (h : subringInProof_5 (U 3 g) z z')
include h

theorem aevalIff_5 [Fintype ι] [Fintype ν] (c : card ι + card ν + card σ ≤ g) (i : ι → σ) (j : ν → σ) {A : MvPolynomial (ι ⊕ ν) AlgebraicClosureCarrier}
    (a : matrixInProof_9 g A) : aeval (Sum.elim (z ∘ i) (z ∘ j)) A = 0 ↔ aeval (Sum.elim (z' ∘ i) (z' ∘ j)) A = 0 := by
  have := h _ ((((mNePolynomial AlgebraicClosureCarrier (ι ⊕ ν) σ g (by simpa using c)).1 A a).2.2.2.2.1 (Sum.elim i j)).mono monotoneLe)
  rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim] at this

variable (c : card σ + card M + 2 ≤ g) (d : ∀ m ∈ M, m.degree < g)
include c d

theorem evalIff_6 (i : M → σ) (j : ν → σ) : eval (z ∘ j) (natDegreeNeEval_2 (z ∘ i)) = 0 ↔ eval (z' ∘ j) (natDegreeNeEval_2 (z' ∘ i)) = 0 := by
  have := h _ ((matrixInProof_872 mNePolynomial c d i j).mono monotoneLe)
  rwa [aevalEqEval_57, aevalEqEval_57] at this

theorem spanInsert (i i' : M → σ) (j : ν → σ) (l : σ) (e : eval (z ∘ j) (natDegreeNeEval_2 (z ∘ i)) * z l = eval (z ∘ j) (natDegreeNeEval_2 (z ∘ i'))) :
    eval (z' ∘ j) (natDegreeNeEval_2 (z' ∘ i)) * z' l = eval (z' ∘ j) (natDegreeNeEval_2 (z' ∘ i')) := by
  have g1 := xBound_3 1 g
  have g2 := xBound_3 1 (U 1 g)
  have p1 := (starIdentity mNePolynomial (by omega) (matrixInProof_872 mNePolynomial c d i j) (matrixMvPolynomial_2 (by omega) l)).2
  have p2 := (starIdentity mNePolynomial (by omega) (matrixInProof_872 mNePolynomial c d i' j) (matrixMvPolynomial_4 (by omega) (matrixInProof_176 (q := -1) (by simp; omega)))).2
  have := h _ ((starIdentity mNePolynomial (by omega) p1 p2).1.mono (matrixInProof_45 (matrixInProof_45 le_rfl le_rfl)))
  simp only [map_add, map_mul, aevalEqEval_57, aeval_X, map_intCast, Int.cast_neg, Int.cast_one, map_neg, map_one, mul_neg, mul_one,
    add_neg_eq_zero] at this
  exact this.1 e
end pass

section main
variable (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (coeffEqSign : SubringEqvCondition) {K L L' τ ι ν δ : Type} [Field K] [Field L] [Field L'] [Algebra AlgebraicClosureCarrier K] [IsAlgClosed K]
  [Algebra K L] [Algebra K L'] [Fintype τ] [Fintype ι] [Fintype ν] [Fintype δ] {g n : ℕ} {z z' : τ → K}
include coeffEqSign

theorem evalIdentity_38 (c : card τ + card δ ≤ g) (h : subringInProof_5 (U 9 g) z z') {P : MvPolynomial (τ ⊕ δ) AlgebraicClosureCarrier} (p : matrixInProof_9 g P) (e : ev z' P = 0) :
    ev z P = 0 := MvPolynomial.funext fun v => by
  obtain ⟨v', hvImpl⟩ := (coeffEqSign K τ δ g c inferInstance).1 K z z' v h
  rw [map_zero, evalEqAeval_20, hvImpl P p, ← evalEqAeval_20, e, map_zero]

include mNePolynomial
variable {T : Set (MvPolynomial (ι ⊕ ν) AlgebraicClosureCarrier)} {X X' : Set (ν → K)} {ξ : ν → L} {finiteIndexInProof : ν → L'}

theorem vanishingIdealEqIdeal (minimalPrimesInProof : UncountableLogDetCondition) [Uncountable K] {s : ℕ} {κ η : ι → K} (c : card ι + card ν ≤ s) (hT : ∀ A ∈ T, matrixInProof_9 s A)
    (hg : 9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) (h : subringInProof_5 (U 9 (U 9 (U 3 g))) κ η)
    (hX : ∀ x, x ∈ X ↔ ∀ A ∈ T, aeval (Sum.elim κ x) A = 0) (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) :
    (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0} : Ideal (MvPolynomial ν K)).IsPrime := by
  obtain ⟨c1, c2⟩ := (minimalPrimesInProof K ν ι s (by omega) inferInstance).1 {p | ∀ A ∈ T, aeval p A = 0} η inferInstance
    fun p p' e m A a => (e A (hT A a)).1 (m A a)
  simp only [mem_setOf_eq] at c1 c2
  generalize hI : (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0} : Ideal (MvPolynomial ν K)) = I at c1 c2
  have iffIdealMemSpanSingleton : ∀ P, P ∈ I ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim η x) A = 0) → eval x P = 0 := fun P => by
    simp only [← hI, mem_vanishingIdeal_iff, aeval_eq_eval, mem_setOf_eq]
  by_contra valuationIdentity_7
  have ex : ∀ q : I.minimalPrimes, ∃ f ∈ q.1, totalDegree f ≤ U 9 s ∧
      ∃ x, (∀ A ∈ T, aeval (Sum.elim η x) A = 0) ∧ eval x f ≠ 0 := fun q => by
    by_contra! n
    have l : q.1 ≤ I := (c2 q.1 (mem_insert_of_mem _ q.2)).1.le.trans (Ideal.span_le.2 fun f a => (iffIdealMemSpanSingleton f).2 (n f a.1 a.2))
    exact valuationIdentity_7 (le_antisymm l q.2.1.2 ▸ q.2.1.1)
  choose f f1 f2 x x1 x2Impl using ex
  have : Fintype I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at c1
  obtain ⟨M, e, d, he⟩ := box f f2
  have countableMvPolynomial : card M ≤ (U 9 s + 1) ^ s := (finrankLeNcard fun m hm => (d m hm).1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have countableAlgebraicNumbers : card (I.minimalPrimes × (M ⊕ ν)) ≤ U 9 s * ((U 9 s + 1) ^ s + s) := by
    rw [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul c1 (by omega)
  have g0Impl := xBound_3 9 s
  have g1 := xBound_3 3 g
  have g2 := xBound_3 9 (U 3 g)
  have d' : ∀ m ∈ M, m.degree < g := fun m hm => by have := (d m hm).1; omega
  obtain ⟨y, hy⟩ := (coeffEqSign K ι _ _ (by omega) inferInstance).1 K η κ
    (fun q : I.minimalPrimes × (M ⊕ ν) => Sum.elim (e q.1) (x q.1) q.2) h.symm
  have hy' := hy.normLeSingle g2
  have n0 : ∀ q, aeval ξ (natDegreeNeEval_2 fun m => y (q, .inl m)) ≠ 0 := fun q z0 => x2Impl q (by
    rw [← he]
    refine (evalIff_6 mNePolynomial hy' (by rw [Fintype.card_sum]; omega) d' (fun m => .inr (q, .inl m)) fun l => .inr (q, .inr l)).2 ?_
    exact (hξ _).1 z0 _ ((hX _).2 fun A a => (aevalIff_5 mNePolynomial hy' (by rw [Fintype.card_sum]; omega) .inl (fun l => .inr (q, .inr l))
      ((hT A a).mono (by omega))).1 (x1 q A a)))
  obtain ⟨v, v1, v2⟩ : ∃ v ∈ X, eval v (∏ q, natDegreeNeEval_2 fun m => y (q, .inl m)) ≠ 0 := by
    by_contra! n
    have := (hξ _).2 n
    rw [map_prod] at this
    exact Finset.prod_ne_zero_iff.2 (fun q _ => n0 q) this
  obtain ⟨v', hvImpl⟩ := (coeffEqSign K _ ν _ (by rw [Fintype.card_sum]; omega) inferInstance).1 K _ _ v hy.symm
  have r : ∏ q, f q ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 fun {q} m => Ideal.prod_mem q (Finset.mem_univ (⟨q, m⟩ : I.minimalPrimes)) (f1 ⟨q, m⟩)
  obtain ⟨k, r⟩ := r
  have r1 := (iffIdealMemSpanSingleton _).1 r v' fun A a => (aevalIff_5 mNePolynomial hvImpl (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (.inl ∘ .inl) .inr
    ((hT A a).mono (by omega))).1 ((hX v).1 v1 A a)
  rw [map_pow, map_prod] at r1
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 (pow_eq_zero_iff'.1 r1).1
  rw [← he] at hq
  rw [map_prod] at v2
  exact Finset.prod_ne_zero_iff.1 v2 q (Finset.mem_univ q) ((evalIff_6 mNePolynomial hvImpl (by rw [Fintype.card_sum, Fintype.card_sum]; omega) d'
    (fun m => .inl (.inr (q, .inl m))) .inr).2 hq)

theorem algebraicIndependentEqZero {M : Finset (ν →₀ ℕ)} {M' : Finset (Option δ →₀ ℕ)} (e : ι → τ) (i : Option (Option δ) → M → τ) (i' : M' → τ)
    (hT : ∀ A ∈ T, matrixInProof_9 g A) (d : ∀ m ∈ M, m.degree < g) (d' : ∀ m ∈ M', m.degree < g)
    (c : 3 * (card τ + card ι + card ν + card δ + card M + card M') + 9 ≤ g) (h : subringInProof_5 (U 9 (U 9 (U 3 g))) z z')
    (hX : ∀ x, x ∈ X ↔ ∀ A ∈ T, aeval (Sum.elim (z ∘ e) x) A = 0) (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0)
    (hX' : ∀ x, x ∈ X' ↔ ∀ A ∈ T, aeval (Sum.elim (z' ∘ e) x) A = 0) (hAevalIffEval : ∀ P, aeval finiteIndexInProof P = 0 ↔ ∀ x ∈ X', eval x P = 0)
    (b0Impl : aeval ξ (natDegreeNeEval_2 (z ∘ i none)) ≠ 0)
    (ind : AlgebraicIndependent K fun o => aeval ξ (natDegreeNeEval_2 (z ∘ i (some (some o)))) / aeval ξ (natDegreeNeEval_2 (z ∘ i none)))
    (hR : aeval (fun o => aeval ξ (natDegreeNeEval_2 (z ∘ i (some o))) / aeval ξ (natDegreeNeEval_2 (z ∘ i none))) (natDegreeNeEval_2 (z ∘ i')) = 0) :
    (AlgebraicIndependent K fun o => aeval finiteIndexInProof (natDegreeNeEval_2 (z' ∘ i (some (some o)))) / aeval finiteIndexInProof (natDegreeNeEval_2 (z' ∘ i none))) ∧
      aeval (fun o => aeval finiteIndexInProof (natDegreeNeEval_2 (z' ∘ i (some o))) / aeval finiteIndexInProof (natDegreeNeEval_2 (z' ∘ i none))) (natDegreeNeEval_2 (z' ∘ i')) = 0 := by
  have g1 := xBound_3 3 g
  have g2 := xBound_3 9 (U 3 g)
  have h' := h.normLeSingle (xBound_3 9 _)
  have b1Impl : aeval finiteIndexInProof (natDegreeNeEval_2 (z' ∘ i none)) ≠ 0 := fun n => b0Impl ((hξ _).2 fun y hy => by
    obtain ⟨x, hx⟩ := (coeffEqSign K τ ν _ (by omega) inferInstance).1 K z z' y h'
    exact (evalIff_6 mNePolynomial hx (by rw [Fintype.card_sum]; omega) d (.inl ∘ i none) .inr).2 ((hAevalIffEval _).1 n x ((hX' x).2 fun A a =>
      (aevalIff_5 mNePolynomial hx (by rw [Fintype.card_sum]; omega) (.inl ∘ e) .inr (hT A a)).1 ((hX y).1 hy A a))))
  refine ⟨algebraicIndependent_iff.2 fun P' p0 => by_contra fun n => ?_, (totalDegreeEqAeval hAevalIffEval _ b1Impl _).2 fun x x1 x2Impl => ?_⟩
  · let _ : Algebra AlgebraicClosureCarrier L := ((algebraMap K L).comp (algebraMap AlgebraicClosureCarrier K)).toAlgebra
    have : IsScalarTower AlgebraicClosureCarrier K L := .of_algebraMap_eq fun _ => rfl
    have singleMembership : {P : MvPolynomial (τ ⊕ δ) AlgebraicClosureCarrier | matrixInProof_9 (U 9 (U 3 g)) P ∧ ev z' P ≠ 0}.Finite := (finite_of_encard_le_coe
      (mNePolynomial AlgebraicClosureCarrier (τ ⊕ δ) Empty (U 9 (U 3 g)) (by simp; omega)).2.2.2.1).subset fun P p => p.1
    obtain ⟨u, hu⟩ : ∃ u, eval u (P' * ∏ P ∈ singleMembership.toFinset, ev z' P) ≠ 0 := by
      by_contra! m
      exact mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun P p => (singleMembership.mem_toFinset.1 p).2)
        (MvPolynomial.funext fun u => by rw [m u, map_zero])
    rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hu
    obtain ⟨x, hx⟩ := (coeffEqSign K (τ ⊕ δ) ν (U 3 g) (by rw [Fintype.card_sum]; omega) inferInstance).1 L
      (Sum.elim (algebraMap K L ∘ z) fun o => aeval ξ (natDegreeNeEval_2 (z ∘ i (some (some o)))) / aeval ξ (natDegreeNeEval_2 (z ∘ i none)))
      (Sum.elim z' u) ξ fun P p => by
        rw [← aevalIdentity_609, ← evalEqAeval_20]
        refine ⟨fun a => ?_, fun a => ?_⟩
        · rw [evalIdentity_38 coeffEqSign (by omega) h.symm p (algebraicIndependent_iff.1 ind _ a), map_zero]
        · rw [evalIdentity_38 coeffEqSign (by omega) h p (by_contra fun b => hu.2 P (singleMembership.mem_toFinset.2 ⟨p, b⟩) a), map_zero]
    have c1 : card ((τ ⊕ δ) ⊕ ν) + card M + 2 ≤ g := by rw [Fintype.card_sum, Fintype.card_sum]; omega
    have x1 : x ∈ X' := (hX' x).2 fun A a => (aevalIff_5 mNePolynomial hx (by rw [Fintype.card_sum, Fintype.card_sum]; omega)
      (.inl ∘ .inl ∘ e) .inr (hT A a)).1 ((aevalIdentity_609 (z ∘ e) ξ A).symm.trans ((hξ _).2 fun y hy =>
        (evalEqAeval_20 _ y A).trans ((hX y).1 hy A a)))
    have x2Impl : eval x (natDegreeNeEval_2 (z' ∘ i none)) ≠ 0 := fun a =>
      b0Impl ((aevalEqEval_43 ξ _).trans ((evalIff_6 mNePolynomial hx c1 d (.inl ∘ .inl ∘ i none) .inr).2 a))
    have powBoundInProof_2 := (totalDegreeEqAeval hAevalIffEval (fun o => natDegreeNeEval_2 (z' ∘ i (some (some o)))) b1Impl P').1 p0 x x1 x2Impl
    refine hu.1 (Eq.trans (congrArg (fun v => eval v P') (_root_.funext fun o => ?_)) powBoundInProof_2)
    refine eq_div_of_mul_eq x2Impl ((mul_comm _ _).trans
      (spanInsert mNePolynomial hx c1 d (.inl ∘ .inl ∘ i none) (.inl ∘ .inl ∘ i (some (some o))) .inr (.inl (.inr o)) ?_))
    exact (congrArg (· * _) (aevalEqEval_43 ξ _).symm).trans ((mul_div_cancel₀ _ b0Impl).trans (aevalEqEval_43 ξ _))
  · obtain ⟨y, hy⟩ := (coeffEqSign K τ (ν ⊕ Option δ) _ (by simp; omega) inferInstance).1 K z' z
      (Sum.elim x fun o => eval x (natDegreeNeEval_2 (z' ∘ i (some o))) / eval x (natDegreeNeEval_2 (z' ∘ i none))) h'.symm
    have c0 : card (τ ⊕ ν ⊕ Option δ) = card τ + (card ν + (card δ + 1)) := by simp
    have y1Impl : y ∘ .inl ∈ X := (hX _).2 fun A a => (aevalIff_5 mNePolynomial hy (by omega) (.inl ∘ e) (.inr ∘ .inl) (hT A a)).1 ((hX' x).1 x1 A a)
    have y2 : eval (y ∘ .inl) (natDegreeNeEval_2 (z ∘ i none)) ≠ 0 := fun a =>
      x2Impl ((evalIff_6 mNePolynomial hy (by omega) d (.inl ∘ i none) (.inr ∘ .inl)).2 a)
    have hRLeY := (totalDegreeEqAeval hξ (fun o => natDegreeNeEval_2 (z ∘ i (some o))) b0Impl _).1 hR _ y1Impl y2
    refine (evalIff_6 mNePolynomial hy (by omega) d' (.inl ∘ i') (.inr ∘ .inr)).2
      (Eq.trans (congrArg (fun v => eval v (natDegreeNeEval_2 (z ∘ i'))) (_root_.funext fun o => ?_)) hRLeY)
    exact eq_div_of_mul_eq y2 ((mul_comm _ _).trans (spanInsert mNePolynomial hy (by omega) d (.inl ∘ i none) (.inl ∘ i (some o)) (.inr ∘ .inl)
      (.inr (.inr o)) (mul_div_cancel₀ _ x2Impl)))
end main

theorem elimBound_3 (cmp : IntermediateFieldGeneralType) (idsInProof : SubringIdealCondition) {K ι π : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype ι] [Fintype π] [Countable AlgebraicClosureCarrier]
    (emb : ∀ (k E : Type) [Field k] [Countable k] [Field E] [Algebra k E] [Algebra k K] [Countable E], Nonempty (E →ₐ[k] K))
    {G : ℕ} {κ η : ι → K} (c : π → K) (hG : 2 * card ι + card π + 2 ≤ G) (hη : MatrixSymCondition G η) (h : subgroupInProof_4 (U 35 (U 20 G)) (colLeSpan AlgebraicClosureCarrier η) κ) :
    ∃ c', subringInProof_5 G (Sum.elim κ c) (Sum.elim η c') ∧ colLeSpan AlgebraicClosureCarrier (Sum.elim η c') ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim κ c) := by
  obtain ⟨p, pp, p1, p2, p3Impl⟩ := cmp K (ι ⊕ π) Empty G (by simp; omega) {z | subringInProof_5 G (Sum.elim κ c) z} (Sum.elim κ c)
    (fun z z' a b => subringInProof_5.trans b a) fun _ _ => Iff.rfl
  obtain ⟨E, _, _, ζ, rfl, addBound_2, -⟩ := mvPolynomialIdentity_8 p
  have := addBound_2 inferInstance inferInstance
  have key : ∀ φ : E →ₐ[AlgebraicClosureCarrier] K, colLeSpan AlgebraicClosureCarrier (φ ∘ ζ) = colLeSpan AlgebraicClosureCarrier ζ := fun φ => comapIdentity_7 φ ζ
  have g1 := xBound_3 20 G
  have e : colLeSpan AlgebraicClosureCarrier (ζ ∘ Sum.inl) = colLeSpan AlgebraicClosureCarrier η := by
    refine le_antisymm (((idsInProof E (ι ⊕ π) ι (U 20 G) (by simp; omega)).1 ζ (ζ ∘ Sum.inl) ⟨by simp; omega, p1⟩
      fun l => subringInProof_160 ζ (by omega) _).2.le fun P a b => h.2 P b ?_) (hη.2.le fun P a b => ?_)
    · exact (aeval_rename Sum.inl (Sum.elim κ c) P).symm.trans (p2 ((aeval_rename Sum.inl ζ P).trans a))
    · obtain ⟨φ⟩ := emb AlgebraicClosureCarrier E
      have s := p3Impl _ (key φ ▸ subgroupInProof_4.self (φ ∘ ζ)) _ (b.supportEqAlgebraMap (by omega) Sum.inl_injective)
      exact (aeval_rename Sum.inl ζ P).symm.trans ((key φ).le (s.1 ((aeval_rename Sum.inl (Sum.elim κ c) P).trans (h.1 a))))
  have : (colLeSpan AlgebraicClosureCarrier η).IsPrime := RingHom.ker_isPrime _
  obtain ⟨k, _, _, θ, -, matrixInProof_23, natDegreeEqQ⟩ := mvPolynomialIdentity_8 (colLeSpan AlgebraicClosureCarrier η)
  have := matrixInProof_23 inferInstance inferInstance
  obtain ⟨φ₁, h₁⟩ := natDegreeEqQ E _ e
  obtain ⟨φ₂, h₂⟩ := natDegreeEqQ K η rfl
  let _ := φ₁.toAlgebra
  let _ := φ₂.toAlgebra
  obtain ⟨ψ⟩ := emb k E
  have hψ : ∀ P : MvPolynomial ι AlgebraicClosureCarrier, ψ (aeval (ζ ∘ Sum.inl) P) = aeval η P := fun P => by
    rw [← h₁, ← h₂]
    exact ψ.commutes _
  let φ : E →ₐ[AlgebraicClosureCarrier] K := ⟨ψ.toRingHom, fun a => by simpa using hψ (C a)⟩
  have e2 : Sum.elim η (φ ∘ ζ ∘ Sum.inr) = φ ∘ ζ := _root_.funext fun o => by
    cases o with
    | inl i => exact ((aeval_X η i).symm.trans (hψ (X i)).symm).trans (congrArg ψ (aeval_X _ i))
    | inr i => rfl
  refine ⟨φ ∘ ζ ∘ Sum.inr, ?_⟩
  rw [e2, key]
  exact ⟨p3Impl _ (key φ ▸ subgroupInProof_4.self (φ ∘ ζ)), p2⟩

end UniformPoints.AllUncountableTheory.Y
