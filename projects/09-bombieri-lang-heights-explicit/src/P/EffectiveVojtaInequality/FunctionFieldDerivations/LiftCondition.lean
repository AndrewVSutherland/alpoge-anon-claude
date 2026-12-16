module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.IntermediateField
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.IntermediateFieldAdjoin
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff supportCoeffBound_2 supportCoeffIdentity supportCoeffEqOne supportCoeffLeNatAbs)
open Arithmetic.V.MvPolynomialPolynomialRootClsData (derivationIdentity_60 derivationMemIntermediateField intermediateFieldAdjoin_12)

private theorem bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := bLePow_3 hG k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem powBoundInProof_321 {G : ℕ → ℕ} (hG : ValuationCondition G) {n t : ℕ} (hn : n ≤ t) : (n + 1) * t ≤ G t :=
  calc (n + 1) * t ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G t := hG.2 t

private theorem boundedDegree {σ : Type} {h h' : ℕ} {P : MvPolynomial σ ℤ} (hh : h ≤ h')
    (hP : Bounded h P) : Bounded h' P :=
  ⟨hP.1.trans hh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ}
    (hh : h ≤ h') (hx : AlgOfSize h y x) : AlgOfSize h' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree hh hb, he⟩

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (h : ℕ) : Bounded h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (h : ℕ) : Bounded h (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by
    change supportCoeff (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [supportCoeffEqOne]
    exact Nat.one_le_two_pow⟩

private theorem boundedDegree_5 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded h P) :
    Bounded h (-P) :=
  ⟨by rw [totalDegree_neg]; exact hP.1, by change supportCoeff (-P) ≤ 2 ^ h; rw [supportCoeffIdentity]; exact hP.2⟩

private theorem boundedDegree_3 {σ : Type} {h h' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded h P)
    (hQ : Bounded h' Q) : Bounded (h + h') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem boundedDegreeMembership_3 {σ κ : Type} {h : ℕ} (s : Finset κ) (b : κ → MvPolynomial σ ℤ)
    (hb : ∀ i ∈ s, Bounded h (b i)) : Bounded (s.card * h) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact boundedDegreeMvPolynomial_2 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact boundedDegree_3 (hb j (Finset.mem_insert_self j s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem boundedDegree_4 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded h P) (k : ℕ) :
    Bounded (k * h) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact boundedDegreeMvPolynomial_2 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact boundedDegree_3 ih hP

private theorem boundedDegreeMvPolynomial_8 {σ : Type} (i : σ) {j h : ℕ} (hj : j ≤ h) :
    Bounded h (X i ^ j : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X_pow]; exact hj, by
    change supportCoeff (X i ^ j : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [X_pow_eq_monomial, supportCoeffLeNatAbs]; exact Nat.one_le_two_pow⟩

private theorem boundedDegree_7 {σ : Type} {h h' : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (hh : h ≤ h') (ha : NatDegreeBoundedDegreeCondition h a) : NatDegreeBoundedDegreeCondition h' a :=
  ⟨ha.1.trans hh, fun k => boundedDegree hh (ha.2 k)⟩

private theorem polynomialIdentity_38 {R : Type} [Semiring R] {d : ℕ} (f : Fin d → R) (n : ℕ) :
    (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < d then f ⟨n, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e.symm) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    have := i.2
    omega

private theorem polynomialInProof_54 {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ) (hd : d ≤ h)
    (hf : ∀ i, Bounded h (f i)) :
    NatDegreeBoundedDegreeCondition h (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (i.2.le.trans hd), fun k => ?_⟩
  rw [polynomialIdentity_38]
  split_ifs
  exacts [hf _, boundedDegreeMvPolynomial_3 h]

private theorem polynomialInProof_100 {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ)
    (hd : d ≤ h) (hf : ∀ i, Bounded h (f i)) :
    NatDegreeBoundedDegreeCondition h
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (polynomialInProof_54 f hd hf).1),
    fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; exact hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, polynomialIdentity_38]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · simpa [hlt.ne, hlt] using boundedDegree_5 (hf ⟨k, hlt⟩)
  · simpa using boundedDegreeMvPolynomial_2 (σ := σ) h
  · simpa [hgt.ne', not_lt.2 hgt.le] using boundedDegreeMvPolynomial_3 (σ := σ) h

private theorem mvPolynomialEqAlgebraMap {K σ : Type} [Field K] (v : σ → K) {d h : ℕ}
    (e : Fin d → K) (he : ∀ j, QuotOfSize h v (e j)) :
    ∃ (q : MvPolynomial σ ℤ) (N : Fin d → MvPolynomial σ ℤ),
      Bounded ((d + 1) * h) q ∧ (∀ j, Bounded ((d + 1) * h) (N j)) ∧ aeval v q ≠ 0 ∧
      ∀ j, aeval v q * e j = aeval v (N j) := by
  classical
  choose α β hα hβ filterInProof_54 hαβ using he
  refine ⟨∏ i, β i, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have hprodImpl := boundedDegreeMembership_3 Finset.univ β fun i _ => hβ i
    rw [Finset.card_univ, Fintype.card_fin] at hprodImpl
    exact boundedDegree (Nat.mul_le_mul_right _ (Nat.le_succ d)) hprodImpl
  · refine boundedDegree ?_
      (boundedDegree_3 (hα j) (boundedDegreeMembership_3 (Finset.univ.erase j) β fun i _ => hβ i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    calc h + (d - 1) * h ≤ h + d * h := by gcongr; exact Nat.sub_le d 1
      _ = (d + 1) * h := by ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => filterInProof_54 i
  · simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval v (β i)) (Finset.mem_univ j), ← hαβ j]
    ring

private theorem submoduleMembership_19 {L K : Type} [Field L] [Field K] [Algebra L K] {θ : K}
    (hint : IsIntegral L θ) (htop : IntermediateField.adjoin L {θ} = ⊤) {n : ℕ}
    (hn : (minpoly L θ).natDegree ≤ n) (x : K) :
    x ∈ Submodule.span L (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
  have hx : x ∈ IntermediateField.adjoin L {θ} := by rw [htop]; exact IntermediateField.mem_top
  have hx' : x ∈ Algebra.adjoin L {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx'
  have hmonImpl := minpoly.monic hint
  have hNeInProof : minpoly L θ ≠ 1 := fun h1 => by
    have := minpoly.natDegree_pos hint
    rw [h1, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hlt : (p %ₘ minpoly L θ).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p hmonImpl hNeInProof).trans_le hn
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L θ),
    Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem algOfSizeEmptyElim_2 {G : ℕ → ℕ} (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {h j : ℕ} {θ : E.K}
    (hθ : AlgOfSize h E.y θ) (hj : j ≤ h) : AlgOfSize (G h) E.y (θ ^ j) :=
  (hR E h Unit).1 (fun _ => θ) _ (fun _ => hθ)
    ⟨X () ^ j, 1, boundedDegreeMvPolynomial_8 () hj, boundedDegreeMvPolynomial_2 h, by simp, by simp⟩

private theorem algOfSizeAeval {G : ℕ → ℕ} (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {σ : Type}
    (v : σ → E.K) {h : ℕ} (hvImpl : ∀ i, AlgOfSize h E.y (v i)) {q : MvPolynomial σ ℤ}
    (hq : Bounded h q) :
    AlgOfSize (G h) E.y (aeval v q) :=
  (hR E h σ).1 v _ hvImpl ⟨q, 1, hq, boundedDegreeMvPolynomial_2 h, by simp, by simp⟩

theorem liftCondition_3 : LiftCondition_29 := by
  intro G G' hGG' bGt g X τ γ ι _ _ _ y c w hS
  obtain ⟨phiInProof_4, toSInProof, -, -, quotInProof_4, spanInProof_20, -, -, -, -, -, coeToRingHomInProof_2⟩ := bGt
  have hG := hGG'.1
  have hle : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (powBoundInProof_6 hG hk le_rfl).trans (hGG'.2 b)
  have hgk : ∀ k, g ≤ G^[k] g := fun k => bLePow_3 hG k g
  have hstepImpl : ∀ {i j : ℕ} (b : ℕ), i ≤ j → G^[i] b ≤ G^[j] b := fun b hij =>
    powBoundInProof_6 hG hij le_rfl
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, τ, y, hS.indep⟩
  let v : γ ⊕ Fin X.s → X.K := Sum.elim c X.T
  have hcard := hS.card_le
  have hAlgOfSizeIdentity_4 : ∀ i, AlgOfSize g y (v i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have hFamIdentity_17 : ∀ h, g ≤ h → E.FamImpl h v := fun h hgh =>
    ⟨by change Fintype.card τ ≤ h; omega, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => algOfSize hgh (hAlgOfSizeIdentity_4 i)⟩
  have hfin : FiniteDimensional (gen v) X.K := intermediateFieldAdjoin_12 X γ c hS.base
  obtain ⟨germInProof_16, -, hLeTransIdentity_21, hLeRfl_3, starRingEndInProof_7, intermediateFieldAdjoin_55⟩ := coeToRingHomInProof_2 E g (γ ⊕ Fin X.s) ι v w (hFamIdentity_17 g le_rfl)
    ⟨by change Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩
    fun l => IsAlgebraic.of_finite (gen v) (w l)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly (gen v) germInProof_16).natDegree = d := ⟨_, rfl⟩
  rw [hd] at starRingEndInProof_7
  have hIsIntegralIdentity_23 : IsIntegral (gen v) germInProof_16 := hLeRfl_3.isIntegral
  have hIntermediateFieldEqTop_21 : IntermediateField.adjoin (gen v) {germInProof_16} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : gen (Sum.elim c w) ≤ (IntermediateField.adjoin (gen v) {germInProof_16}).restrictScalars ℚ := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨j | l, rfl⟩
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (gen v) {germInProof_16})
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl j, rfl⟩⟩ : gen v)
      · exact intermediateFieldAdjoin_55 l
    exact hsub (by rw [hS.top]; exact IntermediateField.mem_top)
  have hd₂ : d ≤ G^[2] g := starRingEndInProof_7.trans (hstepImpl (i := 1) g (by norm_num))
  have hSystemIdentity : ∀ j ≤ d, AlgOfSize (G^[2] g) y (germInProof_16 ^ j) := fun j hj =>
    algOfSizeEmptyElim_2 toSInProof E hLeTransIdentity_21 (hj.trans starRingEndInProof_7)
  obtain ⟨a, ha, hdec⟩ := spanInProof_20 E (G^[2] g) (γ ⊕ Fin X.s) (Fin d) v (fun j : Fin d => germInProof_16 ^ (j : ℕ))
    (germInProof_16 ^ d) (hFamIdentity_17 _ (hgk 2))
    ⟨by change Fintype.card τ ≤ _; have := hgk 2; omega, by rw [Fintype.card_fin]; exact hd₂,
      fun j => hSystemIdentity j j.2.le⟩
    (hSystemIdentity d le_rfl) (submoduleMembership_19 hIsIntegralIdentity_23 hIntermediateFieldEqTop_21 hd.le _)
  have hQuotOfSizeIdentity_4 : ∀ j, QuotOfSize (G^[4] g) v (a j) := fun j =>
    quotInProof_4 E (G^[3] g) _ v (a j) (hFamIdentity_17 _ (hgk 3)) (ha j).2 (ha j).1
  obtain ⟨q₀, N, hq₀, hN, hSubalgebraNePowNeZero, hHGG_20⟩ := mvPolynomialEqAlgebraMap v a hQuotOfSizeIdentity_4
  have hPowEqHstep : d ≤ G^[4] g := hd₂.trans (hstepImpl g (by norm_num))
  have h₅ : (d + 1) * G^[4] g ≤ G^[5] g :=
    (powBoundInProof_321 hG hPowEqHstep).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have h₆ : (d + 1) * G^[5] g ≤ G^[6] g :=
    (powBoundInProof_321 hG (hPowEqHstep.trans (hstepImpl g (by norm_num)))).trans_eq
      (Function.iterate_succ_apply' G 5 g).symm
  obtain ⟨ϑ, hValuePos_4⟩ : ∃ ϑ, ϑ = aeval v q₀ * germInProof_16 := ⟨_, rfl⟩
  obtain ⟨f, hfdefImpl⟩ : ∃ f : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      f = fun k => N k * q₀ ^ (d - 1 - k) := ⟨_, rfl⟩
  have hf : ∀ k, Bounded (G^[6] g) (f k) := fun k => by
    rw [hfdefImpl]
    refine boundedDegree ?_ (boundedDegree_3 (hN k) (boundedDegree_4 hq₀ (d - 1 - k)))
    calc (d + 1) * G^[4] g + (d - 1 - k) * ((d + 1) * G^[4] g) ≤ G^[5] g + d * G^[5] g :=
          add_le_add h₅ (Nat.mul_le_mul (by omega) h₅)
      _ = (d + 1) * G^[5] g := by ring
      _ ≤ G^[6] g := h₆
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have hMonicEqPolynomial_2 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt f)
  have hNatDegreeIdentity : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f),
      Polynomial.degree_X_pow]
  have hsizeInProof_2 : NatDegreeBoundedDegreeCondition (G^[6] g) W :=
    hW ▸ polynomialInProof_100 f (hPowEqHstep.trans ((hstepImpl g (by norm_num)))) hf
  have oneLeExpExp : evalDerivation c X.T ϑ W = 0 := by
    simp only [evalDerivation, hW, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [sub_eq_zero, hValuePos_4, mul_pow, hdec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : aeval v q₀ ^ d = aeval v q₀ ^ (d - 1 - k) * aeval v q₀ * aeval v q₀ ^ (k : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change _ = aeval v (f k) * _
    rw [hfdefImpl, map_mul, map_pow, ← hHGG_20 k, mul_pow, hk]
    ring
  have hbL : (aeval v q₀)⁻¹ ∈ gen v := inv_mem (derivationMemIntermediateField c X.T q₀)
  have htop : IntermediateField.adjoin (gen v) {ϑ} = ⊤ := by
    rw [eq_top_iff, ← hIntermediateFieldEqTop_21, IntermediateField.adjoin_simple_le_iff]
    have hAlgebraMapIdentity_213 : germInProof_16 = algebraMap (gen v) X.K ⟨_, hbL⟩ * ϑ := by
      change germInProof_16 = (aeval v q₀)⁻¹ * ϑ
      rw [hValuePos_4, ← mul_assoc, inv_mul_cancel₀ hSubalgebraNePowNeZero, one_mul]
    rw [hAlgebraMapIdentity_213]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ ϑ)
  have hint : IsIntegral (gen v) ϑ := IsIntegral.of_finite (gen v) ϑ
  have hdegImpl : (minpoly (gen v) ϑ).natDegree = d := by
    rw [← hd, ← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank hIsIntegralIdentity_23,
      htop, hIntermediateFieldEqTop_21]
  have hDegreeEqMinpoly : W.degree = (minpoly (gen v) ϑ).degree := by
    rw [hNatDegreeIdentity, Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdegImpl]
  have hminImpl : MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c X.T ϑ W := by
    intro p hp hpdegInProof_2 k
    have hplImpl : p.map (derivationInProof_2 c X.T) ∈ Polynomial.lifts (algebraMap (gen v) X.K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, derivationMemIntermediateField c X.T _⟩, rfl⟩
    obtain ⟨lieInProof_7, hpL⟩ := (Polynomial.mem_lifts _).1 hplImpl
    rw [← Polynomial.coeff_map, ← hpL]
    by_cases h0 : lieInProof_7 = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have hRenameInl : Polynomial.aeval ϑ lieInProof_7 = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpL, ← derivationIdentity_60, hpdegInProof_2]
      have hle' := minpoly.degree_le_of_ne_zero (gen v) ϑ h0 hRenameInl
      have h1 : lieInProof_7.degree ≤ p.degree := by
        rw [← Polynomial.degree_map lieInProof_7 (algebraMap (gen v) X.K), hpL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle'.trans_lt (h1.trans_lt (hp.trans_eq hDegreeEqMinpoly)))
  have hderImpl : evalDerivation c X.T ϑ (Polynomial.derivative W) ≠ 0 := by
    intro hderImpl
    have hpos : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero hMonicEqPolynomial_2 h, derivationIdentity_60,
          Polynomial.map_one, Polynomial.eval_one] at oneLeExpExp
        exact one_ne_zero oneLeExpExp
      · exact h
    have h := hminImpl _ (Polynomial.degree_derivative_lt hMonicEqPolynomial_2.ne_zero) hderImpl (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, hMonicEqPolynomial_2.coeff_natDegree, map_mul,
      map_one, one_mul, map_add, map_natCast, map_one] at h
    exact (Nat.cast_add_one_ne_zero (W.natDegree - 1)) h
  have hAlgOfSizeEqBy_21 : AlgOfSize (G^[7] g) y ϑ := by
    have hb : AlgOfSize (G^[6] g) y (aeval v q₀) :=
      algOfSizeAeval toSInProof E v (fun i => algOfSize (hgk 5) (hAlgOfSizeIdentity_4 i)) (boundedDegree h₅ hq₀)
    rw [hValuePos_4]
    exact (phiInProof_4 E (G^[6] g) _ _ hb (algOfSize (hstepImpl (i := 1) g (by norm_num)) hLeTransIdentity_21)).2.1
  have hPowEqHstep_5 : d ≤ G^[7] g := hPowEqHstep.trans (hstepImpl g (by norm_num))
  have hpowImpl : ∀ j < d, AlgOfSize (G^[8] g) y (ϑ ^ j) := fun j hj =>
    algOfSizeEmptyElim_2 toSInProof E hAlgOfSizeEqBy_21 (hj.le.trans hPowEqHstep_5)
  refine ⟨ϑ, W, algOfSize (hle 7 (by norm_num) g) hAlgOfSizeEqBy_21,
    boundedDegree_7 (hle 6 (by norm_num) g) hsizeInProof_2, hMonicEqPolynomial_2, oneLeExpExp, hderImpl, hminImpl, ?_⟩
  intro g' hg' x hx
  have hgg : ∀ k, G^[k] g ≤ G^[k] g' := fun k => powBoundInProof_6 hG le_rfl hg'
  have hPowIdentity_579 : ∀ k, g' ≤ G^[k] g' := fun k => bLePow_3 hG k g'
  have hPowEqHstep_4 : d ≤ G^[8] g' := hPowEqHstep_5.trans ((hstepImpl g (by norm_num)).trans (hgg 8))
  obtain ⟨e, he, hXEqLam⟩ := spanInProof_20 E (G^[8] g') (γ ⊕ Fin X.s) (Fin d) v
    (fun j : Fin d => ϑ ^ (j : ℕ)) x
    (hFamIdentity_17 _ (hg'.trans (hPowIdentity_579 8)))
    ⟨by change Fintype.card τ ≤ _; have := hPowIdentity_579 8; omega, by rw [Fintype.card_fin]; exact hPowEqHstep_4,
      fun j => algOfSize (hgg 8) (hpowImpl j j.2)⟩
    (algOfSize (hPowIdentity_579 8) hx) (submoduleMembership_19 hint htop hdegImpl.le x)
  have hquot : ∀ j, QuotOfSize (G^[10] g') v (e j) := fun j =>
    quotInProof_4 E (G^[9] g') _ v (e j) (hFamIdentity_17 _ (hg'.trans (hPowIdentity_579 9))) (he j).2 (he j).1
  obtain ⟨q, N', hq, hN', hPolynomialDistinct_2, hFactorialIdentity_7⟩ := mvPolynomialEqAlgebraMap v e hquot
  have hPowEqHstep_3 : d ≤ G^[10] g' := hPowEqHstep_4.trans (hstepImpl g' (by norm_num))
  have h₁₁ : (d + 1) * G^[10] g' ≤ G^[11] g' :=
    (powBoundInProof_321 hG hPowEqHstep_3).trans_eq (Function.iterate_succ_apply' G 10 g').symm
  refine ⟨q, ∑ k : Fin d, Polynomial.C (N' k) * Polynomial.X ^ (k : ℕ),
    boundedDegree (h₁₁.trans (hle 11 (by norm_num) g')) hq,
    boundedDegree_7 (hle 11 (by norm_num) g')
      (polynomialInProof_54 N' (hPowEqHstep_3.trans (hstepImpl g' (by norm_num))) fun k => boundedDegree h₁₁ (hN' k)),
    hPolynomialDistinct_2, ?_⟩
  rw [hXEqLam, Finset.mul_sum]
  simp only [evalDerivation, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ϑ ^ (k : ℕ)) (hFactorialIdentity_7 k)

end Arithmetic.V.EffectiveForm.Field
