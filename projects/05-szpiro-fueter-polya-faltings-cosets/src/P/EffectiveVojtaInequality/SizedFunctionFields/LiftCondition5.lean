module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.FiniteGenerator
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff powLePowRightTotalDegreeNeg supportCoeffBound supportCoeffBound_5 supportCoeffBound_2
  supportCoeffLeNatAbs monomialLeSum)
open Fintype (card)

private theorem powBoundInProof_49 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem mulLePow_108 (b : ℕ) : 6 * b ≤ (b + 2) ^ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h <;> nlinarith

private theorem addLePow_106 {a b s : ℕ} (ha : a ≤ b) (hs : s ≤ b) :
    a * s + 3 * a + 3 ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem addLePow_170 {s n g : ℕ} (hs : s ≤ g) (hn : n ≤ g) :
    1 + (s + 1) * n ≤ (g + 2) ^ 2 := by
  nlinarith

private theorem addLePow_254 {a b : ℕ} (h : a ≤ b) : b + a * b ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem strictMonoEqUniv {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    ∃ L : ℕ → ℕ, L 0 = g ∧ (∀ k, L (k + 1) = G (L k)) ∧ Monotone L ∧ L 10 ≤ G' g := by
  have hidImpl : id ≤ G := fun b => by
    have := powBoundInProof_49 h.1 b
    simp only [id]
    nlinarith
  refine ⟨fun k => G^[k] g, rfl, fun k => Function.iterate_succ_apply' G k g,
    fun i j hij => Function.monotone_iterate_of_id_le hidImpl hij g, ?_⟩
  exact (Function.monotone_iterate_of_id_le hidImpl (by norm_num : 10 ≤ 99) g).trans (h.2 g)

private theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded a P)
    (hab : a ≤ b) : Bounded b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private theorem boundedDegree_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBoundedDegreeCondition a q) (hab : a ≤ b) : NatDegreeBoundedDegreeCondition b q :=
  ⟨h.1.trans hab, fun k => boundedDegree (h.2 k) hab⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : AlgOfSize a y x) (hab : a ≤ b) : AlgOfSize b y x :=
  let ⟨H, h0, hH, hx⟩ := h
  ⟨H, h0, boundedDegree hH hab, hx⟩

private theorem SizedImpl.mono {g g' : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : SizedImpl g X y c w)
    (hg : g ≤ g') : SizedImpl g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize (h.size.1 j) hg,
    fun l => algOfSize (h.size.2.1 l) hg, fun i => algOfSize (h.size.2.2 i) hg⟩

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (b : ℕ) : Bounded b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem boundedDegreeMvPolynomial_4 {σ : Type} {b : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ b) :
    Bounded b (C m : MvPolynomial σ ℤ) := by
  change MatrixDerivationCondition 2 b _
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, supportCoeffLeNatAbs]
  exact h

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (b : ℕ) : Bounded b (1 : MvPolynomial σ ℤ) := by
  have h := boundedDegreeMvPolynomial_4 (σ := σ) (b := b) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [map_one] at h

private theorem boundedDegreeMembership_3 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {b : ℕ}
    (h : ∀ i ∈ s, Bounded b (f i)) : Bounded (s.card * b) (∏ i ∈ s, f i) := by
  change MatrixDerivationCondition 2 _ _
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (supportCoeffBound_5 _ _).trans ?_⟩
  · exact (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1).trans_eq (smul_eq_mul _ _)
  · calc ∏ i ∈ s, supportCoeff (f i) ≤ ∏ _i ∈ s, 2 ^ b := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * b) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem polynomialInProof_88 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    {r : MvPolynomial σ ℤ} (hp : NatDegreeBoundedDegreeCondition a p) (hr : Bounded b r) :
    NatDegreeBoundedDegreeCondition (a + b) (p * Polynomial.C r) :=
  ⟨(Polynomial.natDegree_mul_C_le _ _).trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_mul_C]
    exact (powLePowRightTotalDegreeNeg σ 2 a b _ _ le_rfl).2.2.2.1 (hp.2 k) hr⟩

private theorem polynomialInProof_9 {σ : Type} {b : ℕ} {r : MvPolynomial σ ℤ} (hr : Bounded b r) :
    NatDegreeBoundedDegreeCondition b (Polynomial.C r) :=
  ⟨by simp, fun k => by
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hr, boundedDegreeMvPolynomial_3 b]⟩

private theorem polynomialDerivative {σ : Type} {b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBoundedDegreeCondition b q) : NatDegreeBoundedDegreeCondition (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := h.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h0 : q.coeff (n + 1) = 0
  · rw [h0, zero_mul]
    exact boundedDegreeMvPolynomial_3 _
  · have hn : n + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h0).trans h.1
    have hc : ((n : MvPolynomial σ ℤ) + 1) = C ((n + 1 : ℕ) : ℤ) := by simp
    rw [hc, two_mul]
    exact (powLePowRightTotalDegreeNeg σ 2 b b _ _ le_rfl).2.2.2.1 (h.2 (n + 1))
      (boundedDegreeMvPolynomial_4 ((Int.natAbs_natCast _).trans_le (hn.trans Nat.lt_two_pow_self.le)))

private theorem evalDerivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (a.eval₂ (rename some).toRingHom (X none)) := by
  set v := fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x)
  have h := Polynomial.hom_eval₂ a (rename some).toRingHom (aeval v).toRingHom (X none)
  have hc : (aeval v).toRingHom.comp (rename some).toRingHom = derivationInProof_2 c x := by
    ext i <;> simp [derivationInProof_2, v]
  rw [hc] at h
  simpa [evalDerivation, v] using h.symm

private theorem boundedDegreeEval_3 {σ : Type} {b : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBoundedDegreeCondition b a) :
    Bounded (3 * b) (a.eval₂ (rename some).toRingHom (X none : MvPolynomial (Option σ) ℤ)) := by
  have hX : ∀ i : σ, MatrixDerivationCondition 2 1 (X (some i) : MvPolynomial (Option σ) ℤ) := fun i =>
    ⟨by simp [totalDegree_X], by rw [X, supportCoeffLeNatAbs]; norm_num⟩
  have htermImpl : ∀ k ∈ a.support,
      ((rename some).toRingHom (a.coeff k) * X none ^ k).totalDegree ≤ 3 * b ∧
        supportCoeff ((rename some).toRingHom (a.coeff k) * X none ^ k) ≤ 2 ^ (2 * b) := by
    intro k hk
    have hk : k ≤ b := (Polynomial.le_natDegree_of_mem_supp k hk).trans h.1
    have hr : MatrixDerivationCondition 2 (b + b * 1) (rename some (a.coeff k)) := by
      rw [← aeval_X_left_apply (rename some (a.coeff k)), aeval_rename]
      exact (powLePowRightTotalDegreeNeg σ 2 b 1 (a.coeff k) (a.coeff k) le_rfl).2.2.2.2.2 _ _ (h.2 k) hX
    rw [X_pow_eq_monomial]
    refine ⟨(totalDegree_mul _ _).trans ?_, (supportCoeffBound_2 _ _).trans ?_⟩
    · have hm := monomialLeSum (Finsupp.single (none : Option σ) k) (1 : ℤ)
      rw [Finsupp.sum_single_index rfl] at hm
      exact (Nat.add_le_add hr.1 hm).trans (by omega)
    · rw [supportCoeffLeNatAbs]
      simpa [two_mul] using hr.2
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change MatrixDerivationCondition 2 _ _
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => (htermImpl k hk).1),
    (supportCoeffBound _ _).trans ?_⟩
  have hcard : a.support.card ≤ 2 ^ b := by
    refine (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans ?_
    rw [Finset.card_range]
    have := h.1
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc ∑ k ∈ a.support, supportCoeff ((rename some).toRingHom (a.coeff k) * X none ^ k)
      ≤ ∑ _k ∈ a.support, 2 ^ (2 * b) := Finset.sum_le_sum fun k hk => (htermImpl k hk).2
    _ = a.support.card * 2 ^ (2 * b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ b * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (3 * b) := by rw [← pow_add]; ring_nf

private theorem algOfSizeAeval {G : ℕ → ℕ} (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (E : FieldCharZeroCharZeroQuotData) {ι : Type}
    {b : ℕ} {w : ι → E.K} (hw : ∀ l, AlgOfSize b E.y (w l)) {P : MvPolynomial ι ℤ}
    (hP : Bounded b P) : AlgOfSize (G b) E.y (aeval w P) :=
  (hR E b ι).1 w _ hw ⟨P, 1, hP, boundedDegreeMvPolynomial_2 b, by simp, by simp⟩

theorem liftCondition_11 : LiftCondition_61 := by
  intro free cover identities tree G G' hlift bGt deriv generator exchange g X τ γ ι _ _ _ y c w
    hX hs B _ ξ hB hAlgOfSizeEqBy hξ
  classical
  obtain ⟨hCol_6, toSInProof, -⟩ := bGt
  obtain ⟨L, hL0Impl, hBaseChangeIdentity_2, hLogFinrankIdentity_2, frameInProof_19⟩ := strictMonoEqUniv hlift g
  have hsq : ∀ k, (L k + 2) ^ 2 ≤ L (k + 1) := fun k => by
    rw [hBaseChangeIdentity_2]
    exact powBoundInProof_49 hlift.1 (L k)
  have hsg : X.s ≤ g := by have := hX.card_le; omega
  have hGLeSize : ∀ k, g ≤ L k := fun k => hL0Impl ▸ hLogFinrankIdentity_2 (Nat.zero_le k)
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have up : ∀ {k x}, AlgOfSize (G (L k)) y x → AlgOfSize (L (k + 1)) y x := fun h => by
    rwa [hBaseChangeIdentity_2]
  have mono : ∀ {i j x}, AlgOfSize (L i) y x → i ≤ j → AlgOfSize (L j) y x := fun h hij =>
    algOfSize h (hLogFinrankIdentity_2 hij)
  have base : ∀ {k x}, AlgOfSize g y x → AlgOfSize (L k) y x := fun h => algOfSize h (hGLeSize _)
  have haddImpl : ∀ {k a b}, AlgOfSize (L k) y a → AlgOfSize (L k) y b →
      AlgOfSize (L (k + 1)) y (a + b) := fun ha hb => up (hCol_6 E _ _ _ ha hb).1
  have hmul : ∀ {k a b}, AlgOfSize (L k) y a → AlgOfSize (L k) y b →
      AlgOfSize (L (k + 1)) y (a * b) := fun ha hb => up (hCol_6 E _ _ _ ha hb).2.1
  have hinv : ∀ {k a}, AlgOfSize (L k) y a → AlgOfSize (L (k + 1)) y a⁻¹ :=
    fun ha => up (hCol_6 E _ _ _ ha ha).2.2.2.1
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (L 1) y (m : X.K) := fun m hm => by
    have hT := hX.size.2.2 ⟨0, hs⟩
    have h := (hCol_6 E g _ _ hT hT).2.2.2.2.2 m hm
    rwa [hBaseChangeIdentity_2, hL0Impl]
  have hzeroImpl : ∀ {k}, 1 ≤ k → AlgOfSize (L k) y (0 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 0 (by simp)) hk
  have honeImpl : ∀ {k}, 1 ≤ k → AlgOfSize (L k) y (1 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])) hk
  have heval : ∀ {k} {μ : Type} {v : μ → X.K} {P : MvPolynomial μ ℤ},
      (∀ l, AlgOfSize (L k) y (v l)) → Bounded (L k) P → AlgOfSize (L (k + 1)) y (aeval v P) :=
    fun hvImpl hP => up (algOfSizeAeval toSInProof E hvImpl hP)
  have hupImpl : ∀ k, G (L k) = L (k + 1) := fun k => (hBaseChangeIdentity_2 k).symm
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hentry, oneLeExpExp, hT, hη, hrk, hstepImpl, homogeneousInProof_3⟩ :=
    tree X hs B ξ hξ
  have fromBlocksApply_5 : ∀ β i, AlgOfSize g y (η β i) := fun β i => by
    rcases hentry β i with h | ⟨β', i', h⟩ <;> rw [h]
    exacts [hX.size.2.2 i, hAlgOfSizeEqBy β' i']
  obtain ⟨ϑ, W, hValuePos_4, hsizeInProof_2, maximalIdealValuation_2, hW, hW', hminImpl, hgen⟩ := generator g X τ γ ι y c w hX
  rw [← hL0Impl, hupImpl, zero_add] at hValuePos_4 hsizeInProof_2
  have hD : ∀ a β i, AlgOfSize (L 2) y (X.D a (η β i)) := by
    intro a β i
    have hc0 : ∀ j, AlgOfSize (L 1) y (X.D a (c j)) := fun j => by
      rw [X.vertical a _ (by rw [hX.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
      exact hzeroImpl le_rfl
    have coefficientNormInProof : ∀ i, AlgOfSize (L 1) y (X.D a (X.T i)) := fun i => by
      rw [X.dual]
      split_ifs
      exacts [honeImpl le_rfl, hzeroImpl le_rfl]
    exact up (deriv (L 1) X τ γ ι y c w (X.D a) (hX.mono (hGLeSize 1)) hc0 coefficientNormInProof _ (base (fromBlocksApply_5 β i)))
  have differentiableOnEqExp : ∀ β, AlgOfSize (L 5) y (matrixDet_2 X.D (η β)) := fun β =>
    up ((toSInProof E (L 4) (Fin X.s)).2 (Matrix.of fun a i => X.D a (η β i) / η β i)
      (by rw [Fintype.card_fin]; exact hsg.trans (hGLeSize 4)) fun a i => by
        rw [Matrix.of_apply, div_eq_mul_inv]
        exact hmul (mono (hD a β i) (by norm_num)) (hinv (base (fromBlocksApply_5 β i))))
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded (L 1) P ∧
      n ≠ 0 ∧ m ≠ 0 ∧ AlgOfSize (L 3) y n ∧ AlgOfSize (L 3) y m ∧ (β ≠ root →
        derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
        derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) P) = n ∧
        derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) P) = m ∧
        matrixDet_2 X.D (η (par β)) * η (par β) (pos β) * n =
          -(matrixDet_2 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, boundedDegreeMvPolynomial_3 _, one_ne_zero, one_ne_zero, honeImpl (by norm_num),
        honeImpl (by norm_num), fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hX (η β) (η (par β)) (pos β)
        (fun i => ⟨fromBlocksApply_5 β i, fromBlocksApply_5 (par β) i⟩) (hη β).1 (hη (par β)).1 (hstepImpl β h).2
      rw [← hL0Impl, hupImpl, zero_add] at hPb
      have hargImpl : ∀ l, AlgOfSize (L 2) y
          (Sum.elim c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) l) := by
        rintro (j | _ | i)
        exacts [base (hX.size.1 j), base (fromBlocksApply_5 _ _), base (fromBlocksApply_5 _ _)]
      have hd : ∀ i, Bounded (L 2) (pderiv i P) := fun i => by
        refine boundedDegree ((powLePowRightTotalDegreeNeg _ 2 (L 1) (L 1) P P le_rfl).2.2.2.2.1 i hPb) ?_
        have : 6 * L 1 ≤ L 2 := (mulLePow_108 _).trans (hsq 1)
        omega
      refine ⟨P, _, _, hPb, h1, h2, ?_, ?_, fun _ => ⟨h0, rfl, rfl, h3⟩⟩ <;>
        rw [derivationEqAeval] <;> exact heval hargImpl (hd _)
  choose P du algebraMapInProof_173 hPb hZeroLtOneDistinct_2 hcasesInProof_2 hcasesInProof_4 hcasesInProof_5 hP using hex
  have hAlgOfSizeEqBy_5 : AlgOfSize (L 3) y (evalDerivation c X.T ϑ (Polynomial.derivative W)) := by
    rw [evalDerivationEqAeval]
    refine heval (fun o => ?_) (boundedDegree (boundedDegreeEval_3 (polynomialDerivative hsizeInProof_2))
      (by rw [← mul_assoc]; exact (mulLePow_108 _).trans (hsq 1)))
    rcases o with _ | j | i
    exacts [mono hValuePos_4 (by norm_num), base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨a₀, subringInProof_504, ha₀, ha₀', hsub, hHnone_4, hHcases_5⟩ : ∃ a₀ subringInProof_504 : X.K, a₀ ≠ 0 ∧ subringInProof_504 ≠ 0 ∧
      a₀ - subringInProof_504 = ϑ ∧ AlgOfSize (L 2) y a₀ ∧ AlgOfSize (L 2) y subringInProof_504 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], honeImpl (by norm_num),
        honeImpl (by norm_num)⟩
    · refine ⟨ϑ + ϑ, ϑ, ?_, h, by ring, haddImpl hValuePos_4 hValuePos_4, mono hValuePos_4 (by norm_num)⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero h
  let E₀ : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => matrixDet_2 X.D (η β)) ∪ Finset.univ.image du ∪
    Finset.univ.image algebraMapInProof_173 ∪ {evalDerivation c X.T ϑ (Polynomial.derivative W), a₀, subringInProof_504}
  have distInProof_12 : ∀ x ∈ E₀, x ≠ 0 ∧ AlgOfSize (L 5) y x := by
    intro x hx
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    exacts [⟨(hη p.1).2.1 p.2, base (fromBlocksApply_5 _ _)⟩, ⟨(hη β).1, differentiableOnEqExp β⟩,
      ⟨hZeroLtOneDistinct_2 β, mono (hcasesInProof_4 β) (by norm_num)⟩, ⟨hcasesInProof_2 β, mono (hcasesInProof_5 β) (by norm_num)⟩,
      ⟨hW', mono hAlgOfSizeEqBy_5 (by norm_num)⟩, ⟨ha₀, mono hHnone_4 (by norm_num)⟩,
      ⟨ha₀', mono hHcases_5 (by norm_num)⟩]
  have hCardEqBy_98 : card B' ≤ L 1 := by
    have h0 := hsq 0
    rw [hL0Impl] at h0
    exact hcard.trans ((addLePow_170 hsg hB).trans h0)
  have hCardEqBy_145 : E₀.card ≤ L 2 := by
    have h : E₀.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_le_three)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
            exact Finset.card_image_le.trans (by simp)
        · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have hsL : X.s ≤ L 1 := hsg.trans (hGLeSize 1)
    have : card B' * X.s + 3 * card B' + 3 ≤ L 2 := (addLePow_106 hCardEqBy_98 hsL).trans (hsq 1)
    omega
  let F₀ : Finset X.K := E₀ ∪ E₀.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ AlgOfSize (L 6) y x ∧ x⁻¹ ∈ F₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(distInProof_12 x h).1, mono (distInProof_12 x h).2 (by norm_num),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (distInProof_12 z hz).1, hinv (distInProof_12 z hz).2, ?_⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hz
  have hCardIdentity_132 : F₀.card ≤ L 3 :=
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)).trans (by
      have : 6 * L 2 ≤ L 3 := (mulLePow_108 (L 2)).trans (hsq 2)
      omega)
  have hMemUnionLeftIdentity_11 : ∀ x, x ∈ E₀ → x ∈ F₀ := fun x hx => Finset.mem_union_left _ hx
  have hrep : ∀ f : F₀, ∃ q a, Bounded (L 7) q ∧ NatDegreeBoundedDegreeCondition (L 7) a ∧ derivationInProof_2 c X.T q ≠ 0 ∧
      derivationInProof_2 c X.T q * f.1 = evalDerivation c X.T ϑ a := fun f => by
    rw [← hupImpl]
    exact hgen (L 6) (hGLeSize 6) f.1 (hF₀ f.1 f.2).2.1
  choose q num hqb numInProof_7 hq hnum using hrep
  have hCardIdentity_148 : F₀.card ≤ L 7 := hCardIdentity_132.trans (hLogFinrankIdentity_2 (by norm_num))
  let dl : MvPolynomial (γ ⊕ Fin X.s) ℤ := ∏ f : F₀, q f
  have integerInProof_32 : Bounded (L 8) dl := by
    refine boundedDegree (boundedDegreeMembership_3 _ _ fun f _ => hqb f) ?_
    rw [Finset.card_univ, Fintype.card_coe]
    have : L 7 + F₀.card * L 7 ≤ L 8 := (addLePow_254 hCardIdentity_148).trans (hsq 7)
    omega
  have hValueNeZero_26 : derivationInProof_2 c X.T dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hq f
  have hPolynomialEqDerivation : ∀ p r, evalDerivation c X.T ϑ (p * Polynomial.C r) =
      evalDerivation c X.T ϑ p * derivationInProof_2 c X.T r := fun p r => by
    simp only [evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hHcases : ∀ f : F₀, ∃ p, NatDegreeBoundedDegreeCondition (L 8) p ∧
      derivationInProof_2 c X.T dl * f.1 = evalDerivation c X.T ϑ p := by
    intro f
    refine ⟨num f * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g), boundedDegree_7
      (polynomialInProof_88 (numInProof_7 f) (boundedDegreeMembership_3 _ _ fun g _ => hqb g)) ?_, ?_⟩
    · have : (Finset.univ.erase f).card ≤ L 7 := Finset.card_erase_le.trans
        (by rw [Finset.card_univ, Fintype.card_coe]; exact hCardIdentity_148)
      exact (addLePow_254 this).trans (hsq 7)
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), hPolynomialEqDerivation, ← hnum,
        map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {derivationInProof_2 c X.T dl, (derivationInProof_2 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = derivationInProof_2 c X.T dl ∨ x = (derivationInProof_2 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  have hAlgOfSizeEqBy_10 : AlgOfSize (L 9) y (derivationInProof_2 c X.T dl) := by
    rw [derivationEqAeval]
    refine heval (fun l => ?_) integerInProof_32
    rcases l with j | i
    exacts [base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨F, hMemUnionLeftIdentity_2, hHcases_4, hcasesInProof, hF0, hContinuousOnEqBy, hEncardEqIndex⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (derivationInProof_2 c X.T dl)⁻¹ ∈ F ∧
      (∀ x ∈ F, x ∈ F₀ ∨ x = derivationInProof_2 c X.T dl ∨ x = (derivationInProof_2 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {derivationInProof_2 c X.T dl, (derivationInProof_2 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases,
      ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      exacts [(hF₀ x h).1, hValueNeZero_26, inv_ne_zero hValueNeZero_26]
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hFs : ∀ x ∈ F, AlgOfSize (L 10) y x := fun x hx => by
    rcases hcasesInProof x hx with h | rfl | rfl
    exacts [mono (hF₀ x h).2.1 (by norm_num), mono hAlgOfSizeEqBy_10 (by norm_num), hinv hAlgOfSizeEqBy_10]
  have hOneIdentity_13 : ∀ f : F, ∃ p, NatDegreeBoundedDegreeCondition (L 9) p ∧ derivationInProof_2 c X.T dl * f.1 = evalDerivation c X.T ϑ p := by
    intro f
    rcases hcasesInProof f.1 f.2 with h | h | h
    · obtain ⟨p, hpb, hp⟩ := hHcases ⟨f.1, h⟩
      exact ⟨p, boundedDegree_7 hpb (hLogFinrankIdentity_2 (by norm_num)), hp⟩
    · refine ⟨Polynomial.C (dl * dl), polynomialInProof_9 (boundedDegree
        ((powLePowRightTotalDegreeNeg _ 2 (L 8) (L 8) dl dl le_rfl).2.2.2.1 integerInProof_32 integerInProof_32) ?_), ?_⟩
      · have : 6 * L 8 ≤ L 9 := (mulLePow_108 (L 8)).trans (hsq 8)
        omega
      · rw [h, evalDerivation, Polynomial.eval₂_C, map_mul]
    · refine ⟨Polynomial.C 1, polynomialInProof_9 (boundedDegreeMvPolynomial_2 _), ?_⟩
      rw [h, mul_inv_cancel₀ hValueNeZero_26, evalDerivation, Polynomial.eval₂_C, map_one]
  choose el hcasesInProof_3 hOneIdentity_13 using hOneIdentity_13
  have hMatrixDetIdentity_8 : ∀ x, ((((∃ p : B' × Fin X.s, η p.1 p.2 = x) ∨ ∃ β, matrixDet_2 X.D (η β) = x) ∨
      ∃ β, du β = x) ∨ ∃ β, algebraMapInProof_173 β = x) → x ∈ F₀ := by
    intro x hx
    refine hMemUnionLeftIdentity_11 _ ?_
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl hx
  have hInlIdentity_27 : ∀ β i, η β i ∈ F₀ := fun β i => hMatrixDetIdentity_8 _ (Or.inl (Or.inl (Or.inl ⟨(β, i), rfl⟩)))
  have hMemUnionLeftIdentity_8 : ∀ β, (matrixDet_2 X.D (η β))⁻¹ ∈ F₀ := fun β =>
    (hF₀ _ (hMatrixDetIdentity_8 _ (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))).2.2
  have hMemUnionLeftIdentity_6 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hMatrixDetIdentity_8 _ (Or.inl (Or.inr ⟨β, rfl⟩)))).2.2
  have hMemUnionLeftIdentity_7 : ∀ β, (algebraMapInProof_173 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hMatrixDetIdentity_8 _ (Or.inr ⟨β, rfl⟩))).2.2
  have hPolynomialIdentity_16 : (evalDerivation c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (hMemUnionLeftIdentity_11 _ (by simp [E₀]))).2.2
  have hHcases_2 : a₀ ∈ F₀ := hMemUnionLeftIdentity_11 _ (by simp [E₀])
  have hMemUnionRightIdentity_2 : subringInProof_504 ∈ F₀ := hMemUnionLeftIdentity_11 _ (by simp [E₀])
  let 𝓜 : ModelInProof γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, hContinuousOnEqBy f.1 f.2⟩
      fr := fun β i => ⟨η β i, hMemUnionLeftIdentity_2 _ (hInlIdentity_27 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_6 β)⟩
      u' := fun β => ⟨(algebraMapInProof_173 β)⁻¹, hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_7 β)⟩
      primrecGtUnpair_2 := fun β => ⟨(matrixDet_2 X.D (η β))⁻¹, hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_8 β)⟩
      monic := ⟨maximalIdealValuation_2, fun _ => Polynomial.monic_X⟩
      finrankBound_2 := fun β => (hη β).2.2
      finiteDimensionalLePow := hrk
      step := fun β h => ⟨(hstepImpl β h).1, fun i hi => Subtype.ext ((hstepImpl β h).2 i hi)⟩ }
  let e : {x // x ∈ F} := ⟨_, hMemUnionLeftIdentity_2 _ hPolynomialIdentity_16⟩
  have hidImpl : EvalDerivationPolynomialCondition 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2),
      fun i => congrFun oneLeExpExp i, ?_, ?_⟩
    · change (matrixDet_2 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [oneLeExpExp]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, mulIdentity_368 (hη β).1 (hη (par β)).1 (hZeroLtOneDistinct_2 β) (hcasesInProof_2 β) h3⟩
      · change (du β)⁻¹ * derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (hZeroLtOneDistinct_2 β)
      · change (algebraMapInProof_173 β)⁻¹ * derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (hcasesInProof_2 β)
  have hPowBound_83 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hX.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S)
      (v' : {x // x ∈ F} → S), AevalCondition_2 (evalEqZero_4 c) c' → IsUnit (derivationInProof_2 c' T' 𝓜.dl) →
      evalDerivation c' T' Θ 𝓜.W = 0 → (∀ f, derivationInProof_2 c' T' 𝓜.dl * v' f = evalDerivation c' T' Θ (𝓜.el f)) →
      AevalCondition_2 (evalEqZero_4 (elimInProof_21 c X.T ϑ Subtype.val)) (elimInProof_21 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c
      X.T ϑ Subtype.val c' T' Θ v' maximalIdealValuation_2 hminImpl hW hOneIdentity_13
      (free X.K X.κ γ (Fin X.s) c X.T hPowBound_83 X.basis.1 S c' T' hc') hunit hΘ hv'
  let mulBoundInProof : {x // x ∈ F} := ⟨a₀, hMemUnionLeftIdentity_2 _ hHcases_2⟩
  let sa' : {x // x ∈ F} := ⟨subringInProof_504, hMemUnionLeftIdentity_2 _ hMemUnionRightIdentity_2⟩
  let constantCoeffEqAdd : {x // x ∈ F} := ⟨(derivationInProof_2 c X.T dl)⁻¹, hHcases_4⟩
  have hG' : ∀ {k}, k ≤ 10 → L k ≤ G' g := fun hk => (hLogFinrankIdentity_2 hk).trans frameInProof_19
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val,
    ⟨?_, boundedDegree integerInProof_32 (hG' (by norm_num)), boundedDegree_7 hsizeInProof_2 (hG' (by norm_num)),
      fun f => boundedDegree_7 (hcasesInProof_3 f) (hG' (by norm_num)),
      fun β => boundedDegree (hPb β) (hG' (by norm_num))⟩,
    algOfSize hValuePos_4 (hG' (by norm_num)), fun f => algOfSize (hFs f.1 f.2) frameInProof_19,
    ?_, ?_, hValueNeZero_26, hW, hOneIdentity_13, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have := hX.card_le
    have h3 : L 3 ≤ L 9 := hLogFinrankIdentity_2 (by norm_num)
    have h1 : L 1 ≤ L 9 := hLogFinrankIdentity_2 (by norm_num)
    have hg : g ≤ L 9 := hGLeSize 9
    have : 6 * L 9 ≤ L 10 := (mulLePow_108 (L 9)).trans (hsq 9)
    have := hG' (le_refl 10)
    omega
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') hidImpl
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨mulBoundInProof, sa', constantCoeffEqAdd, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hsatImpl := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hsatImpl (MvPolynomial.X (Sum.inr (some mulBoundInProof)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [evalEqZero_4, RingHom.mem_ker, map_sub, aeval_X, elimInProof_21, Sum.elim_inr,
          Option.elim_some, Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := hsatImpl (MvPolynomial.X (Sum.inr (some constantCoeffEqAdd)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [evalEqZero_4, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename,
        elimInProof_21, Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← derivationEqAeval]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hValueNeZero_26))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, elimInProof_21, Sum.elim_inr,
      Sum.elim_comp_inl, Option.elim_some, Option.elim_none, ← derivationEqAeval] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hsatImpl hidImpl).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := homogeneousInProof_3 β
    exact ⟨β', π, h⟩

end Arithmetic.V.EffectiveForm.Field
