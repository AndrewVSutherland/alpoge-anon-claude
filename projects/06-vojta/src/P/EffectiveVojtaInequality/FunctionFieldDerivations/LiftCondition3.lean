module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.FiniteGenerator
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ElimPderiv

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial Module Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff supportCoeffBound_2 supportCoeffBound_5 supportCoeffBound supportCoeffLeNatAbs supportCoeffEqOne)
open Fintype (card)

namespace LiftCondition_61

theorem aBound_26 {G : ℕ → ℕ} (hG : ValuationCondition G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem mulBoundInProof_380 {G : ℕ → ℕ} (hG : ValuationCondition G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (aBound_26 hG (by omega))

theorem powBoundInProof_278 {G : ℕ → ℕ} (hG : ValuationCondition G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact aBound_26 hG h

theorem mulLePow_36 {G : ℕ → ℕ} (hG : ValuationCondition G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact mulBoundInProof_380 hG ha hc

theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded a P) : Bounded b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, boundedDegree h hb, he⟩

theorem boundedDegreeMvPolynomial_2 {σ : Type} (k : ℕ) : Bounded k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show supportCoeff (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [supportCoeffEqOne]
  exact Nat.one_le_two_pow

theorem boundedDegreeMvPolynomial_3 {σ : Type} (k : ℕ) : Bounded k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem boundedDegree_3 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem boundedDegreeMembership_3 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded k (f i)) :
    Bounded (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (supportCoeffBound_5 s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem supportCoeffLeTotalDegree {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans ?_
  rw [show supportCoeff P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((Arithmetic.WittVectorMethod.NumberFieldSide.sumBound_20 m i).trans (le_totalDegree hm))

theorem boundedDegreeMvPolynomial_5 {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded k P) (i : σ) :
    Bounded (2 * k) (pderiv i P) := by
  refine ⟨(Arithmetic.WittVectorMethod.CharPAuxiliary.ArithmeticSubmoduleMatrixCondition_3.pderivEqZero i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (supportCoeffLeTotalDegree i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem supportCoeffBound_9 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : supportCoeff (rename f P) ≤ supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, supportCoeffLeNatAbs]


theorem boundedDegree_7 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : NatDegreeBoundedDegreeCondition a p) :
    NatDegreeBoundedDegreeCondition b p :=
  ⟨hp.1.trans h, fun k => boundedDegree h (hp.2 k)⟩

theorem evalDerivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    evalDerivation c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [evalDerivation, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, derivationEqAeval]
  rfl

theorem boundedDegreeMemRange_2 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, Bounded b (a.coeff k)) :
    Bounded (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (supportCoeffBound _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, supportCoeff (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (supportCoeffBound_2 _ _).trans (by
          rw [X_pow_eq_monomial, supportCoeffLeNatAbs, Int.natAbs_one, mul_one]
          exact (supportCoeffBound_9 _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem boundedDegreePolynomial_3 {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : NatDegreeBoundedDegreeCondition b W)
    (k : ℕ) : Bounded (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact boundedDegreeMvPolynomial_3 _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : Bounded b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show supportCoeff (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, supportCoeffLeNatAbs, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact boundedDegree_3 (hW.2 (k + 1)) hQ

theorem sizedInProof {g g' : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : SizedImpl g X y c w) : SizedImpl g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => algOfSize h (hS.size.1 j),
    fun l => algOfSize h (hS.size.2.1 l), fun i => algOfSize h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem algOfSizeAeval_3 (bGt : SizeCalculus.ModelCondition G) (E : FieldCharZeroCharZeroQuotData) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, AlgOfSize k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded k P) : AlgOfSize (G k) E.y (aeval w P) :=
  (bGt.2.1 E k ι).1 w _ hw ⟨P, 1, hP, boundedDegreeMvPolynomial_2 k, by simp, by simp⟩

theorem algOfSizeGt_3 (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (deriv : DerivationSizedCondition G) {g : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : SizedImpl g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, AlgOfSize g y (u i)) :
    AlgOfSize (G^[4] g) y (matrixDet_2 X.D u) := by
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := aBound_26 hG (by omega)
  have hT0Impl : AlgOfSize g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) y (m : X.K) := fun m hm =>
    (bGt.1 E g _ _ hT0Impl hT0Impl).2.2.2.2.2 m hm
  have h0 : AlgOfSize (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : AlgOfSize (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, AlgOfSize (G g) y x → AlgOfSize (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (sizedInProof hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := aBound_26 hG (by omega)
  have hentry : ∀ a i, AlgOfSize (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (bGt.1 E _ _ _ (hD a _ (algOfSize hg (hu i)))
      (algOfSize hgg (bGt.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := aBound_26 hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (bGt.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end LiftCondition_61

open LiftCondition_61 in
theorem liftCondition_11 : LiftCondition_61 := by
  intro free cover identities tree G G' hL bGt deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hAlgOfSizeGt hξ
  classical
  have hG := hL.1
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => powBoundInProof_6 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → AlgOfSize (G^[i] g) y x → AlgOfSize (G^[j] g) y x :=
    fun h hx => algOfSize (lv _ _ h) hx
  have cardLeMinpoly : ∀ {j : ℕ} {x : X.K}, AlgOfSize g y x → AlgOfSize (G^[j] g) y x :=
    fun hx => algOfSize (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have hCardLeG_3 : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hNormLeX, oneLeExpExp, hT, hη, hrk, hstepImpl, homogeneousInProof_3⟩ := tree X hs B ξ hξ
  have hSupportMembership_2 : ∀ β i, AlgOfSize g y (η β i) := fun β i => by
    rcases hNormLeX β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact hAlgOfSizeGt β' i'
  have hT0Impl : AlgOfSize g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have honeImpl : AlgOfSize (G^[1] g) y (1 : X.K) := by
    simpa using (bGt.1 E g _ _ hT0Impl hT0Impl).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, hAlgOfSizeEqBy_3, hsizeInProof_2, maximalIdealValuation_2, hW, hW', hminImpl, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      AlgOfSize (G^[3] g) y n ∧ AlgOfSize (G^[3] g) y m ∧ (β ≠ root →
      derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      matrixDet_2 X.D (η (par β)) * η (par β) (pos β) * n = -(matrixDet_2 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, boundedDegreeMvPolynomial_3 _, one_ne_zero, one_ne_zero, up (by norm_num) honeImpl, up (by norm_num) honeImpl,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨hSupportMembership_2 β i, hSupportMembership_2 (par β) i⟩) (hη β).1 (hη (par β)).1 (hstepImpl β h).2
      have hvalImpl : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded (G^[2] g) Q → AlgOfSize (G^[3] g) y
          (derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [derivationEqAeval]
        refine algOfSizeAeval_3 bGt E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact cardLeMinpoly (j := 2) (hS.size.1 j)
        · exact cardLeMinpoly (j := 2) (hSupportMembership_2 _ _)
        · exact cardLeMinpoly (j := 2) (hSupportMembership_2 _ _)
      have hd : ∀ i, Bounded (G^[2] g) (pderiv i P) := fun i =>
        boundedDegree (powBoundInProof_278 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (boundedDegreeMvPolynomial_5 hPb i)
      exact ⟨P, _, _, hPb, h1, h2, hvalImpl _ (hd _), hvalImpl _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du algebraMapInProof_173 hPb hZeroLtOneDistinct_2 hcasesInProof_2 hcasesInProof_4 hcasesInProof_5 hP using hex
  have hlj : ∀ β, AlgOfSize (G^[4] g) y (matrixDet_2 X.D (η β)) := fun β =>
    algOfSizeGt_3 hG bGt deriv hS hs (η β) (hSupportMembership_2 β)
  have hMulEqMatrix_10 : AlgOfSize (G^[2] g) y ϑ := up (i := 1) (by norm_num) hAlgOfSizeEqBy_3
  obtain ⟨a₀, subringInProof_504, ha₀, ha₀', hsub, hHnone_4, hHcases_5⟩ : ∃ a₀ subringInProof_504 : X.K, a₀ ≠ 0 ∧ subringInProof_504 ≠ 0 ∧ a₀ - subringInProof_504 = ϑ ∧
      AlgOfSize (G^[3] g) y a₀ ∧ AlgOfSize (G^[3] g) y subringInProof_504 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) honeImpl, up (by norm_num) honeImpl⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (bGt.1 E _ _ _ hMulEqMatrix_10 hMulEqMatrix_10).1, up (by norm_num) hMulEqMatrix_10⟩
  have hAlgOfSizeEqBy_5 : AlgOfSize (G^[3] g) y (evalDerivation c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [evalDerivationEqAeval c X.T ϑ _ hn]
    refine algOfSizeAeval_3 bGt E _ (fun o => ?_)
      (boundedDegree ?_ (boundedDegreeMemRange_2 _ _ _ (boundedDegreePolynomial_3 hsizeInProof_2)))
    · rcases o with _ | j | i
      · exact hMulEqMatrix_10
      · exact cardLeMinpoly (j := 2) (hS.size.1 j)
      · exact cardLeMinpoly (j := 2) (hS.size.2.2 i)
    · have := hsizeInProof_2.1
      exact powBoundInProof_278 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let EsImpl : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => matrixDet_2 X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image algebraMapInProof_173 ∪
      {evalDerivation c X.T ϑ (Polynomial.derivative W), a₀, subringInProof_504}
  have submoduleSpanInProof_53 : ∀ x ∈ EsImpl, x ≠ 0 ∧ AlgOfSize (G^[4] g) y x := by
    intro x hx
    simp only [EsImpl, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, cardLeMinpoly (hSupportMembership_2 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨hZeroLtOneDistinct_2 β, up (by norm_num) (hcasesInProof_4 β)⟩
    · exact ⟨hcasesInProof_2 β, up (by norm_num) (hcasesInProof_5 β)⟩
    · exact ⟨hW', up (by norm_num) hAlgOfSizeEqBy_5⟩
    · exact ⟨ha₀, up (by norm_num) hHnone_4⟩
    · exact ⟨ha₀', up (by norm_num) hHcases_5⟩
  let F₀ : Finset X.K := EsImpl ∪ EsImpl.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ AlgOfSize (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(submoduleSpanInProof_53 x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (submoduleSpanInProof_53 x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (submoduleSpanInProof_53 z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (bGt.1 E _ _ _ (submoduleSpanInProof_53 z hz).2 (submoduleSpanInProof_53 z hz).2).2.2.2.1
  have hMemUnionLeftIdentity_10 : ∀ x ∈ EsImpl, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have hInlIdentity_27 : ∀ β i, η β i ∈ F₀ := fun β i => hMemUnionLeftIdentity_10 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have hMemUnionLeftIdentity_8 : ∀ β, (matrixDet_2 X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (hMemUnionLeftIdentity_10 _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have hMemUnionLeftIdentity_6 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hMemUnionLeftIdentity_10 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have hMemUnionLeftIdentity_7 : ∀ β, (algebraMapInProof_173 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hMemUnionLeftIdentity_10 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have hPolynomialIdentity_16 : (evalDerivation c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (hMemUnionLeftIdentity_10 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have hHcases_2 : a₀ ∈ F₀ :=
    hMemUnionLeftIdentity_10 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hMemUnionRightIdentity_2 : subringInProof_504 ∈ F₀ := hMemUnionLeftIdentity_10 _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have indepInProof_48 : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := powBoundInProof_278 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := powBoundInProof_278 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := mulLePow_36 hG h1 h2
    exact hcard.trans (powBoundInProof_278 hG (k := 2) (b := g) (by omega))
  have hLogEqBy_55 : EsImpl.card ≤ G^[5] g := by
    have hEquivIdentity : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := mulLePow_36 hG indepInProof_48 hEquivIdentity
    have ltTransPolynomialIdentityLt := lv 3 4 (by norm_num)
    have hc : EsImpl.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (powBoundInProof_278 hG (k := 4) (b := g) (by omega))
  have hNBound_5 : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ EsImpl.card + EsImpl.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (powBoundInProof_278 hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Bounded (G^[6] g) q ∧ NatDegreeBoundedDegreeCondition (G^[6] g) a ∧
        derivationInProof_2 c X.T q ≠ 0 ∧ derivationInProof_2 c X.T q * f.1 = evalDerivation c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb numInProof_7 hq hnum using hrep
  have hPolynomialEqDerivation : ∀ p r, evalDerivation c X.T ϑ (p * Polynomial.C r) = evalDerivation c X.T ϑ p * derivationInProof_2 c X.T r := fun p r => by
    simp only [evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hMulBound_25 : F₀.card * G^[6] g ≤ G^[7] g := mulLePow_36 hG hNBound_5 le_rfl
  obtain ⟨dl, integerInProof_32, hValueNeZero_26, hHcases⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, Bounded (G^[7] g) dl ∧
      derivationInProof_2 c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, NatDegreeBoundedDegreeCondition (G^[8] g) p ∧
        derivationInProof_2 c X.T dl * f.1 = evalDerivation c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine boundedDegree ?_ (boundedDegreeMembership_3 Finset.univ q fun i _ => hqb i)
      simpa using hMulBound_25
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans hMulBound_25
      have hLe_77 := lv 6 7 (by norm_num)
      have h8Impl : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        powBoundInProof_278 hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((numInProof_7 f).1.trans (hLe_77.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact boundedDegree h8Impl (boundedDegree_3 ((numInProof_7 f).2 k) (boundedDegreeMembership_3 _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), hPolynomialEqDerivation, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {derivationInProof_2 c X.T dl, (derivationInProof_2 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = derivationInProof_2 c X.T dl ∨ x = (derivationInProof_2 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, hMemUnionLeftIdentity_2, hHcases_4, hcasesInProof, hF0, hContinuousOnEqBy, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (derivationInProof_2 c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = derivationInProof_2 c X.T dl ∨ x = (derivationInProof_2 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {derivationInProof_2 c X.T dl, (derivationInProof_2 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact hValueNeZero_26
      · exact inv_ne_zero hValueNeZero_26
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hDivPosIdentity_4 := lv 7 8 (by norm_num)
  have hOneIdentity_13 : ∀ f : {x // x ∈ F}, ∃ p, NatDegreeBoundedDegreeCondition (G^[8] g) p ∧ derivationInProof_2 c X.T dl * f.1 = evalDerivation c X.T ϑ p := by
    intro f
    rcases hcasesInProof f.1 f.2 with h | h | h
    · exact hHcases ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact boundedDegree (powBoundInProof_278 hG (k := 7) (b := g) (by omega)) (boundedDegree_3 integerInProof_32 integerInProof_32)
        · exact boundedDegreeMvPolynomial_3 _
      · rw [h]
        show _ = Polynomial.eval₂ (derivationInProof_2 c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact boundedDegreeMvPolynomial_2 _
        · exact boundedDegreeMvPolynomial_3 _
      · rw [h, mul_inv_cancel₀ hValueNeZero_26]
        simp only [evalDerivation, Polynomial.eval₂_one]
  choose el hcasesInProof_3 hOneIdentity_13 using hOneIdentity_13
  have hAlgOfSizeEqBy_10 : AlgOfSize (G^[8] g) y (derivationInProof_2 c X.T dl) := by
    rw [derivationEqAeval]
    refine algOfSizeAeval_3 bGt E _ (fun l => ?_) integerInProof_32
    rcases l with j | i
    · exact cardLeMinpoly (j := 7) (hS.size.1 j)
    · exact cardLeMinpoly (j := 7) (hS.size.2.2 i)
  have hAlgOfSizeEqBGt : AlgOfSize (G^[9] g) y (derivationInProof_2 c X.T dl)⁻¹ := (bGt.1 E _ _ _ hAlgOfSizeEqBy_10 hAlgOfSizeEqBy_10).2.2.2.1
  have hbig : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, AlgOfSize (G' g) y x := by
    intro x hx
    refine algOfSize hbig ?_
    rcases hcasesInProof x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) hAlgOfSizeEqBy_10
    · exact hAlgOfSizeEqBGt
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
  have hmb : CardBoundedDegreeCondition (G' g) 𝓜 := by
    have memComplSingletonIff_4 := lv 1 8 (by norm_num)
    have hPowIdentity_25 := lv 8 9 (by norm_num)
    refine ⟨?_, boundedDegree (hDivPosIdentity_4.trans (hPowIdentity_25.trans hbig)) integerInProof_32,
      boundedDegree_7 ((show G g ≤ G^[8] g from memComplSingletonIff_4).trans (hPowIdentity_25.trans hbig)) hsizeInProof_2,
      fun f => boundedDegree_7 (hPowIdentity_25.trans hbig) (hcasesInProof_3 f),
      fun β => boundedDegree ((show G g ≤ G^[8] g from memComplSingletonIff_4).trans (hPowIdentity_25.trans hbig)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have hHcases_3 := lv 0 6 (by norm_num)
    have pointsInProof_13 := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := powBoundInProof_278 hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at hHcases_3
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans hbig)
  let e : {x // x ∈ F} := ⟨_, hMemUnionLeftIdentity_2 _ hPolynomialIdentity_16⟩
  have hidImpl : EvalDerivationPolynomialCondition 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun oneLeExpExp i, ?_, ?_⟩
    · show (matrixDet_2 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [oneLeExpExp]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, mulIdentity_368 (hη β).1 (hη (par β)).1 (hZeroLtOneDistinct_2 β) (hcasesInProof_2 β) h3⟩
      · show (du β)⁻¹ * derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (hZeroLtOneDistinct_2 β)
      · show (algebraMapInProof_173 β)⁻¹ * derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (hcasesInProof_2 β)
  have hPowBound_83 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      AevalCondition_2 (evalEqZero_4 c) c' → IsUnit (derivationInProof_2 c' T' 𝓜.dl) → evalDerivation c' T' Θ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c' T' 𝓜.dl * v' f = evalDerivation c' T' Θ (𝓜.el f)) →
      AevalCondition_2 (evalEqZero_4 (elimInProof_21 c X.T ϑ Subtype.val)) (elimInProof_21 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' maximalIdealValuation_2 hminImpl hW hOneIdentity_13 (free X.K X.κ γ (Fin X.s) c X.T hPowBound_83 X.basis.1 S c' T' hc') hunit hΘ hv'
  let mulBoundInProof : {x // x ∈ F} := ⟨a₀, hMemUnionLeftIdentity_2 _ hHcases_2⟩
  let sa' : {x // x ∈ F} := ⟨subringInProof_504, hMemUnionLeftIdentity_2 _ hMemUnionRightIdentity_2⟩
  let constantCoeffEqAdd : {x // x ∈ F} := ⟨(derivationInProof_2 c X.T dl)⁻¹, hHcases_4⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    algOfSize ((lv 1 9 (by norm_num)).trans hbig) hAlgOfSizeEqBy_3, fun f => hFs f.1 f.2, ?_, ?_, hValueNeZero_26, hW, hOneIdentity_13, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') hidImpl
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨mulBoundInProof, sa', constantCoeffEqAdd, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hsatImpl := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hsatImpl (MvPolynomial.X (Sum.inr (some mulBoundInProof)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [evalEqZero_4, RingHom.mem_ker, map_sub, aeval_X, elimInProof_21, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := hsatImpl (MvPolynomial.X (Sum.inr (some constantCoeffEqAdd)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [evalEqZero_4, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, elimInProof_21,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← derivationEqAeval]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hValueNeZero_26))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, elimInProof_21, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← derivationEqAeval] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hsatImpl hidImpl).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := homogeneousInProof_3 β
    exact ⟨β', π, h⟩

end Arithmetic.V.EffectiveForm.Field
