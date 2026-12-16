module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.BirationalDataCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open MvPolynomial NumberField Module Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Arithmetic.V (derivationInProof_2)

namespace DegreeApplyMonTheory

variable {F : Type} [Field F] [NumberField F]

theorem valueEqZero_189 : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, NumberField.house]

theorem bGtEq (bGt : NumberFieldMaxCondition) (n : ℕ) : varLocalHeight (n : 𝓞 F) = intLogHeight n := by
  simpa using ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem valueEqZero_122 (bGt : NumberFieldMaxCondition) : varLocalHeight (1 : 𝓞 F) = 0 := by
  simpa [intLogHeight] using bGtEq (F := F) bGt 1

theorem prodLeCard (bGt : NumberFieldMaxCondition) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    varLocalHeight (∏ i ∈ s, g i) ≤ ∑ i ∈ s, varLocalHeight (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_122 bGt]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((bGt F).2 (g a) (∏ i ∈ s, g i)).1]

theorem powLeMul (bGt : NumberFieldMaxCondition) (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  simpa using prodLeCard bGt (Finset.range n) (fun _ => x)

theorem evalLeDegree (bGt : NumberFieldMaxCondition) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, varLocalHeight (y j) ≤ B) : varLocalHeight (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (prodLeCard bGt _ _).trans (Finset.sum_le_sum fun j _ =>
    (powLeMul bGt _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem sumLeLog (bGt : NumberFieldMaxCondition) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (g i) ≤ B) : varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_189, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((bGt F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (varLocalHeight (g a)) (varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem detLeCard_3 (bGt : NumberFieldMaxCondition) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, varLocalHeight (A i j) ≤ B) :
    varLocalHeight A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have htermImpl : ∀ π : Equiv.Perm μ, varLocalHeight (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : varLocalHeight (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (prodLeCard bGt _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((bGt F).2 _ 0).2.2.1]
  refine (sumLeLog bGt _ _ (by positivity) fun π _ => htermImpl π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem coeffLeMax_5 (bGt : NumberFieldMaxCondition) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, varLocalHeight (P.coeff m) ≤ A) (hQ : ∀ m, varLocalHeight (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    varLocalHeight ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((bGt F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((bGt F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem coeffLeMax (bGt : NumberFieldMaxCondition) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, varLocalHeight (P.coeff m) ≤ A) (hQ : ∀ m, varLocalHeight (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    varLocalHeight ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((bGt F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem coeffLeA {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, varLocalHeight (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : varLocalHeight ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [valueEqZero_189]

theorem renameLeA {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, varLocalHeight (P.coeff m) ≤ A) (m : κ →₀ ℕ) : varLocalHeight ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, valueEqZero_189]
    exact hA

theorem monomialNonpos_2 (bGt : NumberFieldMaxCondition) {ι : Type} (s m : ι →₀ ℕ) :
    varLocalHeight ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [valueEqZero_122 bGt]
  · rw [valueEqZero_189]

theorem mvPolynomialNonpos_4 (bGt : NumberFieldMaxCondition) {ι : Type} (s : ι) (m : ι →₀ ℕ) : varLocalHeight ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact monomialNonpos_2 bGt _ m


theorem mvPolynomialLeAdd_21 (bGt : NumberFieldMaxCondition) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, varLocalHeight (den.coeff m) ≤ B) (hnum : ∀ l m, varLocalHeight ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : ArithmeticCarrier_2 α β μ →₀ ℕ) : varLocalHeight ((mvPolynomialInProof_28 den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → ArithmeticCarrier_2 α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := coeffLeMax_5 bGt (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact coeffLeA hB (renameLeA hinj hB hden) _ m)
      (renameLeA hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [mvPolynomialInProof_28]
    linarith
  · cases s
    · have h := coeffLeMax_5 bGt (mvPolynomialNonpos_4 (F := F) bGt (Sum.inr (Sum.inl 1)))
        (coeffLeA hB (renameLeA hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [mvPolynomialInProof_28]
      linarith
    · have h := coeffLeMax_5 bGt (mvPolynomialNonpos_4 (F := F) bGt (Sum.inr (Sum.inl 2)))
        (monomialNonpos_2 (F := F) bGt
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [mvPolynomialInProof_28, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := coeffLeMax_5 bGt (mvPolynomialNonpos_4 (F := F) bGt (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (coeffLeMax bGt (coeffLeA le_rfl (monomialNonpos_2 (F := F) bGt
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (coeffLeA le_rfl (mvPolynomialNonpos_4 (F := F) bGt (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [mvPolynomialInProof_28, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem mvPolynomialLeAdd_23 {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (hmonImpl : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (mvPolynomialInProof_28 den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [mvPolynomialInProof_28]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → ArithmeticCarrier_2 α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → ArithmeticCarrier_2 α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [mvPolynomialInProof_28]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → ArithmeticCarrier_2 α β μ) den).trans hden
      omega
    · simp only [mvPolynomialInProof_28]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [mvPolynomialInProof_28]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → ArithmeticCarrier_2 α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := hmonImpl i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end DegreeApplyMonTheory

open DegreeApplyMonTheory in
theorem bGtShort_2 : ArithmeticVariantsCondition_78 := by
  intro bGt short bound cardBound_30 monInProof_3 γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨CsImpl, hCs⟩ := short d μ
  obtain ⟨CardBoxCondition, hCB⟩ := cardBound_30 d
  obtain ⟨argInProof_2, hNdImpl⟩ := bound γ α den
  choose submoduleInProof_35 hNBound_4 using fun l => bound γ α (num l)
  set N : ℕ := argInProof_2 + ∑ l, submoduleInProof_35 l
  have hLeAddRightIdentity_7 : argInProof_2 ≤ N := Nat.le_add_right _ _
  have hSubmoduleIdentity_93 : ∀ l, submoduleInProof_35 l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set TrdegOverCondition : ℕ := ∑ i, Finsupp.degree (mon i)
  have hFinsuppIdentity_14 : ∀ i, Finsupp.degree (mon i) ≤ TrdegOverCondition := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + TrdegOverCondition * k + |CsImpl| + 1 with hW
  set cG : ℝ := N * K + |CardBoxCondition| with rangeConst
  set cm : ℝ := W + |CsImpl| with hcmImpl
  set continuousAtGtDet : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with hDetDistinct_4
  set C : ℝ := k + N * K + (d * (N * K) + |CardBoxCondition|) + cG + (a * k + E * cG) + 2 * W + cm + continuousAtGtDet + (d + 1) * |CardBoxCondition| +
    (N + 2) + ((N + a + E + TrdegOverCondition + 2 : ℕ) : ℝ) + |CsImpl| with hC
  have hMaxEqLeMaxRight_8 := abs_nonneg CardBoxCondition
  have hValueNonneg_74 := abs_nonneg CsImpl
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have n2Impl : 0 ≤ (N : ℝ) * K := by positivity
  have toNNRealSubmodule : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have powBoundInProof_3 : 0 ≤ cG := by rw [rangeConst]; positivity
  have addLePow : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have mulLePow_4 : 0 ≤ W := by
    have : 0 ≤ (TrdegOverCondition : ℝ) * k := by positivity
    linarith
  have coreInProof_4 : 0 ≤ cm := by linarith
  have hMulEqLeTrans : 0 ≤ continuousAtGtDet := by rw [hDetDistinct_4]; positivity
  have hDepthEqBy : 0 ≤ ((d : ℝ) + 1) * |CardBoxCondition| := by positivity
  have hMulIdentityEqAckMonoRight : 0 ≤ ((N + a + E + TrdegOverCondition + 2 : ℕ) : ℝ) := by positivity
  have hC0Impl : 0 ≤ C := by linarith
  refine ⟨C, hC0Impl, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ algebraMapInProof_148 hP hrel
  have hBGtIdentity_2 : 1 ≤ logDiscr F := (bGt F).1
  have hAckBoundEqMulLeOfLeOneLeft : 1 ≤ ρ * J := hBGtIdentity_2.trans hP.discr
  have hJ0Impl : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Impl.le algebraMapInProof_148
  have hJ1 : 1 ≤ J := by linarith
  have hMulLeOfLeOneLeftIdentity_2 : logDiscr F ≤ J := hP.discr.trans hMulEqMulLeOfLeOneLeft_2
  have hMulEqMulLeMulOfNonnegRight : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h hJ0Impl.le
  have hKLeJ : 0 ≤ (k : ℝ) * J := by positivity
  have hMulNonneg_4 : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, varLocalHeight (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJ0Impl.le)
  have hcKImpl : ∀ g, varLocalHeight (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have hAdjoinMembership_2 : ∀ l, varLocalHeight (z l) ≤ K * J := fun l => by linarith [hz l]
  have hLogDiscrIdentity_5 : CardBoxCondition * logDiscr F ≤ |CardBoxCondition| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self CardBoxCondition) (by linarith)).trans (mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 hMaxEqLeMaxRight_8)
  have hLogDiscrEqMulLeMulOfNonnegRight_2 : CsImpl * logDiscr F ≤ |CsImpl| * logDiscr F := mul_le_mul_of_nonneg_right (le_abs_self CsImpl) (by linarith)
  have hLogDiscrEqMulLeMulOfNonnegLeft : |CsImpl| * logDiscr F ≤ |CsImpl| * J := mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 hValueNonneg_74
  set D := derivationInProof_2 c (z ∘ Sum.inl) den with denInProof_12
  have hDle : varLocalHeight D ≤ N * K * J := by
    have h := (hNdImpl.2 F c (K * J) (by linarith) hcKImpl).2 (z ∘ Sum.inl) fun l => hAdjoinMembership_2 _
    have : (argInProof_2 : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hLeAddRightIdentity_7) (by linarith)
    linarith
  obtain ⟨ζ, hValueNonneg_2, hζ, hG, hnorm⟩ := hCB F hd D (varLocalHeight D) hP.denNeZero le_rfl
  have hDetEqBy : varLocalHeight (ζ * D) ≤ cG * J := by rw [rangeConst]; linarith
  have hValuationEqNeZero : varLocalHeight ζ ≤ (d * (N * K) + |CardBoxCondition|) * J := by
    have := mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, varLocalHeight (y i) ≤ TrdegOverCondition * k * J := fun i =>
    (evalLeDegree bGt (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFinsuppIdentity_14 i) (by positivity))
  set hBoxGtQ : ℝ := r * J + TrdegOverCondition * k * J + |CsImpl| * logDiscr F with hInrMvPolynomial
  have hRLeJ_2 : 0 < r * J := mul_pos hr hJ0Impl
  have hByIdentity_44 : 0 ≤ hBoxGtQ := by
    have : 0 ≤ (TrdegOverCondition : ℝ) * k * J := by positivity
    have : 0 ≤ |CsImpl| * logDiscr F := mul_nonneg hValueNonneg_74 (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp hBoxGtQ⌉₊
  have hWithZeroIdentity : 1 ≤ Real.exp hBoxGtQ := Real.one_le_exp hByIdentity_44
  have hExpEqLeCeil_2 : Real.exp hBoxGtQ ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hWithZeroIdentity.trans hExpEqLeCeil_2
  have hw0 : 0 < w := hw1
  have hPosIffNeZeroIdentity : (0 : ℝ) < w := by exact_mod_cast hw0
  have hLogEqLogExp_2 : hBoxGtQ ≤ Real.log w := (Real.log_exp hBoxGtQ).symm.le.trans (Real.log_le_log (Real.exp_pos _) hExpEqLeCeil_2)
  have hLogEqBy_45 : Real.log w ≤ hBoxGtQ + 1 := by
    have hExpEqCeilLtAddOne : (w : ℝ) < Real.exp hBoxGtQ + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (hBoxGtQ + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos hBoxGtQ).le
      linarith
    exact (Real.log_le_log hPosIffNeZeroIdentity h2).trans (Real.log_exp _).le
  have hLogEqLeTrans_2 : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have hInrEqLog_3 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    rw [bGtEq bGt]
    unfold intLogHeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdetImpl, hbdImpl⟩ := hCs F hd y w (r * J) (TrdegOverCondition * k * J) hRLeJ_2.le hy (by linarith) hrel
  have hmle : ∀ b i, varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [hcmImpl]
    linarith [(hbdImpl b i).1]
  have htle : ∀ b, varLocalHeight (t b) ≤ 2 * W * J := fun b => by linarith [(hbdImpl b b).2.1]
  have hvle : ∀ b i, varLocalHeight (v b i) ≤ 2 * W * J := fun b i => by linarith [(hbdImpl b i).2.2]
  set x : ArithmeticCarrier_2 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have logHeightLeFinrank : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = derivationInProof_2 c (z ∘ Sum.inl) g := fun g =>
    monInProof_3 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, varLocalHeight ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((hNdImpl.2 F c (ρ * J) hAckBoundEqMulLeOfLeOneLeft hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hLeAddRightIdentity_7) (by linarith))
  have hnum : ∀ l m, varLocalHeight ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((hNBound_4 l).2 F c (ρ * J) hAckBoundEqMulLeOfLeOneLeft hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hSubmoduleIdentity_93 l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, hValueNonneg_2, hdetImpl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [logHeightLeFinrank, logHeightLeFinrank, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [logHeightLeFinrank, ← denInProof_12, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 2)) - X (Sum.inl (Sum.inl u)) ^ a * X (Sum.inr (Sum.inl 1)) ^ E) = 0
        rw [map_sub, map_mul, map_pow, map_pow, eval_X, eval_X, eval_X]
        exact sub_self _
    · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
        rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) + X (Sum.inr (Sum.inl 3)) *
          X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
      rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
      exact sub_self (t b * y i + (w : 𝓞 F) * v b i)
  ·
    rintro (l | i | b | ⟨b, i, s⟩)
    · exact (hz l).trans (hMulEqMulLeMulOfNonnegRight _ (by linarith))
    · fin_cases i
      · exact hValuationEqNeZero.trans (hMulEqMulLeMulOfNonnegRight _ (by linarith))
      · exact hDetEqBy.trans (hMulEqMulLeMulOfNonnegRight _ (by linarith))
      · show varLocalHeight (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((bGt F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (powLeMul bGt (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (powLeMul bGt (ζ * D) E).trans (mul_le_mul_of_nonneg_left hDetEqBy (Nat.cast_nonneg E))
        have h4 := hMulEqMulLeMulOfNonnegRight (a * k + E * cG) (by linarith)
        linarith
      · show varLocalHeight (w : 𝓞 F) ≤ C * J
        have := hMulEqMulLeMulOfNonnegRight (2 * W) (by linarith)
        linarith
    · show varLocalHeight (t b) ≤ C * J
      have := hMulEqMulLeMulOfNonnegRight (2 * W) (by linarith)
      linarith [htle b]
    · cases s
      · show varLocalHeight (v b i) ≤ C * J
        have := hMulEqMulLeMulOfNonnegRight (2 * W) (by linarith)
        linarith [hvle b i]
      · exact (hmle b i).trans (hMulEqMulLeMulOfNonnegRight _ (by linarith))
  ·
    have := hMulEqMulLeMulOfNonnegRight W (by linarith)
    linarith
  ·
    intro b j
    show varLocalHeight (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * logDiscr F
    have := mul_le_mul_of_nonneg_right (show |CsImpl| ≤ C by linarith) (show 0 ≤ logDiscr F by linarith)
    linarith [(hbdImpl b j).1]
  ·
    show (d : ℝ) * varLocalHeight (ζ * D) ≤ intLogHeight (Algebra.norm ℤ (ζ * D)) + C * logDiscr F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * CardBoxCondition * logDiscr F ≤ ((d : ℝ) + 1) * |CardBoxCondition| * logDiscr F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self CardBoxCondition) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |CardBoxCondition| ≤ C by linarith) (show 0 ≤ logDiscr F by linarith)
    linarith
  ·
    show varLocalHeight (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((bGt F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((bGt F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((bGt F).2 (ζ * D) D).1
    have h4 := detLeCard_3 bGt (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg coreInProof_4 hJ0Impl.le) fun b j => hmle b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ continuousAtGtDet * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [hDetDistinct_4]
      linarith
    have h6Impl := hMulEqMulLeMulOfNonnegRight (cG + N * K + W + continuousAtGtDet) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := mvPolynomialLeAdd_23 (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((hNdImpl.1 _ c).trans hLeAddRightIdentity_7) (fun l => ((hNBound_4 l).1 _ c).trans (hSubmoduleIdentity_93 l)) hFinsuppIdentity_14 q
      have h' : ((mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + TrdegOverCondition + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := mvPolynomialLeAdd_21 bGt (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
