module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

private theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, he⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _, by simp⟩

private theorem coeffEqOne_2 {K : Type} [Field K] [CharZero K] {P : Polynomial K} {x : K} (hP : P ≠ 0)
    (hx : P.eval x = 0) : ∃ n, (Polynomial.derivative^[n] P).eval x = 0 ∧
      (Polynomial.derivative (Polynomial.derivative^[n] P)).eval x ≠ 0 := by
  have hm : 0 < P.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hP).2 hx
  obtain ⟨n, hn⟩ : ∃ n, P.rootMultiplicity x = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  refine ⟨n, Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  have h := Polynomial.eval_iterate_derivative_rootMultiplicity (p := P) (t := x)
  have h0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hP
  rw [hn, Function.iterate_succ_apply'] at h
  rw [hn] at h0
  rw [h, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h0

private theorem algOfSizePolynomial {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) (E : FieldCharZeroCharZeroQuotData) {g : ℕ}
    {P : Polynomial E.K} (hd : P.natDegree ≤ g) (hc : ∀ j, AlgOfSize g E.y (P.coeff j)) (n k : ℕ) :
    AlgOfSize (G^[3] g) E.y ((Polynomial.derivative^[n] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  by_cases hk : k + n ≤ g
  · have hc₁ : AlgOfSize (G g) E.y (P.coeff (k + n)) := algOfSize (hG.bLePow 1 g) (hc _)
    have hc₂ : AlgOfSize (G (G g)) E.y (P.coeff (k + n)) := algOfSize (hG.bLePow 2 g) (hc _)
    have hb : (((k + n).descFactorial n : ℕ) : ℤ).natAbs ≤ 2 ^ G g := by
      rw [Int.natAbs_natCast]
      calc (k + n).descFactorial n ≤ (k + n) ^ n := Nat.descFactorial_le_pow _ _
        _ ≤ (g + 2) ^ (g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ 2 ^ G g := Nat.lt_two_pow_self.le
    have h₁ := (hA E (G g) _ _ hc₁ hc₁).2.2.2.2.2 _ hb
    have h₂ := (hA E (G (G g)) _ _ h₁ hc₂).2.1
    rw [Int.cast_natCast] at h₂
    exact h₂
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact algOfSize (by have := hG.addLeMax 3 g; omega) (algOfSize_2 _)

private abbrev MatrixConditionCarrier (τ : Type) (g : ℕ) : Type := τ ⊕ (Fin (g + 1) ⊕ Unit)

private def mvPolynomialInProof_230 {τ : Type} {g : ℕ} (k : Fin (g + 1)) (o : Option τ) : MatrixConditionCarrier τ g :=
  o.elim (Sum.inr (Sum.inl k)) Sum.inl

private def equations {τ : Type} (g : ℕ) (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) :
    MatrixConditionCarrier τ g → MvPolynomial (MatrixConditionCarrier τ g) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (mvPolynomialInProof_230 k) (R k))
    fun _ => ∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ))

private theorem pderivEqZero_3 {σ ι : Type} (f : σ → ι) (p : MvPolynomial σ ℤ) {l : ι}
    (hl : ∀ s, f s ≠ l) : pderiv l (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f p h)
  exact hl s hs

private theorem univEmbedding_2 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] {g : ℕ} (y : τ → K)
    (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) (Q : Polynomial K) (x : K) (pt : MatrixConditionCarrier τ g → K)
    (hpy : ∀ t, pt (Sum.inl t) = y t) (hpq : ∀ k, pt (Sum.inr (Sum.inl k)) = Q.coeff k)
    (hpx : pt (Sum.inr (Sum.inr ())) = x) (hNatDegreeLeN_2 : Q.natDegree < g + 1) (hQ : Q.eval x = 0)
    (hQ' : (Polynomial.derivative Q).eval x ≠ 0)
    (hR0Impl : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (R k) = 0)
    (hR1 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (pderiv none (R k)) ≠ 0) :
    AevalPderivCondition (Finset.univ.map Function.Embedding.inl) (equations g R) pt := by
  classical
  have hcomp : ∀ k, pt ∘ mvPolynomialInProof_230 k = fun o : Option τ => o.elim (Q.coeff k) y := fun k => by
    funext o; cases o <;> simp [mvPolynomialInProof_230, hpq, hpy]
  have hinj : ∀ k : Fin (g + 1), Function.Injective (mvPolynomialInProof_230 (τ := τ) k) := fun k a b h => by
    cases a <;> cases b <;> simp_all [mvPolynomialInProof_230]
  have hsum : aeval pt (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) :
      MvPolynomial (MatrixConditionCarrier τ g) ℤ) = Q.eval x := by
    rw [Polynomial.eval_eq_sum_range' hNatDegreeLeN_2, ← Fin.sum_univ_eq_sum_range]
    simp [hpq, hpx]
  have hderImpl : aeval pt (pderiv (Sum.inr (Sum.inr ())) (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) *
      X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (MatrixConditionCarrier τ g) ℤ)) = (Polynomial.derivative Q).eval x := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ hNatDegreeLeN_2, ← Fin.sum_univ_eq_sum_range]
    simp [Derivation.leibniz, Derivation.leibniz_pow, hpq, hpx]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨fun i hi => ?_, fun v hvImpl hd => ?_⟩
  · rcases i with t | k | u
    · exact absurd (by simp) hi
    · simp only [equations, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp]
      exact hR0Impl k
    · simp only [equations, Sum.elim_inr]
      rw [hsum]
      exact hQ
  · have hT : ∀ t, v (Sum.inl t) = 0 := fun t => hvImpl _ (by simp)
    have hc : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      have h := hd (Sum.inr (Sum.inl k)) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl k))] at h
      · simp only [equations, Sum.elim_inr, Sum.elim_inl] at h
        rw [show (Sum.inr (Sum.inl k) : MatrixConditionCarrier τ g) = mvPolynomialInProof_230 k none from rfl, pderiv_rename (hinj k),
          aeval_rename, hcomp] at h
        exact (mul_eq_zero.1 h).resolve_right (hR1 k)
      · intro l _ hl
        rcases l with t | k' | u
        · simp [hT t]
        · have hk : k' ≠ k := fun h => hl (by rw [h])
          simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [pderivEqZero_3 _ _ fun s => by cases s <;> simp [mvPolynomialInProof_230, Ne.symm hk], map_zero, mul_zero]
        · simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [pderivEqZero_3 _ _ fun s => by cases s <;> simp [mvPolynomialInProof_230], map_zero, mul_zero]
      · simp
    have hx : v (Sum.inr (Sum.inr ())) = 0 := by
      have h := hd (Sum.inr (Sum.inr ())) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ()))] at h
      · simp only [equations, Sum.elim_inr] at h
        rw [hderImpl] at h
        exact (mul_eq_zero.1 h).resolve_right hQ'
      · intro l _ hl
        rcases l with t | k | u
        · simp [hT t]
        · simp [hc k]
        · exact absurd rfl hl
      · simp
    funext l
    rcases l with t | k | u
    · exact hT t
    · exact hc k
    · exact hx

private theorem algOfSizeElim {K τ β : Type} [CommRing K] [Fintype τ] {a : ℕ} (p : τ ⊕ β → K) (x : K)
    (h : AlgOfSize a (fun t : (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) => p t) x) :
    AlgOfSize a (p ∘ Sum.inl) x := by
  classical
  obtain ⟨H, hH, hb, he⟩ := h
  let e : τ ≃ (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) :=
    Equiv.ofBijective (fun t => ⟨Sum.inl t, by simp⟩) ⟨fun a b h => by simpa using h, fun ⟨i, hi⟩ => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hi
      exact ⟨t, rfl⟩⟩
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH ?_, MvPolynomialBoundedDegreeCondition.boundedDegreeRename hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    have hf : ((fun o : Option τ => o.elim x (p ∘ Sum.inl)) ∘ Option.map e.symm) =
        fun o => o.elim x fun t => p t := by
      funext o
      cases o with
      | none => rfl
      | some t => exact congrArg p (congrArg Subtype.val (e.apply_symm_apply t))
    rw [hf]
    exact he

theorem liftCondition_14 : LiftCondition_7 := by
  intro G G' hL hS E g P x hτ hP hd hc hx
  classical
  obtain ⟨hA, -, -, -, -, -, hCellsIdentity, -, -, hEt, -, -⟩ := hS
  have hG : ValuationCondition G := hL.1
  obtain ⟨n, hQ, hQ'⟩ := coeffEqOne_2 hP hx
  have hNatDegreeLeN_2 : (Polynomial.derivative^[n] P).natDegree < g + 1 := by
    have := Polynomial.natDegree_iterate_derivative P n
    omega
  have hq := algOfSizePolynomial hG hA E hd hc n
  generalize Polynomial.derivative^[n] P = Q at hQ hQ' hNatDegreeLeN_2 hq
  choose R hRb hR0Impl hR1 using fun k : Fin (g + 1) => hCellsIdentity E _ _ (hq k)
  have h4 : ∀ b, G (G^[3] b) = G^[4] b := fun b => (Function.iterate_succ_apply' G 3 b).symm
  have hcard : card (MatrixConditionCarrier E.τ g) ≤ G^[4] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.addLeMax 1 g
    have h2 := hG.up (hG.add_memInProof h1 h1) (show 2 ≤ 4 by norm_num)
    simp only [MatrixConditionCarrier, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hbdImpl : ∀ i ∉ (Finset.univ.map Function.Embedding.inl : Finset (MatrixConditionCarrier E.τ g)),
      Bounded (G^[4] g) (equations g R i) := by
    intro i hi
    rcases i with t | k | u
    · exact absurd (by simp) hi
    · exact MvPolynomialBoundedDegreeCondition.boundedDegreeRename (MvPolynomialBoundedDegreeCondition.boundedDegree (h4 g).le (hRb k)) _
    · have htermImpl : ∀ k ∈ (Finset.univ : Finset (Fin (g + 1))), Bounded (g + 1)
          (X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (MatrixConditionCarrier E.τ g) ℤ) :=
        fun k _ => MvPolynomialBoundedDegreeCondition.boundedDegree (by have := k.2; omega)
          (MvPolynomialBoundedDegreeCondition.boundedDegree_3 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _) (MvPolynomialBoundedDegreeCondition.boundedDegree_4 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _) k))
      have hs := MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 _ _ htermImpl
      rw [Finset.card_univ, Fintype.card_fin] at hs
      refine MvPolynomialBoundedDegreeCondition.boundedDegree ?_ hs
      have h1 : g + 1 ≤ G^[1] g := hG.addLeMax 1 g
      exact hG.up (hG.add_memInProof h1 h1) (show 2 ≤ 4 by norm_num)
  have hE := hEt (G^[4] g) (MatrixConditionCarrier E.τ g) E.K (Finset.univ.map Function.Embedding.inl) (equations g R)
    (Sum.elim E.y (Sum.elim (fun k : Fin (g + 1) => Q.coeff k) fun _ => x)) hcard hbdImpl
    (univEmbedding_2 E.y R Q x _ (fun _ => rfl) (fun _ => rfl) rfl hNatDegreeLeN_2 hQ hQ' hR0Impl hR1) (Sum.inr (Sum.inr ()))
  have hy := algOfSizeElim _ x hE
  refine algOfSize ?_ hy
  exact hL.le (Function.iterate_succ_apply' G 4 g).ge (by norm_num)

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
