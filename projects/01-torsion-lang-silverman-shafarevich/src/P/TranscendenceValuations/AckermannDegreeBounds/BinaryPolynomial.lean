import P.TranscendenceValuations.ProjectiveEndomorphisms.LeMulInvIffApplyNonneg
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.B.CommuteDiagonalDiagonalMapTheory
open MvPolynomial IntermediateField Module ValuationHeightToolkit FunctionFieldHeights ProjectiveDynamics DynamicalSmallPoints.ContainsSpecialLinearImpl Arithmetic.V.EffectiveForm Height NumberField Sum Arithmetic Arithmetic.V Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Fintype (card)
noncomputable section

variable {σ α β ι K F : Type} [Field K] [Field F]
abbrev BinaryPolynomialImpl (σ : Type) := MvPolynomial σ ℤ × MvPolynomial σ ℤ
def submoduleMatrixProjectiveVarieties (x : σ → K) (p : BinaryPolynomialImpl σ) : K := aeval x p.1 * (aeval x p.2)⁻¹
def valuationLtOne_5 (x : σ → K) (l : σ) (p : BinaryPolynomialImpl σ) : K := aeval x (pderiv l p.1) * (aeval x p.1)⁻¹ - aeval x (pderiv l p.2) * (aeval x p.2)⁻¹
def lam (x : σ ⊕ ι → K) (I : σ → BinaryPolynomialImpl (σ ⊕ ι)) : Matrix σ σ K := .of fun s t => valuationLtOne_5 x (inl s) (I t)
def frameInProof (l : σ) (p : BinaryPolynomialImpl σ) : Prop := pderiv l p.1 = 0 ∧ pderiv l p.2 = 0
theorem frameInProof.valuationLtOne_5 {l : σ} {p} (h : frameInProof l p) (x : σ → K) : valuationLtOne_5 x l p = 0 := by simp [CommuteDiagonalDiagonalMapTheory.valuationLtOne_5, h.1, h.2]
theorem existsMvPolynomialAeval (e : α → σ) (P : MvPolynomial α ℤ) {l} (h : ∀ o, e o ≠ l) : pderiv l (rename e P) = 0 := by
  classical exact pderiv_eq_zero_of_notMem_vars fun m => let ⟨o, _, k⟩ := mem_vars_rename _ _ m; h o k
theorem algebraMapIdentity (O : ValuationSubring K) (x : σ → K) (l : σ) (h0 : x l ≠ 0) (h1 : 1 + x l ≠ 0) : ∃ p : BinaryPolynomialImpl σ, (Bounded 2 p.1 ∧ Bounded 2 p.2) ∧
    (aeval x p.1 ≠ 0 ∧ aeval x p.2 ≠ 0) ∧ (∀ l', l ≠ l' → frameInProof l' p) ∧ O.valuation (submoduleMatrixProjectiveVarieties x p) = 1 ∧ 1 ≤ O.valuation (valuationLtOne_5 x l p) * valueGroupInProof O ![1, x l] ^ 2 := by
  obtain ⟨k, a, b⟩ := valuationIdentity_116 O h0 (m := valueGroupInProof O ![1, x l]) ((map_one O.valuation).ge.trans
    (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 0))) (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 1))
  have c := boundedDegree_10 (mvPolynomialBound_3 l) one_le_two
  have d := boundedDegree_39 b1Impl (mvPolynomialBound_3 l)
  have e : 1 + (x l)⁻¹ = (1 + x l) * (x l)⁻¹ := by field_simp; ring
  fin_cases k
  · exact ⟨(X l, 1), ⟨c, b1Impl⟩, by simpa using h0, fun _ n => ⟨pderiv_X_of_ne n, by simp⟩, by simpa [submoduleMatrixProjectiveVarieties] using a, by simpa [valuationLtOne_5] using b⟩
  · exact ⟨(1 + X l, 1), ⟨d, b1Impl⟩, by simpa using h1, fun _ n => ⟨by simp [pderiv_X_of_ne n], by simp⟩, by simpa [submoduleMatrixProjectiveVarieties] using a, by simpa [valuationLtOne_5] using b⟩
  refine ⟨(1 + X l, X l), ⟨d, c⟩, by simpa using ⟨h1, h0⟩, fun _ n => ⟨by simp [pderiv_X_of_ne n], pderiv_X_of_ne n⟩,
    (congrArg _ (by simp [submoduleMatrixProjectiveVarieties, e])).trans a, b.trans_eq (congrArg (O.valuation · * _) ?_)⟩
  simp only [valuationLtOne_5, map_add, map_one, aeval_X, Derivation.map_one_eq_zero, pderiv_X_self, zero_add]
  show -(x l)⁻¹ ^ 2 / (1 + (x l)⁻¹) = _
  rw [e]; field_simp; ring
theorem coeffIdentity_2 {R : Type} [CommRing R] [Algebra R K] [Fintype σ] [DecidableEq σ] (D : Derivation R K K) {x : σ → K} {l : σ}
    (h : ∀ l', D (x l') = if l = l' then 1 else 0) {p : BinaryPolynomialImpl σ} (a : aeval x p.1 ≠ 0) (b : aeval x p.2 ≠ 0) : D (submoduleMatrixProjectiveVarieties x p) / submoduleMatrixProjectiveVarieties x p = valuationLtOne_5 x l p := by
  have c : ∀ P : MvPolynomial σ ℤ, D (aeval x P) = aeval x (pderiv l P) := fun P => by simp [ArithmeticUnivCondition.differentialEqAevalAeval, h]
  rw [submoduleMatrixProjectiveVarieties, valuationLtOne_5, D.leibniz, D.leibniz_inv, c, c, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp; ring
variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
theorem triImpl (A : Matrix (α ⊕ β) (α ⊕ β) K) (P : Matrix α α K) (Q : Matrix β β K) (h : ∀ q t, A (inr q) (inl t) = 0)
    (h₁ : ∀ s t, A (inl s) (inl t) = P s t) (h₂ : ∀ s t, A (inr s) (inr t) = Q s t) : A.det = P.det * Q.det := by
  rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₂₁ = 0 from Matrix.ext h, Matrix.det_fromBlocks_zero₂₁,
    show A.toBlocks₁₁ = P from Matrix.ext h₁, show A.toBlocks₂₂ = Q from Matrix.ext h₂]
variable [NumberField F]
theorem finrankBound_3 (B : ℕ) : sizeMvPolynomial B F ≤ (B * B.factorial * 3 : ℕ) * (finrank ℚ F + logNumberField F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have analyticAtInProof : 0 ≤ logNumberField F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
  have h2 : cfInProof F ≤ logNumberField F := div_le_self analyticAtInProof d1
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 3)).le (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans f1))
  rw [sizeMvPolynomial, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast; nlinarith
theorem spec {E : ℕ → ℕ} (matrixInProof_17 : PointsImpl.MvPolynomialCardCondition_8 E) {G : ℕ} (x : (α ⊕ β) ⊕ ι → F) {κ B : Type} [Fintype κ] (p : κ → BinaryPolynomialImpl ((α ⊕ β) ⊕ ι))
    (c : card ((α ⊕ β) ⊕ ι) + card κ ≤ G) (r : ∀ i, ∃ ρ : MvPolynomial (Option α) ℤ, Bounded G ρ ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) ρ = 0 ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) (pderiv none ρ) ≠ 0)
    (b : ∀ k, Bounded G (p k).1 ∧ Bounded G (p k).2) (z : ∀ k, aeval x (p k).1 ≠ 0 ∧ aeval x (p k).2 ≠ 0) (ne : ¬ Exceptional (E G) (x ∘ inl))
    (I : B → α ⊕ β → κ) (st : ∀ γ t l, inl (inl t) ≠ l → frameInProof l (p (I γ (inl t)))) (nz : ∀ γ, (lam x (p ∘ I γ)).det ≠ 0) (a a') :
    sumIdentity_5 (fun v => Real.log (idealEqLog v)) (fun γ => (lam x (p ∘ I γ)).det) (fun γ s => submoduleMatrixProjectiveVarieties x (p (I γ s))) a a' ≤
      (1 / (G + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * sizeMvPolynomial (E G) F := by
  choose Q q0 q1Impl q2Impl using r
  let e : ι → Option α → (α ⊕ β) ⊕ ι := fun i o => o.elim (inr i) (inl ∘ inl)
  have subIdentity_4 : ∀ i, Function.Injective (e i) := by
    rintro i (_ | a) (_ | b) h
    exacts [rfl, absurd h inr_ne_inl, absurd h inl_ne_inr, congrArg some (inl_injective (inl_injective h))]
  have eeImpl : ∀ i, x ∘ e i = fun o => o.elim (x (inr i)) fun t => x (inl (inl t)) := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, tendstoGtAtTop, r1, r2, addBound, zMod_4⟩ : ∃ ρ : ι → MvPolynomial ((α ⊕ β) ⊕ ι) ℤ, (∀ i, Bounded G (ρ i)) ∧ (∀ i, aeval x (ρ i) = 0) ∧
      (∀ i, aeval x (pderiv (inr i) (ρ i)) ≠ 0) ∧ (∀ i j, j ≠ i → pderiv (inr j) (ρ i) = 0) ∧ ∀ i q, pderiv (inl (inr q)) (ρ i) = 0 :=
    ⟨fun i => rename (e i) (Q i), fun i => boundedDegreeRename_3 (q0 i) _, fun i => by rw [aeval_rename, eeImpl, q1Impl], fun i => by
      rw [show pderiv (inr i) (rename (e i) (Q i)) = _ from pderiv_rename (subIdentity_4 i) none _, aeval_rename, eeImpl]
      exact q2Impl i, fun i j h => existsMvPolynomialAeval _ _ (by rintro (_ | o) <;> simp [e, h.symm]), fun i q => existsMvPolynomialAeval _ _ (by rintro (_ | o) <;> simp [e])⟩
  let v : α ⊕ β → (α ⊕ β) ⊕ ι → F := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun i =>
    -aeval x (pderiv (inl s) (ρ i)) / aeval x (pderiv (inr i) (ρ i))
  let v' : α ⊕ β → κ → F := fun s k => (aeval x (p k).2)⁻¹ * ∑ l, v s l * (aeval x (pderiv l (p k).1) - aeval x (pderiv l (p k).2) * submoduleMatrixProjectiveVarieties x (p k))
  have en : ∀ s k, (∀ j, v s (inr j) = 0 ∨ frameInProof (inr j) (p k)) → v' s k / submoduleMatrixProjectiveVarieties x (p k) = valuationLtOne_5 x (inl s) (p k) := fun s k h => by
    have := (z k).1; have := (z k).2
    simp only [v']
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := .univ (α := ι)) fun j _ => (h j).elim (fun e => by rw [e, zero_mul]) fun e => by simp [e.1, e.2]]
    simp only [v, elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, submoduleMatrixProjectiveVarieties, valuationLtOne_5]
    field_simp; ring
  have e1 := fun γ s t => en s (I γ (inl t)) fun j => .inr (st γ t _ inl_ne_inr)
  have hJImpl : ∀ γ, matrixDet_3 (fun k => submoduleMatrixProjectiveVarieties x (p k)) v' (I γ) = (lam x (p ∘ I γ)).det := fun γ => by
    have := fun q t => (st γ t (inl (inr q)) (by simp)).valuationLtOne_5 x
    rw [triImpl (lam x (p ∘ I γ)) (.of fun s t => valuationLtOne_5 x (inl (inl s)) (p (I γ (inl t)))) (.of fun s t => valuationLtOne_5 x (inl (inr s)) (p (I γ (inr t)))) this
      (fun _ _ => rfl) fun _ _ => rfl]
    exact triImpl _ _ _ (fun q t => (e1 γ (inr q) t).trans (this q t)) (fun s t => e1 γ (inl s) t) fun q q' =>
      en (inr q) (I γ (inr q')) fun j => .inl (by simp [v, zMod_4])
  rw [← _root_.funext hJImpl]
  exact (matrixInProof_17 G _ ι κ ρ _ _ c (fun i => boundedDegree_10 (tendstoGtAtTop i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) b F x v _ v' ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal fun i => aeval x (pderiv (inr i) (ρ i)) from
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, addBound i j, Ne.symm], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by rw [addBound i j h, map_zero, mul_zero]]
      simp [v, div_mul_cancel₀ _ (r2 i)]⟩ (fun k => ⟨(z k).2, (mul_comm _ _).trans (inv_mul_cancel_right₀ (z k).2 _)⟩)
    fun s k => mul_inv_cancel_left₀ (z k).2 _).resolve_left ne (fun w => I (a w)) (fun w => I (a' w)) (fun _ => hJImpl _ ▸ nz _) fun _ => hJImpl _ ▸ nz _

theorem evalIdentity (g : ℕ) : ∃ E : ℕ → ℕ, E (T 12 g) ≤ T 30 g ∧ PointsImpl.MvPolynomialCardCondition_8 E := by
  refine ⟨_, ?_, adjoinRootMaximalIdeal⟩
  refine cMFieldProperties 14 12 ?_
  generalize T 12 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.subInProof_2 (j := 0) le_rfl).add Le.ackBound).pow Le.ackBound).add Le.ackBound).pow Le.ackBound
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.ackBound Le.ackBound
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.ackBound (Le.pow Le.ackBound (Le.pow Le.ackBound c))).add Le.ackBound
attribute [local irreducible] T in
set_option maxHeartbeats 800000 in
theorem pow (hcAnd : CharZeroExceptionalCondition) (cd : MvPolynomialBoundedDegreeCondition_8) (evalEqSuccAbove : NumberFieldPointCondition_8) (ms : CharZeroNumberFieldCondition_2) : NumberFieldSubfieldCondition := by
  intro F ι _ _ _ n ν k g r c S y M κ H neBotIffMemIff coeffIffRange valuationSubringInProof_2 H0 valuationSubringLoc ne hH D U hD hU g₀ a f h h' g0Impl q0 ta aevalMemSubmodule_2 loc
  classical
  obtain ⟨-, t2, t3Impl, univPiFinset⟩ := evalEqSuccAbove M.L F _ (Sum.elim M.ξ M.η) M.z
  let e : (S ⊕ Fin n × Fin ν) ⊕ ι → ι ⊕ Fin n × Fin ν := Sum.elim (Sum.map (↑) id) inl
  have cs : card ((S ⊕ Fin n × Fin ν) ⊕ ι) ≤ g := by have := M.evalEqZero_3.2.1; simp only [Fintype.card_sum] at this ⊢; omega
  have cS : card (S ⊕ Fin n × Fin ν) ≤ g := le_trans (by rw [Fintype.card_sum (β := ι)]; omega) cs
  have g2 : g + 2 + g ≤ T 1 g := le_trans (by nlinarith) (sq1Impl g)
  have impLieMem : g + 2 + (g + 2) ≤ T 7 g := cMFieldProperties 1 1 ((Le.subInProof_2 (by omega)).add (Le.subInProof_2 (by omega)))
  have mem : ∀ {x}, QuotOfSize (T 7 g) (Sum.elim M.ξ M.η) x → x ∈ M.z.A := fun h => M.aMembership_2 _ (quotOfSize_10 h (unfoldContainsSpecialLinearLe (by omega) le_rfl))
  have w1Impl : ∀ l, QuotOfSize 1 (Sum.elim M.ξ M.η) (Sum.elim M.ξ M.η l) := fun l => by simpa using quotOfSizeAeval_2 (mvPolynomialBound_3 l) id
  have equivPerm : ∀ l, submoduleAddSubmonoid M.z (Sum.elim M.ξ M.η l) (Sum.elim c y l) := fun l => by
    have := aevalIdentity_2 (mem (quotOfSize_10 (w1Impl l) (by omega)))
    rcases l with i | q
    exacts [this.imp fun _ h => ⟨h.1, h.2.trans (M.val.1 i)⟩, this.imp fun _ h => ⟨h.1, h.2.trans (M.val.2 q)⟩]
  obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim M.ξ M.η ∘ e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim c y ∘ e := ⟨_, rfl⟩
  have nonnegativeStarIdentity := submoduleAddSubmonoid.ev (ξ := X) (t := x) (z := M.z) fun l => by rw [hX, hx]; exact equivPerm (e l)
  have injectiveNeSubmatrix : ∀ t, X (inl (inl t)) = M.ξ t := fun _ => congrFun hX _
  have mvPolynomialGt_2 : ∀ {G P}, Bounded G P → QuotOfSize G (Sum.elim M.ξ M.η) (aeval X P) := fun b => by rw [hX]; exact quotOfSizeAeval_2 b e
  obtain ⟨_, isAdicCompleteIdeal⟩ := cardLeN_4 (S := {p : BinaryPolynomialImpl ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded (g + 2) p.1 ∧ Bounded (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0})
    ((Set.encard_le_encard fun p h => h.1).trans (mvPolynomialLeCard cd))
  generalize hQ : {p : BinaryPolynomialImpl ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded (g + 2) p.1 ∧ Bounded (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0} = Q at *
  have mQ := fun p : Q => hQ.ge p.2
  have lieLeNorm := fun {P} (b : Bounded (g + 2) P) n => (nonnegativeStarIdentity P).fderivIdentity n (mem (computableGt_4 (quotOfSize_10 (mvPolynomialGt_2 b) (by omega))))
  let B := {I : S ⊕ Fin n × Fin ν → Q // (∀ t l, inl (inl t) ≠ l → frameInProof l (I (inl t)).1) ∧ (lam X ((↑) ∘ I)).det ≠ 0}
  have qjImpl : ∀ I : B, QuotOfSize (T 7 g) (Sum.elim M.ξ M.η) (lam X ((↑) ∘ I.1)).det := fun I => quotOfSize_10 (quotOfSizeCard_6 (g := 13 * (g + 1)) fun s t => by
      obtain ⟨⟨p, q⟩, -⟩ := mQ (I.1 t)
      rw [lam, Matrix.of_apply, valuationLtOne_5, sub_eq_add_neg]
      exact quotOfSize_10 (computableGtAdd_2 (computableGtMul_2 (mvPolynomialGt_2 (continuousAtEqHasStrictFDerivAt p _)) (computableGt_4 (mvPolynomialGt_2 p))) (computableGt_50 (computableGtMul_2 (mvPolynomialGt_2 (continuousAtEqHasStrictFDerivAt q _)) (computableGt_4 (mvPolynomialGt_2 q))))) (by omega))
    (cMFieldProperties 5 0 ((Le.subInProof_2 (cardLeMinpoly 0 cS)).primrecGtFactorial.mul ((((Le.subInProof_2 (cardLeMinpoly 0 cS)).mul (Le.mul Le.ackBound ((Le.subInProof_2 (j := 0) (xBound_2 0 g)).add Le.ackBound))).add Le.ackBound))))
  have sj : ∀ I : B, submoduleAddSubmonoid M.z (lam X ((↑) ∘ I.1)).det (lam x ((↑) ∘ I.1)).det := fun I => submoduleAddSubmonoid.det fun s t =>
    ((nonnegativeStarIdentity _).mul (lieLeNorm (mQ _).1.1 (mQ _).2.1).2).intermediateFieldGt ((nonnegativeStarIdentity _).mul (lieLeNorm (mQ _).1.2 (mQ _).2.2).2)
  have k1Impl : T 8 (g + 2 + card ((S ⊕ Fin n × Fin ν) ⊕ ι)) ≤ T 10 g := sumIffAeval (le_trans (by omega) g2)
  obtain ⟨E, hE, matrixInProof_17⟩ := evalIdentity g
  have fs := spec matrixInProof_17 (G := T 12 g) x ((↑) : Q → _) (cMFieldProperties 2 10 ((Le.subInProof_2 (cardLeMinpoly 10 cs)).add (((Le.subInProof_2 k1Impl).mul (Le.subInProof_2 k1Impl)).lamInProof_2 isAdicCompleteIdeal)))
    (fun i => (hcAnd F S (fun t => c t) (c i) k (fun ⟨P, p0, p1, p2⟩ => ne ⟨rename inl P, (map_ne_zero_iff _ (rename_injective _ inl_injective)).2 p0,
      boundedDegree_10 (boundedDegreeRename_3 p1 _) (cardLeMinpoly 30 neBotIffMemIff), by rwa [aeval_rename]⟩) ((M.alg i).imp fun P p => ⟨p.1, p.2.1, submoduleAddSubmonoid.aevalIff (z := M.z) (by
        rw [← p.2.2]; refine submoduleAddSubmonoid.ev ?_ P; rintro (_ | t); exacts [equivPerm (inl i), equivPerm (inl t)])⟩)).imp fun _ h => ⟨boundedDegree_10 h.1 (cMFieldProperties 3 0
          ((Le.pow Le.ackBound (Le.subInProof_2 (cardLeMinpoly 0 neBotIffMemIff))).mul (Le.subInProof_2 (cardLeMinpoly 0 neBotIffMemIff)))), by rw [hx]; exact h.2⟩)
    (fun p => ⟨boundedDegree_10 (mQ p).1.1 (boxInProof (le_trans (by omega) g2)), boundedDegree_10 (mQ p).1.2 (boxInProof (le_trans (by omega) g2))⟩)
    (fun p => ⟨(lieLeNorm (mQ p).1.1 (mQ p).2.1).1, (lieLeNorm (mQ p).1.2 (mQ p).2.2).1⟩) (fun ⟨P, p0, p1, p2⟩ => ne ⟨P, p0, boundedDegree_10 p1 hE, by
      rw [← p2, hx]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))⟩) (B := B) (↑) (fun I => I.2.1) fun I => ((sj I).fderivIdentity I.2.2 (mem (computableGt_4 (qjImpl I)))).1
  choose h₁ f1 f2 using aevalMemSubmodule_2
  obtain ⟨ι₁, _, a', a1, a2, a3, a4Impl⟩ := t3Impl _ _ _ n ta
  obtain ⟨ι₂, _, b', b1Impl, -, b3Impl, b4Impl⟩ := t2 _ _ _ _ _ _ (univPiFinset _ _ _ _ f2) (t3Impl _ _ _ (2 * r) (univPiFinset S 1 (fun t O => valueGroupInProof O ![1, M.ξ t]) (fun t => varLocalHeight ![1, c t]) fun t => by
    have v : (fun i => M.z.val (![1, M.ξ t] i)) = ![1, c t] := _root_.funext (Fin.forall_fin_two.2 ⟨submoduleAddSubmonoid.val ⟨1, rfl, map_one _⟩, M.val.1 t⟩)
    exact ⟨_, inferInstance, ![1, M.ξ t], Fin.forall_fin_two.2 ⟨⟨q1Impl, one_mem _⟩, w1Impl (inl t), mem (quotOfSize_10 (w1Impl (inl t)) (by omega))⟩,
      v.trans_ne fun z => one_ne_zero (congrFun z 0), fun _ => rfl, congrArg varLocalHeight v⟩))
  have hContDiffEqContDiffFst : card S ≤ card ι := (Fintype.card_coe S).trans_le S.card_le_univ
  have coreInProof_4 : card (Fin n) * g + 2 * r * (card S * 1) ≤ T 7 g := cMFieldProperties 3 0 (((Le.subInProof_2 (cardLeMinpoly 0 ((Fintype.card_fin n).trans_le valuationSubringInProof_2))).mul (Le.subInProof_2 (xBound_2 0 g))).add
    ((Le.mul Le.ackBound (Le.subInProof_2 (j := 0) (cardLeMinpoly 0 coeffIffRange))).mul (Le.subInProof_2 (cardLeMinpoly 0 (by rw [Fintype.card_sum] at cS; omega)))))
  have hMulEqLeTrans : n * g ≤ T 7 g := le_trans (by rw [Fintype.card_fin]; omega) coreInProof_4
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have m := ms M.L F _ _ ι₁ ι₂ B _ (T 7 g) r _ _ M.z a' b' (g₀ ^ n) (fun I => (lam X ((↑) ∘ I.1)).det) (fun I s => submoduleMatrixProjectiveVarieties X (I.1 s))
    (finrank ℚ F * (H + sizeMvPolynomial (E (T 12 g)) F))
    ⟨M.evalEqZero_3.1, cardLeMinpoly 7 (M.evalEqZero_3.2.1.trans neBotIffMemIff), fun l => (M.evalEqZero_3.2.2 l).imp fun _ h => ⟨h.1, boundedDegree_10 h.2.1 (cardLeMinpoly 7 neBotIffMemIff), h.2.2⟩⟩ (cardLeMinpoly 7 coeffIffRange)
    (fun _ h => M.aMembership_2 _ (quotOfSize_10 h (sumIffAeval le_rfl))) (fun z => a2 (_root_.funext fun i => (congrArg M.z.val (congrFun z i)).trans (aevalIdentity_2 M.z.A.zero_mem).aevalIff)) (pow_ne_zero _ g0Impl) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [quotOfSize_10 (computableGtPow_6 q0 n) hMulEqLeTrans, quotOfSize_10 (a1 i).1 hMulEqLeTrans, quotOfSize_10 (b1Impl i).1 coreInProof_4])
    (fun I => ⟨I.2.2, qjImpl I, fun s => ⟨mul_ne_zero (mQ _).2.1 (inv_ne_zero (mQ _).2.2), quotOfSize_10 (computableGtMul_2 (mvPolynomialGt_2 (mQ _).1.1) (computableGt_4 (mvPolynomialGt_2 (mQ _).1.2))) impLieMem⟩⟩)
    (fun O o => ?_) fun α β => ?_
  · have analyticAtInProof : 0 ≤ logNumberField F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have l1 : ((r * (E (T 12 g) * (E (T 12 g)).factorial * 3) + T 50 (T 7 g) : ℕ) : ℝ) ≤ (T 70 g : ℕ) := Nat.cast_le.2 (cMFieldProperties 6 58
      (((Le.subInProof_2 (cardLeMinpoly 58 coeffIffRange)).mul ((((Le.subInProof_2 (boxInProof hE)).mul (Le.subInProof_2 (j := 0) (boxInProof hE)).primrecGtFactorial).mul Le.ackBound))).add (Le.subInProof_2 (sumIffAeval le_rfl))))
    have l2Impl := mul_le_mul_of_nonneg_left (finrankBound_3 (F := F) (E (T 12 g))) (Nat.cast_nonneg r)
    have expLeNorm := Finset.sum_le_card_nsmul .univ _ _ fun i _ => f1 i
    have logLeMul := (Finset.sum_le_card_nsmul .univ (fun t : S => varLocalHeight ![1, c t]) _ fun t _ => hH (inl t)).trans
      (nsmul_le_nsmul_left H0 (hContDiffEqContDiffFst.trans (Nat.le_self_pow two_ne_zero _)))
    have addBound_3 := mul_le_mul_of_nonneg_left logLeMul (Nat.cast_nonneg r)
    have addLePow_2 := mul_le_mul_of_nonneg_right l1 (add_nonneg (zero_le_one.trans d1) analyticAtInProof)
    have powerSeriesCardLe := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T 50 (T 7 g))) (le_add_of_le_of_nonneg d1 analyticAtInProof)
    rw [(div_eq_iff (by linarith)).1 a4Impl, (div_eq_iff (by linarith)).1 b4Impl, mul_left_comm, mul_comm, mul_comm _ (finrank ℚ F : ℝ), ← mul_add,
      ← mul_add] at m
    replace m := le_of_mul_le_mul_left m (by linarith)
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul r, Nat.cast_mul 2, Nat.cast_ofNat] at expLeNorm addBound_3 addLePow_2 m
    linarith
  · choose u u1 primrecGtUnpair wittVector using loc O o
    choose p q p1 p2 p3Impl primrecGtPair using fun i b => (hU i (u i) (u1 i)).2 b
    choose w c1 c2 c3Impl ofNatCond ofNatCond_2 using fun t : S => algebraMapIdentity O X (inl (inl t)) ((injectiveNeSubmatrix t).trans_ne (M.evalEqZero_3.1.ne_zero (inl t))) fun z =>
      M.evalEqZero_3.1.transcendental (inl t) (show IsAlgebraic ℚ (M.ξ t) by rw [← injectiveNeSubmatrix, eq_neg_of_add_eq_zero_right z]; exact isAlgebraic_one.neg)
    let ε : Fin n → ι ⊕ Fin ν → (S ⊕ Fin n × Fin ν) ⊕ ι := fun i => Sum.elim inr fun b => inl (inr (i, b))
    have hAevalIdentity_11 : ∀ i P, aeval X (rename (ε i) P : MvPolynomial _ ℤ) = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun i P => by
      rw [aeval_rename, hX]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))
    have primrecGt := fun i b => (primrecGtPair i b).symm.trans_ne (mul_ne_zero (p3Impl i b) (O.valuation.ne_zero_iff.1 ((primrecGtUnpair i b).trans_ne one_ne_zero)))
    have mulVecAddMulVecSmul := fun i b => (mul_inv_eq_iff_eq_mul₀ (p3Impl i b)).2 ((primrecGtPair i b).symm.trans (mul_comm _ _))
    let I : S ⊕ Fin n × Fin ν → Q := Sum.elim (fun t => ⟨w t, hQ.le ⟨⟨boundedDegree_10 (c1 t).1 le_add_self, boundedDegree_10 (c1 t).2 le_add_self⟩, c2 t⟩⟩) fun s =>
      ⟨(rename (ε s.1) (p s.1 s.2), rename (ε s.1) (q s.1 s.2)), hQ.le ⟨⟨boundedDegree_10 (boundedDegreeRename_3 (p1 _ _) _) le_self_add, boundedDegree_10 (boundedDegreeRename_3 (p2 _ _) _) le_self_add⟩,
        (hAevalIdentity_11 _ _).trans_ne (primrecGt _ _), (hAevalIdentity_11 _ _).trans_ne (p3Impl _ _)⟩⟩
    have dt : (lam X ((↑) ∘ I)).det = (∏ t, valuationLtOne_5 X (inl (inl t)) (w t)) * ∏ i, (aevalInProof_3 (D i) (u i)).1 := by
      have e0 : ∀ i, (aevalInProof_3 (D i) (u i)).1 = (Matrix.of fun b b' => (D i b (u i b') / u i b').1).det := fun i =>
        (adjoin κ (Set.range fun b => M.η (i, b))).val.toRingHom.map_det (Matrix.of fun b b' => D i b (u i b') / u i b')
      rw [← Matrix.det_diagonal (n := S), Finset.prod_congr rfl fun i _ => e0 i,
        ← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine triImpl _ _ _ (fun q t => (c3Impl t (inl (inr q)) (by simp)).valuationLtOne_5 X) (fun s t => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ => ?_
      · obtain rfl | z := eq_or_ne s t
        · rw [Matrix.diagonal_apply_eq]; rfl
        rw [Matrix.diagonal_apply_ne _ z]
        exact (c3Impl t (inl (inl s)) fun k => z (inl_injective (inl_injective k)).symm).valuationLtOne_5 X
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      change valuationLtOne_5 X (inl (inr (i, b))) (rename (ε i') (p i' b'), rename (ε i') (q i' b')) = _
      obtain rfl | z := eq_or_ne i i'
      · let W : ι ⊕ Fin ν → adjoin κ (Set.range fun b => M.η (i, b)) := Sum.elim (fun l => algebraMap κ _ ⟨_, valuationSubringLoc l⟩) fun b => ⟨_, subset_adjoin _ _ ⟨b, rfl⟩⟩
        have eW : ∀ P : MvPolynomial _ ℤ, (aeval W P).1 = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun P =>
          (ArithmeticUnivCondition.mvPolynomialIdentity_26 (adjoin κ _).val.toRingHom W P).trans (congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl)))
        have := congrArg Subtype.val (coeffIdentity_2 (D i b) (x := W) (l := inr b) (by
          rintro (l | l); exacts [(D i b).map_algebraMap _, (hD i b l).trans (by simp)]) (p := (p i b', q i b'))
          (fun z => primrecGt i b' ((eW _).symm.trans (congrArg Subtype.val z))) fun z => p3Impl i b' ((eW _).symm.trans (congrArg Subtype.val z)))
        rw [show submoduleMatrixProjectiveVarieties W _ = u i b' from Subtype.ext ((congrArg₂ (· * ·⁻¹) (eW _) (eW _)).trans (mulVecAddMulVecSmul i b'))] at this
        rw [Matrix.blockDiagonal_apply_eq, Matrix.of_apply, this]
        have j : Function.Injective (ε i) := by
          rintro (_ | _) (_ | _) h
          exacts [congrArg inl (inr_injective h), absurd h inr_ne_inl, absurd h inl_ne_inr,
            congrArg inr (congrArg Prod.snd (inr_injective (inl_injective h)))]
        change valuationLtOne_5 X (ε i (inr b)) _ = _
        simp only [valuationLtOne_5, pderiv_rename j, hAevalIdentity_11, ← eW]; rfl
      have o : ∀ s, ε i' s ≠ inl (inr (i, b)) := by
        rintro (_ | _) k
        exacts [inr_ne_inl k, z (congrArg Prod.fst (inr_injective (inl_injective k))).symm]
      rw [Matrix.blockDiagonal_apply_ne _ _ _ z, valuationLtOne_5, existsMvPolynomialAeval (ε i') (p i' b') o, existsMvPolynomialAeval (ε i') (q i' b') o, map_zero, zero_mul, zero_mul, sub_zero]
    refine ⟨⟨I, c3Impl, dt.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ z => by simpa [z] using ofNatCond_2 t)
      (Finset.prod_ne_zero_iff.2 fun i _ z => (hU i _ (u1 i)).1 (Subtype.ext z)))⟩, ?_, ?_⟩
    · rintro (t | s)
      · exact ofNatCond t
      change O.valuation (aeval X (rename (ε s.1) (p s.1 s.2)) * (aeval X (rename (ε s.1) (q s.1 s.2)))⁻¹) = 1
      rw [hAevalIdentity_11, hAevalIdentity_11, mulVecAddMulVecSmul, primrecGtUnpair]
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => wittVector i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => ofNatCond_2 l) r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul] at h2
    change _ ≤ O.valuation (lam X ((↑) ∘ I)).det ^ r * _
    rw [dt, a3, b3Impl, map_pow, map_mul, map_prod, map_prod, ← mul_pow (O.valuation g₀), mul_pow (∏ t, _), mul_comm (_ ^ r) (_ ^ r), mul_mul_mul_comm]
    exact h1.trans (le_mul_of_one_le_right' (by simpa only [injectiveNeSubmatrix] using h2))
  rw [_root_.funext fun I => (sj I).val, show (fun (I : B) s => M.z.val (submoduleMatrixProjectiveVarieties X (I.1 s))) = fun I s => submoduleMatrixProjectiveVarieties x (I.1 s) from
    _root_.funext fun I => _root_.funext fun s => ((nonnegativeStarIdentity _).mul (lieLeNorm (mQ _).1.2 (mQ _).2.2).2).val, mul_add]
  refine (fs α β).trans (add_le_add ?_ le_rfl)
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ F * H) fun l _ => by
    refine le_trans (le_of_eq ?_) ((logHeight_comp_le ![1, 0] _).trans ((div_le_iff₀' (by linarith)).1 (hH (e l))))
    rw [logHeight₁_eq_logHeight, hx]
    exact congrArg _ (_root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((cardLeMinpoly 12 cs).trans (Nat.le_succ _)))

end
end EffectiveElimination.B.CommuteDiagonalDiagonalMapTheory
