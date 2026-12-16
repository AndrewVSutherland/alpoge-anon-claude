import P.PureShimuraBounds.PolydiscPointCounting.AnalyticOnNhdTail
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.PolydiscPointCounting.LenEq

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting
open MvPolynomial Finset
open scoped Classical
variable {s : ℕ} {ζ : V s} {κ τ ι : Type} {d d' L L' R R' j k : ℕ} {Q Q' : MvPolynomial κ ℂ} {F : ℕ → ℕ}

theorem SubmoduleCompletionMvPolynomialData.idLeG (h : SubmoduleCompletionMvPolynomialData ζ F) (R : ℕ) : R ≤ F R := (ValInvImpTheory.powIdentity_2 le_rfl).trans (h.grImpl.le R)
theorem SubmoduleCompletionMvPolynomialData.le (h : SubmoduleCompletionMvPolynomialData ζ F) (k R : ℕ) : R ≤ F^[k] R := Function.id_le_iterate_of_id_le h.idLeG k R
theorem SubmoduleCompletionMvPolynomialData.mono (h : SubmoduleCompletionMvPolynomialData ζ F) (R : ℕ) (l : j ≤ k) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le h.idLeG l R
theorem SubmoduleCompletionMvPolynomialData.factorialBound (h : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl R) (k : ℕ) : ContainsSpecialLinearImpl (F^[k] R) := le_trans b (h.le k R)
theorem SubmoduleCompletionMvPolynomialData.valuationBound_10 (h : SubmoduleCompletionMvPolynomialData ζ F) (l : R ≤ R') (k : ℕ) : F^[k] R ≤ F^[k] R' := h.grImpl.mono.iterate k l
theorem powBoundInProof_347 (F : ℕ → ℕ) (j k R : ℕ) : F^[j] (F^[k] R) = F^[j + k] R := (Function.iterate_add_apply ..).symm
theorem SubmoduleCompletionMvPolynomialData.powBoundInProof_5 (h : SubmoduleCompletionMvPolynomialData ζ F) {x : ℕ} (p : x ≤ A j (F^[k] R)) (l : j ≤ 9 := by decide) : x ≤ F^[k + 1] R :=
  (ValInvImpTheory.up p l).trans ((h.grImpl.le _).trans_eq (Function.iterate_succ_apply' F k R).symm)
theorem SubmoduleCompletionMvPolynomialData.powBoundInProof_11 (h : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl R) {x : ℕ} (p : x ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule^[j] (F^[k] R)) (l : j ≤ 16384 := by decide) : x ≤ F^[k + 1] R :=
  h.powBoundInProof_5 (j := 1) (p.trans (AckLeAckLtAckRightTheory.powBoundUnfold (h.factorialBound b k) l))
theorem SubmoduleCompletionMvPolynomialData.pairIdentity (h : SubmoduleCompletionMvPolynomialData ζ F) (k R : ℕ) : F 0 ≤ F^[k + 1] R := (h.grImpl.mono R.zero_le).trans (h.mono R (j := 1) (by omega))
theorem SubmoduleCompletionMvPolynomialData.sLeCard (h : SubmoduleCompletionMvPolynomialData ζ F) (k R : ℕ) : s ≤ F^[k + 1] R := h.up.1.trans (h.pairIdentity k R)

abbrev ringHomEqSupport (w : κ →₀ ℕ) : ℕ := w.sum fun _ e => e
variable (ζ) in
abbrev ez : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (ζ i)) X)
variable (ζ d L Q) in
def subringInProof_37 : Prop := ∃ P, SiegelOptimalBounds.GaussianRealDistCondition.TotalDegreeCondition d L P ∧ Q = ez ζ P
theorem monomialIdentity_70 (u : Fin s →₀ ℕ) (w : κ →₀ ℕ) (c : ℤ) : ez ζ (monomial (u.sumElim w) c) = monomial w (aeval ζ (monomial u c)) := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
  simp [Function.comp_def]
theorem sumElimEqAdd (u : τ →₀ ℕ) (w : κ →₀ ℕ) : ringHomEqSupport (u.sumElim w) = ringHomEqSupport u + ringHomEqSupport w := Finsupp.sum_sumElim _ _ _
theorem mEqSumElim (m : τ ⊕ κ →₀ ℕ) : ∃ (u : τ →₀ ℕ) (w : κ →₀ ℕ), m = u.sumElim w :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply m).symm⟩
theorem sumElimIff_2 {u u' : τ →₀ ℕ} {w w' : κ →₀ ℕ} : u.sumElim w = u'.sumElim w' ↔ u = u' ∧ w = w' :=
  ⟨fun h => ⟨Finsupp.ext fun i => DFunLike.congr_fun h (.inl i), Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)⟩, fun h => by rw [h.1, h.2]⟩
theorem subringEqSupport {P : MvPolynomial κ ℤ} (h : SiegelOptimalBounds.GaussianRealDistCondition.TotalDegreeCondition d L P) (a : d ≤ R) (b : L ≤ R) : TotalDegreeCondition R P := ⟨h.1.trans a, fun m => by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  by_cases c : m ∈ P.support
  exacts [(single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) c).trans (h.2.trans b), by simp [notMem_support_iff.1 c]]⟩
theorem subringInProof_37.residueIdentity (h : subringInProof_37 ζ d L Q) (a : d ≤ R) (b : L ≤ R) : MvPolynomialAevalCondition_8 ζ R Q := h.imp fun _ h => ⟨subringEqSupport h.1 a b, h.2⟩
theorem MvPolynomialAevalCondition_8.mono (h : MvPolynomialAevalCondition_8 ζ R Q) (l : R ≤ R') : MvPolynomialAevalCondition_8 ζ R' Q :=
  h.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩
theorem MvPolynomialAevalCondition_8.isHomogeneousDvdCastRingHom [Fintype κ] (h : MvPolynomialAevalCondition_8 ζ R Q) (l : R ≤ R') (n : s + Fintype.card κ ≤ R') : subringInProof_37 ζ R (AckLeAckLtAckRightTheory.finrankEqSubmodule^[2] R') Q := h.imp fun P h =>
  ⟨⟨h.1.1, (sum_le_card_nsmul _ _ R fun m _ => by have := h.1.2 m; rwa [← Int.natCast_natAbs, Nat.cast_le] at this).trans
    (AckLeAckLtAckRightTheory.mulLeMax (AckLeAckLtAckRightTheory.cardBound_8 (by simpa using n) (h.1.1.trans l)) (l.trans (AckLeAckLtAckRightTheory.bLePow_2 _)))⟩, h.2⟩
theorem MvPolynomialAevalCondition_8.monoImp [Fintype κ] (h : MvPolynomialAevalCondition_8 ζ R Q) (o : SubmoduleCompletionMvPolynomialData ζ F) (l : R ≤ F^[k + 1] R') (n : Fintype.card κ ≤ F^[k + 1] R') :
    subringInProof_37 ζ R (AckLeAckLtAckRightTheory.finrankEqSubmodule^[3] (F^[k + 1] R')) Q :=
  h.isHomogeneousDvdCastRingHom (R' := AckLeAckLtAckRightTheory.finrankEqSubmodule (F^[k + 1] R')) (l.trans (AckLeAckLtAckRightTheory.bLePow_2 _)) (by nlinarith [AckLeAckLtAckRightTheory.idealLeValuationBound (F^[k + 1] R'), o.sLeCard k R'])
namespace subringInProof_37
theorem mono (h : subringInProof_37 ζ d L Q) (a : d ≤ d') (b : L ≤ L') : subringInProof_37 ζ d' L' Q := h.imp fun _ h => ⟨h.1.mono a b, h.2⟩
theorem aevalIff : subringInProof_37 ζ d L (0 : MvPolynomial κ ℂ) := ⟨0, .aevalIff _ _, (map_zero _).symm⟩
theorem ackMembership : subringInProof_37 ζ 0 1 (1 : MvPolynomial κ ℂ) := ⟨1, .ackMembership, (map_one _).symm⟩
theorem X (i : κ) : subringInProof_37 ζ 1 1 (X i) := ⟨MvPolynomial.X (.inr i), .X _, by simp⟩
theorem add (h : subringInProof_37 ζ d L Q) (h' : subringInProof_37 ζ d L' Q') : subringInProof_37 ζ d (L + L') (Q + Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.add h', (map_add _ _ _).symm⟩
theorem intermediateFieldGt (h : subringInProof_37 ζ d L Q) (h' : subringInProof_37 ζ d L' Q') : subringInProof_37 ζ d (L + L') (Q - Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.intermediateFieldGt h', (map_sub _ _ _).symm⟩
theorem mul (h : subringInProof_37 ζ d L Q) (h' : subringInProof_37 ζ d' L' Q') : subringInProof_37 ζ (d + d') (L * L') (Q * Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.mul h', (map_mul _ _ _).symm⟩
theorem existsCharZeroIsAlgClosed (h : subringInProof_37 ζ d L Q) : subringInProof_37 ζ d L (-Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.existsCharZeroIsAlgClosed, (map_neg _ _).symm⟩
theorem pow (h : subringInProof_37 ζ d L Q) (n : ℕ) : subringInProof_37 ζ (n * d) (L ^ n) (Q ^ n) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.pow n, (map_pow _ _ _).symm⟩
theorem smul (h : subringInProof_37 ζ d L Q) (c : ℤ) : subringInProof_37 ζ d (c.natAbs * L) (c • Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.smul c, (map_zsmul _ _ _).symm⟩
theorem int (c : ℤ) : subringInProof_37 ζ 0 c.natAbs (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using (ackMembership (ζ := ζ) (κ := κ)).smul c
theorem contDiffAtEqFderiv_2 (c : ℕ) : subringInProof_37 ζ 0 c (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using int (ζ := ζ) (κ := κ) c
theorem mprInProof {L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, subringInProof_37 ζ d (L i) (p i)) : subringInProof_37 ζ d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .mprInProof S h, by rw [map_sum]; exact sum_congr rfl e⟩
theorem inlMemInr {d L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, subringInProof_37 ζ (d i) (L i) (p i)) :
    subringInProof_37 ζ (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .inlMemInr S h, by rw [map_prod]; exact prod_congr rfl e⟩
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial κ ℂ)} (h : ∀ i j, subringInProof_37 ζ d L (M i j)) :
    subringInProof_37 ζ (Fintype.card ι * d) ((Fintype.card ι).factorial * L ^ Fintype.card ι) M.det := by
  choose P h e using h
  exact ⟨_, .det (A := .of P) h, by rw [AlgHom.map_det]; congr 1; ext1 i j; exact e i j⟩
theorem optionEquivLeftEqZero (w : κ →₀ ℕ) : subringInProof_37 ζ (ringHomEqSupport w) 1 (monomial w 1) :=
  ⟨_, (SiegelOptimalBounds.GaussianRealDistCondition.TotalDegreeCondition.monomialMemFinsupp (Finsupp.sumElim 0 w)).mono (by rw [← ringHomEqSupport, sumElimEqAdd]; simp) le_rfl, by rw [monomialIdentity_70]; simp⟩
theorem natDegreeNeEval (h : subringInProof_37 ζ d L Q) (ψ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (g : ∀ w k, k + ringHomEqSupport w ≤ d → ∃ e, k + e ≤ d' ∧ subringInProof_37 ζ e L' (ψ (monomial w 1))) : subringInProof_37 ζ d' (L * L') (ψ Q) := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (mprInProof (L := fun m => (P.coeff m).natAbs * L') _ fun m q => ?_).mono le_rfl (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h.2)
  obtain ⟨u, w, rfl⟩ := mEqSumElim m
  obtain ⟨e, l, z⟩ := g w (ringHomEqSupport u) ((sumElimEqAdd u w).ge.trans ((le_totalDegree q).trans h.1))
  have c : subringInProof_37 ζ (ringHomEqSupport u) 1 (C (aeval ζ (monomial u (1 : ℤ))) : MvPolynomial τ ℂ) :=
    ⟨_, (SiegelOptimalBounds.GaussianRealDistCondition.TotalDegreeCondition.monomialMemFinsupp (u.sumElim 0)).mono (by rw [← ringHomEqSupport, sumElimEqAdd]; simp) le_rfl, by rw [monomialIdentity_70]; rfl⟩
  convert ((c.mul z).mono l (one_mul _).le).smul (P.coeff (u.sumElim w)) using 1
  rw [monomialIdentity_70, ← smul_eq_C_mul, ← map_smul, ← map_zsmul, smul_monomial, smul_monomial, smul_eq_mul, mul_one, ← map_zsmul, smul_monomial,
    smul_eq_mul, mul_one]
theorem aeval (h : subringInProof_37 ζ d L Q) {g : κ → MvPolynomial τ ℂ} (a : 1 ≤ d') (b : 1 ≤ L') (z : ∀ i, subringInProof_37 ζ d' L' (g i)) :
    subringInProof_37 ζ (d * d') (L * L' ^ d) (MvPolynomial.aeval g Q) := h.natDegreeNeEval (MvPolynomial.aeval g).toLinearMap fun w k l => ⟨ringHomEqSupport w * d', by nlinarith, by
  have := inlMemInr w.support fun i _ => (z i).pow (w i)
  rw [prod_pow_eq_pow_sum, ← sum_mul] at this
  show subringInProof_37 ζ _ _ (MvPolynomial.aeval g (monomial w 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono le_rfl (Nat.pow_le_pow_right b (le_add_self.trans l))⟩
theorem rename (h : subringInProof_37 ζ d L Q) (e : κ → τ) : subringInProof_37 ζ d L (rename e Q) := by
  simpa [rename_eq_aeval, Function.comp_def] using h.aeval (g := fun i => MvPolynomial.X (e i)) le_rfl le_rfl fun i => X _
theorem evalGt_2 (h : subringInProof_37 ζ d L Q) (i : κ) : subringInProof_37 ζ d (L * d) (pderiv i Q) := h.natDegreeNeEval (MvPolynomial.pderiv i).toLinearMap fun w k l => ⟨ringHomEqSupport w, l, by
  have := ((contDiffAtEqFderiv_2 (w i)).mul (optionEquivLeftEqZero (ζ := ζ) (w - .single i 1))).mono (d' := ringHomEqSupport w) (L' := d) (by
    rw [zero_add]; exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl)
    (by rw [mul_one]; exact (Finsupp.le_degree i w).trans (le_add_self.trans l))
  show subringInProof_37 ζ _ _ (MvPolynomial.pderiv i (monomial w 1))
  rwa [pderiv_monomial, one_mul, ← mul_one (w i : ℂ), ← C_mul_monomial]⟩
theorem prodGt {Q : MvPolynomial (Option κ) ℂ} (h : subringInProof_37 ζ d L Q) (i : ℕ) : subringInProof_37 ζ d L ((optionEquivLeft ℂ κ Q).coeff i) := by
  have := h.natDegreeNeEval (d' := d) (L' := 1) ((Polynomial.lcoeff _ i).restrictScalars ℂ ∘ₗ (optionEquivLeft ℂ κ).toLinearMap) fun w k l => ⟨ringHomEqSupport w, l, by
    show subringInProof_37 ζ _ _ ((optionEquivLeft ℂ κ (monomial w 1)).coeff i)
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
    split_ifs
    exacts [(optionEquivLeftEqZero _).mono (by rw [ringHomEqSupport, ringHomEqSupport, Finsupp.sum_option_index _ _ (by simp) (by simp)]; exact le_add_self) le_rfl, aevalIff]⟩
  rwa [mul_one] at this
theorem evalLeRange_2 (h : subringInProof_37 ζ d L Q) {B : ℝ} (b : 1 ≤ B) (z : ∀ i, ‖ζ i‖ ≤ B) {x : κ → ℂ} (y : ∀ i, ‖x i‖ ≤ B) : ‖eval x Q‖ ≤ L * B ^ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun m => ((P.coeff m).natAbs : ℝ) * B ^ d) fun m q => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity))
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  refine mul_le_mul (by simp) ((prod_le_prod₀ (g := fun i => B ^ m i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (by positivity) (by positivity)
  · rw [map_pow, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _; cases i <;> simp [z, y]
  · rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ b ((le_totalDegree q).trans h.1)
end subringInProof_37

theorem MvPolynomialAevalCondition_8.aevalEqZero_4 (h : MvPolynomialAevalCondition_8 ζ R Q) (w : κ →₀ ℕ) : (w ∈ Q.support → ringHomEqSupport w ≤ R) ∧ ∃ P : MvPolynomial (Fin s) ℤ, TotalDegreeCondition R P ∧ aeval ζ P = Q.coeff w := by
  obtain ⟨P, h, rfl⟩ := h
  choose u v e using @mEqSumElim κ (Fin s)
  have q : (ez ζ P).coeff w = ∑ m ∈ P.support with v m = w, aeval ζ (monomial (u m) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [sum_filter]; exact sum_congr rfl fun m _ => by conv_lhs => rw [congrArg monomial (e m), monomialIdentity_70, coeff_monomial]
  have l : ∀ m ∈ P.support, ringHomEqSupport (u m) + ringHomEqSupport (v m) ≤ R := fun m q => by rw [← sumElimEqAdd, ← e]; exact (le_totalDegree q).trans h.1
  refine ⟨fun c => ?_, ∑ m ∈ P.support with v m = w, monomial (u m) (P.coeff m), ⟨totalDegree_finsetSum_le fun m c =>
    (totalDegree_monomial_le _ _).trans (le_self_add.trans (l m (mem_filter.1 c).1)), fun t => ?_⟩, by rw [map_sum]; exact q.symm⟩
  · obtain ⟨m, c, -⟩ := exists_ne_zero_of_sum_ne_zero (q ▸ mem_support_iff.1 c)
    exact (mem_filter.1 c).2 ▸ le_add_self.trans (l m (mem_filter.1 c).1)
  rw [coeff_sum, sum_eq_single (t.sumElim w) (fun m c n => by
    rw [coeff_monomial, if_neg fun c' => n (by rw [e m, c', (mem_filter.1 c).2])]) fun c => by
      rw [notMem_support_iff.1 fun c' => c (mem_filter.2 ⟨c', (sumElimIff_2.1 (e _)).2.symm⟩)]; simp, coeff_monomial]
  split_ifs
  exacts [h.2 _, by simp]
theorem MvPolynomialAevalCondition_8.asIdealEqP (h : MvPolynomialAevalCondition_8 ζ R Q) : Q.totalDegree ≤ R := Finset.sup_le fun w c => (h.aevalEqZero_4 w).1 c
theorem subringInProof_37.asIdealEqP (h : subringInProof_37 ζ d L Q) : Q.totalDegree ≤ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m c => ?_
  obtain ⟨u, w, rfl⟩ := mEqSumElim m
  rw [monomialIdentity_70]; exact (totalDegree_monomial_le _ _).trans (le_add_self.trans ((sumElimEqAdd u w).ge.trans ((le_totalDegree c).trans h.1)))
theorem MvPolynomialAevalCondition_8.lo (h : MvPolynomialAevalCondition_8 ζ R Q) (o : SubmoduleCompletionMvPolynomialData ζ F) {w : κ →₀ ℕ} (z : Q.coeff w ≠ 0) : 1 ≤ F R * ‖Q.coeff w‖ := by
  obtain ⟨P, a, e⟩ := (h.aevalEqZero_4 w).2; rw [← e] at z ⊢; exact o.lo R P a z
theorem MvPolynomialAevalCondition_8.supportMonomial_35 (a : Q.totalDegree ≤ d) (h : ∀ w ∈ Q.support, ∃ P : MvPolynomial (Fin s) ℤ, TotalDegreeCondition R P ∧ aeval ζ P = Q.coeff w) : MvPolynomialAevalCondition_8 ζ (R + d) Q := by
  choose! P h e using h
  refine ⟨∑ w ∈ Q.support, ∑ u ∈ (P w).support, monomial (u.sumElim w) ((P w).coeff u), ⟨totalDegree_finsetSum_le fun w c =>
    totalDegree_finsetSum_le fun u c' => (totalDegree_monomial_le _ _).trans ((sumElimEqAdd u w).trans_le
      (add_le_add ((le_totalDegree c').trans (h w c).1) ((le_totalDegree c).trans a))), fun m => ?_⟩, ?_⟩
  · obtain ⟨u, w, rfl⟩ := mEqSumElim m
    simp only [coeff_sum, coeff_monomial, sumElimIff_2, ite_and, sum_ite_eq']
    by_cases c : w ∈ Q.support
    · rw [sum_eq_single w (fun _ _ n => by simp [n]) fun n => (n c).elim]
      split_ifs
      exacts [((h w c).2 u).trans (by omega), by simp; positivity, by simp; positivity]
    · rw [sum_eq_zero fun v q => by simp [show v ≠ w from fun e => c (e ▸ q)]]; simp; positivity
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine sum_congr rfl fun w c => ?_
    rw [map_sum, ← e w c]
    conv_lhs => rw [(P w).as_sum, map_sum, map_sum]
    exact sum_congr rfl fun u _ => (monomialIdentity_70 _ _ _).symm
theorem MvPolynomialAevalCondition_8.supportMonomialContainsSpecial (h : MvPolynomialAevalCondition_8 ζ R Q) {Q' : MvPolynomial τ ℂ} (a : Q'.totalDegree ≤ d) (g : ∀ w ∈ Q'.support, ∃ v, Q'.coeff w = Q.coeff v) :
    MvPolynomialAevalCondition_8 ζ (R + d) Q' := .supportMonomial_35 a fun w c => by obtain ⟨v, e⟩ := g w c; exact e ▸ (h.aevalEqZero_4 v).2
open ValInvImpTheory in
theorem logLeFinrank {σ : Type} [Fintype σ] (b : ContainsSpecialLinearImpl R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, TotalDegreeCondition R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (coeffEqSupport b (a := 1) (by norm_num))
  exact ValInvImpTheory.finrankEqSubmodule b (.trans (by omega) (ad b o (powIdentity_2 le_rfl))) (ValInvImpTheory.finrankEqSubmodule b o (powIdentity_2 n))
theorem cardIff_2 [Fintype κ] (b : ContainsSpecialLinearImpl R') (l : R ≤ R') (n : s + Fintype.card κ ≤ R') :
    ∃ S : Finset (MvPolynomial κ ℂ), S.card ≤ A 3 R' ∧ ∀ Q, Q ∈ S ↔ MvPolynomialAevalCondition_8 ζ R Q := by
  obtain ⟨f, c⟩ := logLeFinrank b (σ := Fin s ⊕ κ) (by simpa using n) (S := {P | TotalDegreeCondition R P}) fun P h => ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
  have := Fintype.ofFinite {P : MvPolynomial (Fin s ⊕ κ) ℤ | TotalDegreeCondition R P}
  refine ⟨univ.image fun P : {P : MvPolynomial (Fin s ⊕ κ) ℤ | TotalDegreeCondition R P} => ez ζ P.1, card_image_le.trans (by rwa [card_univ, ← Nat.card_eq_fintype_card]), fun Q => ?_⟩
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨P, e⟩ => ⟨P.1, P.2, e.symm⟩, fun ⟨P, h, e⟩ => ⟨⟨P, h⟩, e.symm⟩⟩

variable {r : ℕ} (T : MvPolynomial (Option (Fin r)) ℂ) (p : V r)
theorem univIdentity_5 : ringHomBound T p = (optionEquivLeft ℂ _ T).map (eval p) := by
  unfold ringHomBound
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.map_mul, a] <;> simp
theorem coeffEqEval_3 (i : ℕ) : (ringHomBound T p).coeff i = eval p ((optionEquivLeft ℂ _ T).coeff i) := by rw [univIdentity_5, Polynomial.coeff_map]
theorem natDegreeLeTotalDegree_5 : (ringHomBound T p).natDegree ≤ T.totalDegree := by
  rw [univIdentity_5]; exact Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _))
theorem evalIdentity_156 (y : ℂ) : (ringHomBound T p).eval y = eval (fun o => o.elim y p) T := by
  unfold ringHomBound
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.eval_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.eval_mul, a] <;> simp
theorem derivativeEqPderiv : (ringHomBound T p).derivative = ringHomBound (pderiv none T) p := by
  unfold ringHomBound
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, map_add, Polynomial.derivative_mul, pderiv_mul, a] <;> simp

end PureShimuraBounds.PolydiscPointCounting
