import P.SiegelModularVarieties.UniformOptimalBounds.Uniform
import P.SiegelModularVarieties.UniformOptimalBounds.FieldIdentity
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.Y
open SiegelModularVarieties Matrix MvPolynomial hAddIdentity_13
variable {g : ℕ} {𝓕 : Set (Pt g → ℂ)} {Γ : Subgroup (submoduleAddSubmonoid g)} {S V W W' : Set (Pt g)}

theorem intermediateFieldGt (h : ClosedImpl 𝓕 W) : W ⊆ pNeEval g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem isBoundedAtImInftyGtModularForm (h : ClosedConditionArithmeticAction 𝓕 Γ) (W) : BddAbove (monotoneInProof_2 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, intermediateFieldGt (h2 i).1.1⟩⟩)

theorem dimBound (h : ClosedConditionArithmeticAction 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (isBoundedAtImInftyGtModularForm h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem dimStrictBound (h : ClosedConditionArithmeticAction 𝓕 Γ) (a : ClosedCondition 𝓕 W) (b : ClosedCondition 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := monotoneInProof_2 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (isBoundedAtImInftyGtModularForm h W)
  unfold dim
  generalize sSup (monotoneInProof_2 𝓕 W) = n at c h1 h2
  refine le_csSup (isBoundedAtImInftyGtModularForm h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem wSubsetMaximal (h : ClosedConditionArithmeticAction 𝓕 Γ) {P : Set (Pt g) → Prop} (hP : ∀ Y, P Y → ClosedCondition 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => dimBound h (intermediateFieldGt (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (dimStrictBound h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem arithmeticActionEqEval (τ : Pt g) : arithmeticActionImpl (1 : matrixSymplecticGroup g ℤ) τ = τ := by
  rw [arithmeticActionImpl, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem arithmeticActionSubsetW (h : ClosedConditionArithmeticAction (formsImpl Γ) Γ) (c : ClosedImpl (formsImpl Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = arithmeticActionImpl γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨intermediateFieldGt (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem formsLtDim (h : ClosedConditionArithmeticAction (formsImpl Γ) Γ) (hV : ClosedCondition (formsImpl Γ) V) (l : IsLeast {S | ArithmeticActionCondition Γ S ∧ V ⊆ S} S) {T τ}
    (t : ArithmeticActionCondition Γ T) (d : dim (formsImpl Γ) V + dim (formsImpl Γ) T < dim (formsImpl Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, ClosedConditionCondition (formsImpl Γ) Γ V W ∧ τ ∈ W ∧ dim (formsImpl Γ) W < dim (formsImpl Γ) V := by
  obtain ⟨W, w1Impl, ⟨a, b, c⟩, w2Impl⟩ := wSubsetMaximal h (P := fun Y => ClosedCondition (formsImpl Γ) Y ∧ Y ⊆ V ∧
    polynomialMvPolynomial_2 (formsImpl Γ) Γ Y ≤ dim (formsImpl Γ) T) (fun _ p => p.1) ⟨h.1 τ (intermediateFieldGt hV.1 hτ.1), arithmeticActionSubsetW h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, ArithmeticActionCondition Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = arithmeticActionImpl γ.1 τ} ⊆ S ∧ dim (formsImpl Γ) S = n})
        ⟨T, t, arithmeticActionSubsetW h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [polynomialMvPolynomial_2]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (w2Impl ⟨y, s2, n.trans c⟩ s1.1)⟩, w1Impl ⟨1, Γ.one_mem, (arithmeticActionEqEval τ).symm⟩,
    dimStrictBound h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, ArithmeticActionCondition Γ S ∧ W ⊆ S ∧ dim (formsImpl Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := dimBound h (l.2 ⟨a', b'⟩)
  simp only [polynomialMvPolynomial_2] at c
  omega

theorem evalIdentity_175 {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem evalIdentity_382 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← evalIdentity_175 hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem pNeTotalDegree {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, evalIdentity_382 hP h0, h, mul_zero, mul_zero, map_zero]
theorem generalPosition_12 (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : SubfieldWittVectorCondition K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : IntermediateFieldAdjoinCondition.GeneralPositionImpl K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (pNeTotalDegree hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((evalIdentity_382 hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem generalPositionCard (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, IntermediateFieldAdjoinCondition.GeneralPositionImpl K n {x i}) :
    IntermediateFieldAdjoinCondition.GeneralPositionImpl K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, l2Impl⟩ := ih
    obtain ⟨L', _, expLeNorm, logLeMul⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 expLeNorm
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (logLeMul rfl)) fun y hy => (le_sup_left : L ≤ _) (l2Impl hy)
theorem renameMemK (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem rootInProof_7 (h : ClosedConditionArithmeticAction (formsImpl Γ) Γ) (f : FormsNcardCondition Γ K M ω ω' V) : CardDimCondition Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => ArithmeticActionCondition Γ Y ∧ Y ⊆ V) Q} ⊆ {W | ClosedConditionCondition (formsImpl Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have k1Impl := Nat.sInf_le (s := {n | ∃ S, ArithmeticActionCondition Γ S ∧ Q ⊆ S ∧ dim (formsImpl Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, k2Impl⟩ := Nat.sInf_mem (s := {n | ∃ S, ArithmeticActionCondition Γ S ∧ W ⊆ S ∧ dim (formsImpl Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := dimStrictBound h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [polynomialMvPolynomial_2]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, q1Impl, q2Impl⟩ := wSubsetMaximal h (P := fun Y => ArithmeticActionCondition Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 q2Impl, q1Impl⟩

theorem formsToFinset (h : ClosedConditionArithmeticAction (formsImpl Γ) Γ) (hn : ∀ τ ∈ pNeEval g, spanBound M τ ≠ 0) (f : FormsNcardCondition Γ K M ω ω' V) :
    ClosedConditionFormsCondition_4 Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (Pt g)) (hW : ClosedConditionCondition (formsImpl Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := formsLtDim h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = arithmeticActionImpl γ.1 x} := fun x hx => by_contra fun n => by
    have := dimStrictBound h (h.1 _ (intermediateFieldGt o.1.1 hx)) o.1 ⟨arithmeticActionSubsetW h o.1.1 hx, n⟩
    omega
  obtain ⟨morSubalgebraEndGt, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (formsImpl Γ) W = 0 by omega] at morSubalgebraEndGt
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (arithmeticActionSubsetW h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (intermediateFieldGt hV.1 hτ.1))
  obtain ⟨L, l1, l2Impl, expLeNorm⟩ := generalPositionCard K.toSubfield Finset.univ (matrixIdentity_3 M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, k1Impl, k2Impl, k3, k4⟩ := morSubalgebraEndGt ![c₀, i]
    obtain ⟨L, a, b, c⟩ := generalPosition_12 K.toSubfield k2Impl k3 (x := spanBound M τ ∘ ![c₀, i]) h0 (k4 τ m)
    exact ⟨L, a, b.trans (Nat.le_floor k1Impl), c⟩
  refine ⟨L, l1, by simpa [two_mul] using l2Impl, fun c₁ c => ?_⟩
  have := div_mem (expLeNorm ⟨c, Finset.mem_univ c, rfl⟩) (expLeNorm ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [matrixIdentity_3, matrixIdentity_3, div_div_div_cancel_right₀ h0] at this

theorem pEqZero (f : subgroupRingAut) (hl : MatrixZModCondition g M 𝒯) (hG : FromBlocksMetricCondition g M) (hΓ : Over Γ M) (hV : ClosedCondition (formsImpl Γ) V) :
    ∃ c : Fin (dim (formsImpl Γ) V + 1) → toLexInProof g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (formsImpl Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (spanBound M τ ∘ c) P = 0) → P = 0 := by
  have hmodImpl := f.coeffX_7 g M 𝒯 hl
  obtain ⟨hno, kroneckerMapEqTrace⟩ := f.coeffX_2 _ _ _ _ _ hmodImpl
  obtain ⟨-, -, hidx, -, hclImpl, hinv, -, -⟩ := f.submoduleMatrix_17 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (naturalInProof_48.isLeastEqDim (a := fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) (W' := V) (f.coeffX_13 g M 𝒯 hl Γ hΓ) f.submoduleMatrix_13 hno
    (fun τ hτ => ⟨arithmeticActionEqLinearMap f.coeffX τ, fun γ _ => ⟨arithmeticActionMembership f.coeffX γ hτ, fun δ _ => arithmeticActionIdentity_12 f.coeffX δ γ hτ⟩⟩)
    (fun W hW => ⟨arithmeticActionIdentity_39 f.coeffX hidx hinv Γ hW, fun γ _ => hclImpl γ W hW⟩)
    (fun S hS γ _ => (f.coeffX_9 g M 𝒯 hl).2.1 S hS γ) (inrBoundIff f.coeffX hl hΓ)
    (f.subIff_5 _ _ _ _ _ _ _ _ _ hmodImpl (f.coeffX_12 g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hmodImpl.ne τ₀ (intermediateFieldGt hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.submoduleMatrix_25 _ _ (((f.coeffX_3 _ _ _ _ _ hmodImpl).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (formsImpl Γ) V)).1
    (d.symm.trans (kroneckerMapEqTrace W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => pNeTotalDegree hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (formsImpl Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((evalIdentity_382 hP (x := spanBound M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem toFinsetFilter_2 (x : subgroupRingAut) (hl : MatrixZModCondition g M 𝒯) (hG : FromBlocksMetricCondition g M) (hΓ : Over Γ M) (h : ClosedConditionArithmeticAction (formsImpl Γ) Γ)
    (f : FormsNcardCondition Γ K M ω ω' V) : ClosedConditionFormsCondition_2 Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := pEqZero x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (formsImpl Γ) W < dim (formsImpl Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (formsImpl Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (spanBound M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (formsImpl Γ) W + 2 ≤ dim (formsImpl Γ) V + 1 := by omega
    obtain ⟨e, P, k1Impl, k2Impl, ⟨⟨k, k3, k4⟩, k5⟩, k6⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 k3).trans k1Impl, fun e => k2Impl (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), k4.rename_isHomogeneous, renameMemK K.toSubfield _ k5, fun τ hτ => by
        rw [eval_rename]; exact k6 τ hτ⟩
  choose! k P p1 p2 p3Impl primrecGtPair primrecGt using key
  have hom := IsHomogeneous.prod s P k p3Impl
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    renameMemK K.toSubfield _ (TorCondition.coeffMemK (K := K.toSubfield) s P primrecGtPair)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := formsLtDim h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (primrecGt W hW τ m)

theorem rootInProof_14 (x : subgroupRingAut) (zp : SubgroupFormsCondition) (hl : MatrixZModCondition g M 𝒯) (hG : FromBlocksMetricCondition g M) {C κ} (b : NumberFieldFinrankCondition_5 g M C κ) : SubgroupCoreConditionCondition g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨rootInProof_7 h f, toFinsetFilter_2 x hl hG hΓ h f, formsToFinset h (x.coeffX_7 g M 𝒯 hl).ne f⟩

theorem abcStatementUniform (x : subgroupRingAut) (zp : SubgroupFormsCondition) (hG : FromBlocksUCondition) (u : SiegelOptimalBounds.UniformImpl) : UniformImpl := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.coeffX_16 g).depGt (hG g)).depGt (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, rootInProof_14 x zp l ga b⟩
theorem schemeSettingTop (x : subgroupRingAut) (zp : SubgroupFormsCondition) (good : SubMembershipValuationCondition) (e : SiegelOptimalBounds.ComputableNumberFieldCondition) : ComputableNumberFieldCondition := fun g M hM hd =>
  rootInProof_14 x zp (good g M hM hd).maxIdentity (good g M hM hd).overSpec (e g M hM hd)

theorem goodFactorialBound (x : subgroupRingAut) (hq : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T) (good : SubMembershipValuationCondition) (powBoundInProof_36 : ContainsSpecialLinearCondition_5) (evalMemMul : ValuationConditionSubringCondition_2)
    (eqn : ValuationConditionSubringCondition) (ht : SubringValuationConditionCondition) (ofRealIdentity : ContainsSpecialLinearCondition_3) : GroundNumberFieldCondition := by
  intro g M hM hd Γ hΓ d τ hτ hdegImpl
  have valuationLtOne := good g M hM hd
  generalize hb : E 20 M = b at valuationLtOne
  have factorialBoundIdentity := valuationLtOne.factorialBound
  obtain ⟨e1, e2⟩ := evalMemMul g M b valuationLtOne
  have lv : GaloisOrbitLemmas.subringInProof g M := ⟨dvd_trans ⟨4, rfl⟩ valuationLtOne.dvd, ⟨_, valuationLtOne.maxIdentity, hq g M hM⟩, valuationLtOne.overSpec, _, e1⟩
  have h := ht g M _ lv ⟨valuationLtOne.mono (rBound 30 b), e1, (eqn g M b valuationLtOne lv).mono (up le_rfl)⟩
  rw [addIdentity_3] at h
  have c := ofRealIdentity g M _ (factorialBoundIdentity.E _) (cardLeMinpoly _ valuationLtOne.subalgebraBound_2) hM (cardLeMinpoly _ valuationLtOne.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [addIdentity_3] at c
  have residueEqZero : (0 : ℝ) < N.polynomialIdentity g := by exact_mod_cast N.polynomialIdentityPos g
  have leCiSupBddAboveRangeLe : FlipConditionCondition g (1 / N.polynomialIdentity g) (E (3 + (40 + 30)) b) := (powBoundInProof_36 g _ b factorialBoundIdentity valuationLtOne.subalgebraBound_2 (one_div_pos.2 residueEqZero)
    (by rw [one_div, inv_inv]; exact_mod_cast valuationLtOne.red.2.2)).mono (castLeRBound le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ zilberPinkHeightsIdentity M := by
    refine le_trans (polynomialIdentity_2 factorialBoundIdentity (Le.add (Le.mul Le.ackBound (Le.subInProof_2 le_rfl)) Le.ackBound)) ?_
    rw [← hb, addIdentity_3]
    exact (ackBound_12 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c leCiSupBddAboveRangeLe k
  generalize zilberPinkHeightsIdentity M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ hdegImpl
  obtain ⟨-, t1, t2⟩ := x.coeffX_9 g M _ valuationLtOne.maxIdentity
  obtain ⟨l, -, t3Impl⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, b2Impl, -⟩ := hdegImpl
    exact Module.finrank_pos.trans_le b2Impl
  refine ⟨fixedFieldMemIcc Γ (lieMvPolynomial M τ), ⟨⟨(inrBoundIff x.coeffX valuationLtOne.maxIdentity hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (arithmeticActionEqEval τ).symm⟩,
    fun S' hS' => ?_⟩, hrestInProof x valuationLtOne.maxIdentity hΓ (fun τ hτ => (valuationLtOne.red.1 τ hτ).imp fun _ => valuationLtOne.red.2.1 _) leCiSupBddAboveRangeLe
      ((t3Impl n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (inrBoundIff x.coeffX valuationLtOne.maxIdentity hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (arithmeticActionIdentity_12 x.coeffX δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact arithmeticActionMembership x.coeffX ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end SiegelOptimalBounds.Y
