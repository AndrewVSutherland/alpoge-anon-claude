import P.TranscendenceValuations.TrdegIntermediateFields.SubfieldCountableCondition
import P.TranscendenceValuations.CurvePlaces.LeAddRightOfLeAck
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ProjectiveEndomorphisms.LengthSingletonLengthAppend
import P.TranscendenceValuations.BoundedComplexityLifts.Bounded

set_option autoImplicit false
noncomputable section
namespace UniformPoints.AckMonoRightAckTheory.Y
open MvPolynomial IntermediateField Set GT UniformBounds UniformBoundedness.ReductionModP.J Module
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K}

theorem elimGt_38 {O : ValuationSubring K} {r : ℕ} (w : Fin r → K) (tb : IsTranscendenceBasis k z) (l : n ≤ r + 1)
    (h : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (aeval w P) = 1) {π : K} (p0 : π ≠ 0) (p : O.valuation π < 1) :
    IsTranscendenceBasisValuation k O (fun o : Option (Fin r) => o.elim π w) none := by
  have ind : AlgebraicIndependent k w := algebraicIndependent_iff.2 fun P e => by
    by_contra n0
    have := h P n0
    rw [e, map_zero] at this
    exact zero_ne_one this
  have mem : ∀ a : Algebra.adjoin k (range w), ∃ P, aeval w P = a.1 := fun a => (Algebra.adjoin_range_eq_range_aeval k w).le a.2
  have tr : Transcendental (Algebra.adjoin k (range w)) π := fun a => by
    obtain ⟨t, ht, c, c0, e⟩ := a.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero p0)
    have evalAtomInProof : t ∈ O := by
      clear e
      induction ht using Algebra.adjoin_induction with
      | mem x hx => rw [mem_singleton_iff.1 hx]; exact (O.valuation_le_one_iff _).1 p.le
      | algebraMap r =>
        obtain ⟨P, e⟩ := mem r
        by_cases P0 : P = 0
        · rw [P0, map_zero] at e
          exact (show (0 : K) = algebraMap _ K r from e) ▸ O.zero_mem
        · exact (O.valuation_le_one_iff _).1 (((congrArg O.valuation e).symm.trans (h P P0)).le)
      | add x y _ _ a b => exact add_mem a b
      | mul x y _ _ a b => exact mul_mem a b
    obtain ⟨P, q⟩ := mem c
    have := h P fun P0 => c0 (Subtype.ext (by rw [← q, P0, map_zero]; rfl))
    rw [q, show c.1 = π * t from e.symm, map_mul] at this
    exact this.not_lt ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 evalAtomInProof)).trans_lt p)
  refine ⟨(AlgebraicIndependent.option_iff.2 ⟨ind, tr⟩).isTranscendenceBasis_of_trdeg_le_of_finite ?_, p, fun P P0 v => ?_⟩
  · rw [← tb.cardinalMk_eq_trdeg]
    simpa using (by exact_mod_cast l : (n : Cardinal) ≤ r + 1)
  · obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P some (Option.some_injective _) fun x hx => by
      rcases x with _ | x
      exacts [absurd hx v, ⟨x, rfl⟩]
    rw [aeval_rename]
    exact h Q fun e => P0 (by rw [e, map_zero])

theorem aevalDistinct_20 {g : K} (r : Regular D m g) (g0Impl : g ≠ 0) (m0 : 0 < m) {O : ValuationSubring K} (d : KillKillData k O) :
    ∃ u : Fin n → K, ValuationHeightToolkit.aevalInProof_3 D u ≠ 0 ∧ g / ValuationHeightToolkit.aevalInProof_3 D u ^ m ∈ O ∧ ∀ l, O.valuation (u l) = 1 := by
  obtain ⟨a, u, e⟩ := r O d.1 d.2
  have : ∀ i, ∃ w, O.valuation w = 1 ∧ ∀ a, D a w = D a (u i) := fun i => by
    rcases ((O.valuation_le_one_iff _).2 (u i).2).eq_or_lt with e | e
    · exact ⟨_, e, fun _ => rfl⟩
    · exact ⟨1 + u i, O.valuation.map_one_add_of_lt e, fun _ => by simp⟩
  choose w p q using this
  have j : ValuationHeightToolkit.aevalInProof_3 D w = (∏ i, (w i)⁻¹) * (Matrix.of fun i j => D i (u j)).det := by
    rw [ValuationHeightToolkit.aevalInProof_3, ← Matrix.det_mul_row]
    exact congrArg _ (Matrix.ext fun x y => by simp [q, div_eq_inv_mul])
  have v : O.valuation (ValuationHeightToolkit.aevalInProof_3 D w) = O.valuation (Matrix.of fun i j => D i (u j)).det := by simp [j, p]
  have n0 : O.valuation (Matrix.of fun i j => D i (u j)).det ≠ 0 := (map_ne_zero _).2 fun c => g0Impl (by rw [e, c, zero_pow m0.ne', mul_zero])
  refine ⟨w, (map_ne_zero O.valuation).1 (v ▸ n0), (O.valuation_le_one_iff _).1 ?_, p⟩
  rw [e, map_div₀, map_mul, map_pow, map_pow, v, mul_div_cancel_right₀ _ (pow_ne_zero _ n0)]
  exact (O.valuation_le_one_iff _).2 a.2

variable [CharZero k]
theorem notForallTopLeIff (uniformBounds : UpdateSubringCondition) (fg : IntermediateFieldCharZeroCondition k K) {O : ValuationSubring K} {r : ℕ} (w : Fin r → K) (tb : IsTranscendenceBasis k z) (l : n ≤ r + 1) (oneLtValuation : O ≠ ⊤)
    (h : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (aeval w P) = 1) : KillKillData k O := by
  obtain ⟨a, m⟩ : ∃ a, a ∉ O := not_forall.1 fun c => oneLtValuation (top_le_iff.1 fun a _ => c a)
  have a0 : a ≠ 0 := fun e => m (e ▸ O.zero_mem)
  refine (uniformBounds k K fg _ O _ none (elimGt_38 w tb l h (inv_ne_zero a0) ?_)).1
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (not_le.1 fun c => m ((O.valuation_le_one_iff _).1 c))
theorem existsBasisDerivation (F : subringInProof_4 z D) : ∃ B : Basis (Fin n) K (Derivation k K K), ∀ i, B i = D i := by
  have := F.totalDegreeEqAeval_2
  have s : ∀ (c : Fin n → K) (a : K) (T : Finset (Fin n)), (∑ i ∈ T, c i • D i) a = ∑ i ∈ T, c i * D i a := fun c a T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T h ih => simp [Finset.sum_insert h, ih]
  refine ⟨Basis.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e i => ?_) fun δ _ => ?_, fun i => Basis.mk_apply _ _ i⟩
  · have := s c (z i) Finset.univ
    rw [e] at this
    simpa [F.dual] using this.symm
  · have : δ = ∑ i, δ (z i) • D i := Derivation.ext fun a => (differentialEqAevalAeval F.dual (AlgHom.id k K) δ a).trans (s _ a _).symm
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem regularGtSucc (vEqZero : MatrixIsHomogeneousCondition) (sub : GeneralTypeIsAlgebraicCondition) (V : IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition) (tb : IsTranscendenceBasis k z) (gt : GeneralType k K) (l : 2 ^ 2 ^ (n + 12) ≤ m) :
    ∃ D : Fin n → Derivation k K K, subringInProof_4 z D ∧ ∃ f : Fin (n + 1) → K, (∀ i, f i ≠ 0 ∧ Regular D m (f i)) ∧
      AlgebraicIndependent k fun i : Fin n => f i.succ / f 0 := by
  let Ω := algebraicClosure k K
  have := zeroLocusGt k Ω
  have fg : IntermediateFieldCharZeroCondition Ω K := IntermediateFieldCharZeroCondition.top Ω gt.1
  have aMemIntermediateField : NumberFieldHeightOneSpectrum Ω K := fun a h => ⟨⟨a, mem_algebraicClosure_iff.2 (h.restrictScalars k)⟩, rfl⟩
  have isTranscendenceBasisInProof_33 : IsTranscendenceBasis Ω z := (Algebra.IsAlgebraic.isTranscendenceBasis_iff k Ω).1 tb
  have gt' : GeneralType Ω K := sub k Ω K K (AlgHom.id k K) gt fg
    ⟨fun a => isAlgebraic_algebraMap (⟨a, subset_adjoin _ _ ⟨a, rfl⟩⟩ : adjoin Ω (range (AlgHom.id k K)))⟩
  obtain ⟨D, F, -⟩ := (vEqZero Ω K fg (Fin n) z isTranscendenceBasisInProof_33).1
  have top := V n Ω K z D fg aMemIntermediateField isTranscendenceBasisInProof_33 (Matrix.ext fun i j => (F.dual i j).trans Matrix.one_apply.symm) gt' m l
  have down : ∀ g, Regular D m g → Regular (fun i => (D i).restrictScalars k) m g := fun g r O d o => r O d fun c => by
    let _ : Algebra k O := ((algebraMap k K).codRestrict O o).toAlgebra
    have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((mem_algebraicClosure_iff'.1 c.2).tower_top (A := O))
    exact (show y.1 = algebraMap Ω K c from e) ▸ y.2
  obtain ⟨g, g0Impl, r⟩ : ∃ g ≠ 0, Regular D m g := by
    by_contra! h
    rcases n with _ | n
    · exact h 1 one_ne_zero fun O _ _ => ⟨1, 1, by simp⟩
    · have : z 0 ∈ (⊥ : IntermediateField Ω K) := (top.ge.trans (adjoin_le_iff.2 ?_)) mem_top
      · obtain ⟨c, e⟩ := this
        exact isTranscendenceBasisInProof_33.1.transcendental 0 (e ▸ isAlgebraic_algebraMap c)
      rintro _ ⟨a, b, p, -, rfl⟩
      rw [not_not.1 fun e => h a e p, zero_div]
      exact zero_mem _
  have t2 : adjoin Ω {a | Regular D m (a * g)} = ⊤ := top_le_iff.1 (top.ge.trans (adjoin_le_iff.2 ?_))
  · have : Algebra.IsAlgebraic (Algebra.adjoin Ω {a | Regular D m (a * g)}) K := isAlgebraic_adjoin_iff_top.1
      ⟨fun a => isAlgebraic_algebraMap (⟨a, t2.ge mem_top⟩ : adjoin Ω {a | Regular D m (a * g)})⟩
    obtain ⟨t, s, b⟩ := exists_isTranscendenceBasis_subset (R := Ω) {a | Regular D m (a * g)}
    obtain ⟨e⟩ := Cardinal.eq.1 (isTranscendenceBasisInProof_33.cardinalMk_eq b)
    have i := b.1.comp e e.injective
    refine ⟨_, ⟨gt.1, tb, F.dual⟩, Fin.cons g fun i => e i * g, Fin.cases ⟨g0Impl, down _ r⟩ fun j => ⟨mul_ne_zero (i.ne_zero j) g0Impl, down _ (s (e j).2)⟩, ?_⟩
    simp only [Fin.cons_succ, Fin.cons_zero, mul_div_cancel_right₀ _ g0Impl]
    exact i.restrictScalars (algebraMap k Ω).injective
  rintro _ ⟨a, b, p, q, rfl⟩
  rw [← div_div_div_cancel_right₀ g0Impl]
  exact div_mem (subset_adjoin _ _ (by rwa [mem_ofPred_eq, div_mul_cancel₀ _ g0Impl])) (subset_adjoin _ _ (by rwa [mem_ofPred_eq, div_mul_cancel₀ _ g0Impl]))

theorem effectiveFormExceptional {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ} (h : EffectiveEliminationInputs.EffectiveForm.Exceptional a t) (l : a ≤ b) : EffectiveEliminationInputs.EffectiveForm.Exceptional b t :=
  h.imp fun _ h => ⟨h.1, ⟨h.2.1.1.trans l, h.2.1.2.trans (Nat.pow_le_pow_right two_pos l)⟩, h.2.2⟩
theorem matrixInProof_122 {σ : Type} (g : ℕ) : EffectiveEliminationInputs.EffectiveForm.Bounded g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply, support_monomial]
  simpa using Nat.one_le_two_pow
theorem xLeMul_2 {σ F : Type} [CommRing F] (t : σ → F) : EffectiveEliminationInputs.EffectiveForm.AlgOfSize 1 t 1 := by
  classical
  refine ⟨X none - 1, fun e => ?_, ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩, by simp⟩
  · simpa using congrArg (eval 0) e
  · have s : (X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := fun a h => by
      by_contra c
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at c
      exact mem_support_iff.1 h (by simp [coeff_X, coeff_one, Ne.symm c.1, Ne.symm c.2])
    have n : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := by simp
    refine (Finset.sum_le_sum_of_subset s).trans ?_
    rw [Finset.sum_pair n]
    simp [coeff_X, coeff_one, n, n.symm]
theorem pNeTotalDegree {L : Type} [Field L] [CharZero L] {M : ℕ} (x : Fin M → L) (f : MvPolynomial (Fin (M + 1)) ℤ) :
    aeval x (aeval (Fin.cons 1 X : Fin (M + 1) → MvPolynomial (Fin M) ℚ) f) = aeval (Fin.cons 1 x : Fin (M + 1) → L) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a =>
    simp only [map_mul, a, aeval_X]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;> simp
theorem heightLogHeight {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin M → F) (i : Fin M) :
    Height.logHeight₁ (y i) ≤ Height.logHeight (Fin.cons 1 y : Fin (M + 1) → F) := by
  have := Height.logHeight_comp_le ![i.succ, 0] (Fin.cons 1 y : Fin (M + 1) → F)
  rw [Height.logHeight₁_eq_logHeight]
  convert this using 2
  funext j
  fin_cases j <;> simp
theorem maxLeFinitePlace {A g : ℕ} {d : ℤ} {h : ℝ} (l : d.natAbs ≤ g) (p : h ≤ A * (1 + Real.log |(d : ℝ)|)) : h ≤ (A * (g + 1) : ℕ) := by
  have : |(d : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast l
  have := Real.log_le_self (abs_nonneg (d : ℝ))
  push_cast
  exact p.trans (mul_le_mul_of_nonneg_left (by linarith) A.cast_nonneg)
theorem subringInProof_8 {p : Prop} {x : ℝ} (h : ¬ p) : ∑ᶠ _ : p, x = 0 :=
  have : IsEmpty p := ⟨h⟩
  finsum_of_isEmpty _
open UniformPoints.W in
theorem bound (g : ℕ) : ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1) ≤ ackIterateSuccApply 19 (100 ^ 1) g := by
  have a : ∀ j, Bd 19 j g g := fun _ => Bd.subInProof_2
  have b : Bd 19 4 g (2 ^ 2 ^ (g + 12)) := Bd.pow Bd.ackBound (Bd.pow Bd.ackBound (Bd.add (a 1) Bd.ackBound))
  have c : Bd 19 7 g (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) := Bd.add (Bd.add (Bd.add b (a 3).succImpl) (a 5)) Bd.ackBound
  generalize 2 ^ 2 ^ (g + 12) + (g + 1) + g + 5 = s at c ⊢
  have d : Bd 19 (7 + 1) g (ack 19 s) := (ack_mono_right 19 c).trans_eq addEqAck_2.symm
  exact (d.mul (a 7).succImpl).mono
end UniformPoints.AckMonoRightAckTheory.Y
