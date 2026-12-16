import P.PureShimuraVarieties.SiegelSets.BallAnalyticOnNhd
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura PureShimura.Dt Filter K
variable {D : Dt} {R a a' b i j k n : ℕ} {F : ℕ → ℕ}

theorem subringMonoMatrix {K β : Type} [Field K] [LstSubgroupCondition K β] {x : β} (h : MvPolynomialMatrixCondition K a x) (l : a ≤ b) : MvPolynomialMatrixCondition K b x := fun j => AckLeAckLtAckRightTheory.subringMono (h j) l
theorem castLeMatrix (h : mvPowerSeries_3 D a) (l : a ≤ b) : mvPowerSeries_3 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, subringMonoMatrix h.2.2 l⟩
theorem powBoundInProof_34 {σ τ : Type} {α : Matrix σ τ ℚ} (h : subalgebraInProof_3 a α) (l : a ≤ b) : subalgebraInProof_3 b α := fun i j => AckLeAckLtAckRightTheory.subringMono (h i j) l
theorem impCastLe {γ : memPts n} (h : subringMvPolynomial a γ) (l : a ≤ b) : subringMvPolynomial b γ := fun i j => (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem castLeImp {α : FlipCondition D.n ℚ} (h : TrdegGeneralTypeCondition D a α) (l : a ≤ b) : TrdegGeneralTypeCondition D b α := ⟨h.1, powBoundInProof_34 h.2 l⟩
theorem impCastMul (l : a ≤ b) : Bl D a ⊆ Bl D b := fun _ h => ⟨h.1, h.2.trans (Nat.cast_le.2 l)⟩
theorem integralBoundBound_3 {c : D.IsCompactIndLinearIndependentYData} (h : CsImpl a c) (l : a ≤ b) : CsImpl b c := ⟨fun j i => (h.N j i).trans (Nat.cast_le.2 l),
  h.K.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.grImpl.imp fun _ k => ⟨fun i => powBoundInProof_34 (k.1 i) l, k.2⟩⟩

theorem ackBoundZeroLe (g : submoduleCompletion F) (h : mvPowerSeries_3 D R) (j : ℕ) : mvPowerSeries_3 D (F^[j] R) := castLeMatrix h (J.ackBound_7 g j.zero_le R)
theorem powBoundInProof_22 (g : submoduleCompletion F) (R : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j (F^[i] R) ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  rw [Function.iterate_add_apply]
  exact powBoundInProof_5 g (by omega) _
theorem powBoundInProof_31 (g : submoduleCompletion F) (l : casesZero F R ≤ b) (h : j ≤ 99 := by omega) : F^[j] R ≤ b := (J.ackBound_7 g h R).trans l
theorem ValuationSubringIsTranscendenc.at {P} (h : ValuationSubringIsTranscendenc F P) (g : submoduleCompletion F) (s : mvPowerSeries_3 D R) (i j : ℕ) (l : i < j := by omega) : P D (F^[i] R) (F^[j] R) :=
  h D _ _ (ackBoundZeroLe g s i) ((Function.iterate_succ_apply' F i R).ge.trans (J.ackBound_7 g l R))

section
variable {E E' : Type} [SeminormedAddGroup E] [SeminormedAddGroup E'] {y : E} {y' : E'}
theorem oneLeNorm_16 (h : 1 ≤ b) : 1 ≤ b * (1 + ‖y‖) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 h) (le_add_of_nonneg_right (norm_nonneg _))
theorem oneBound_64 : 1 ≤ natDegreeNeEval_2 b y := b.eq_zero_or_pos.elim (· ▸ (pow_zero _).ge) fun h => one_le_pow₀ (oneLeNorm_16 h)
theorem valuePos_23 : 0 < natDegreeNeEval_2 b y := one_pos.trans_le oneBound_64
theorem normBoundInProof_90 (l : k ≤ b) : (b * (1 + ‖y‖)) ^ k ≤ natDegreeNeEval_2 b y :=
  b.eq_zero_or_pos.elim (fun h => by subst h; rw [Nat.le_zero.1 l]; rfl) fun h => pow_le_pow_right₀ (oneLeNorm_16 h) l
theorem normBoundInProof_192 (l : a ≤ b) : natDegreeNeEval_2 a y ≤ (b * (1 + ‖y‖)) ^ a := by unfold natDegreeNeEval_2; gcongr
theorem normBoundPowOneLe (l : a ≤ b) : natDegreeNeEval_2 a y ≤ natDegreeNeEval_2 b y := (normBoundInProof_192 l).trans (normBoundInProof_90 l)
theorem normBoundInProof_17 (h : 1 ≤ b) : b * (1 + ‖y‖) ≤ natDegreeNeEval_2 b y := (pow_one _).ge.trans (normBoundInProof_90 h)
theorem bBound_5 (h : 1 ≤ b) : b ≤ natDegreeNeEval_2 b y := (le_mul_of_one_le_right b.cast_nonneg (le_add_of_nonneg_right (norm_nonneg _))).trans (normBoundInProof_17 h)
theorem primrecSuccIdentity_6 (l : a + a' ≤ b) : natDegreeNeEval_2 a y * natDegreeNeEval_2 a' y ≤ natDegreeNeEval_2 b y :=
  (mul_le_mul (normBoundInProof_192 (by omega)) (normBoundInProof_192 (by omega)) valuePos_23.le (by positivity)).trans ((pow_add _ _ _).ge.trans (normBoundInProof_90 l))
theorem powBoundInProof_199 (l : a * (k + 1) ≤ b) : natDegreeNeEval_2 a y ^ k ≤ natDegreeNeEval_2 b y :=
  (pow_le_pow_left₀ valuePos_23.le (normBoundInProof_192 (by nlinarith)) k).trans ((pow_mul _ _ _).ge.trans (normBoundInProof_90 (by nlinarith)))
theorem unfoldGcongrLe_3 (h : ‖y'‖ ≤ ‖y‖) : natDegreeNeEval_2 b y' ≤ natDegreeNeEval_2 b y := by unfold natDegreeNeEval_2; gcongr
theorem leTransPowLePowLeftLe (h : ‖y'‖ ≤ natDegreeNeEval_2 a y) (l : (a + 2 * a' + 1) * (a' + 1) ≤ b) : natDegreeNeEval_2 a' y' ≤ natDegreeNeEval_2 b y := by
  refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (primrecSuccIdentity_6 (a := 2 * a' + 1) (a' := a) (by omega))) a') (powBoundInProof_199 l)
  have := bBound_5 (y := y) (b := 2 * a' + 1) (by omega)
  have u := oneBound_64 (y := y) (b := a)
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left h a'.cast_nonneg, mul_le_mul_of_nonneg_left u a'.cast_nonneg]
theorem powBoundInProof_53 (h : ‖y‖ ≤ a) (l : (a' * (1 + a)) ^ a' ≤ b) : natDegreeNeEval_2 a' y ≤ b :=
  le_trans (by unfold natDegreeNeEval_2; push_cast; gcongr) (Nat.cast_le.2 l)
end

variable (B : ContainsSpecialLinearImpl R)
include B
theorem asIdealIdentity_2 {S : ℝ → Prop} (h : elimCard R S) (e : ∀ᶠ u in atTop, S u) (l : A 1 R ≤ b) {u : ℝ} (k : b ≤ u := by rfl) : S u :=
  (ForAllDataInProof.mvPolynomialEqLam R B).1 S h e.frequently u ((Nat.cast_le.2 l).trans k)
theorem oneLeCastForAllData {S : ℝ × ℝ → Prop} (h : elimCard R S) (e : ∀ t, ∀ᶠ u in atTop, S (t, u)) (m : ∀ t t' u, 0 ≤ t → t ≤ t' → S (t', u) → S (t, u))
    (l : A 1 R ≤ b) {t u : ℝ} (t0 : 0 ≤ t) (k : (b * (1 + t)) ^ b ≤ u) : S (t, u) := by
  have b1Impl : (1 : ℝ) ≤ b := Nat.one_le_cast.2 ((ValInvImpTheory.coeffEqSupport B (by omega)).trans l)
  refine m t (b * (1 + t)) u t0 (by nlinarith) ((ForAllDataInProof.mvPolynomialEqLam R B).2 S h _ ((Nat.cast_le.2 l).trans (by nlinarith)) (e _).frequently u ?_)
  exact (pow_le_pow_right₀ (by nlinarith) l).trans k
theorem ncardBound_2 {K β : Type} [Field K] [LstSubgroupCondition K β] {T : intermediateFieldInProof K} (w : SubringCountableCondition T) (v : T.W) (c : contDiffAtEqFderiv K β ≤ R) {S : β → Prop} (h : EqvAddSubmonoidCondition T R fun _ => S)
    (r : ∀ x : β, SubmoduleMatrixCondition K (A 4 R) () x → MvPolynomialMatrixCondition K (A 5 R) x) {x : β} (m : S x) :
    (∃ x', S x' ∧ MvPolynomialMatrixCondition K (A 5 R) x') ∧ ({x | S x}.Countable → MvPolynomialMatrixCondition K (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) := by
  have : mulIdentity (sAImpl B) (contDiffAtEqFderiv K β) 0 := ⟨c⟩
  obtain ⟨⟨x', p, q⟩, u⟩ := w Unit β _ (ValInvImpTheory.factorialBound B) (subgroupEquivEval (sAImpl B) _ 2) (subgroupEquivEval (sAImpl B) _ 2) (fun _ p => S p.2)
    ((logDet.subringLinearMap (s := sAImpl B) h).comp (Unit × β) Prod.snd _).up.h v () x m
  exact ⟨⟨x', p, r _ q⟩, fun k => ⟨r _ (u k).1, ValInvImpTheory.up (j := 4) (u k).2⟩⟩
theorem ncardBound {β : Type} [LstSubgroupCondition ℝ β] (c : contDiffAtEqFderiv ℝ β ≤ R) {S : β → Prop} (h : elimCard R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ MvPolynomialMatrixCondition ℝ (A 5 R) x') ∧ ({x | S x}.Countable → MvPolynomialMatrixCondition ℝ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  ncardBound_2 B ForAllDataInProof.intermediateFieldSubalgebraGt_3 () c h (fun x => ForAllDataInProof.algebraicIndependentAlgebraic_2.2.1 Unit β _ (ValInvImpTheory.factorialBound B) (subgroupEquivEval (sAImpl B) _ 4) (ValInvImpTheory.powIdentity_2 c) () x (·.elim)) m
theorem ncardBound_3 {β : Type} [LstSubgroupCondition ℂ β] (c : contDiffAtEqFderiv ℂ β ≤ R) {S : β → Prop} (h : ElimCardValuationSubringCondition R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ MvPolynomialMatrixCondition ℂ (A 5 R) x') ∧ ({x | S x}.Countable → MvPolynomialMatrixCondition ℂ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  ncardBound_2 B ForAllDataInProof.intermediateFieldInProof_10 () c h (fun x => ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit β _ (ValInvImpTheory.factorialBound B) (subgroupEquivEval (sAImpl B) _ 4) (ValInvImpTheory.powIdentity_2 c) () x (·.elim)) m

end PureShimuraBounds.SiegelSetBounds
