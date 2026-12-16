import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.Eqn
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.AbsOneTrace

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H
open PureShimura PureShimura.H ValInvImpTheory Matrix
open SiegelModularVarieties.GaloisOrbitLemmas (Bd)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 powBoundInProof_75 matrixNormOneClass normOneClassMatrix)
variable {R R' j k a : ℕ} {P : ℕ → Prop}
theorem ackBound_15 (k x : ℕ) : SiegelOptimalBounds.iteratedTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, SiegelOptimalBounds.addEqPow, pow_add]
    have h1 : 2 ^ SiegelOptimalBounds.iteratedTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem ackLtAckRightLe (k R : ℕ) : SiegelOptimalBounds.E k R ≤ A k R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [SiegelOptimalBounds.addIdentity_47, addEqAck]
    refine (ackBound_15 _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans
      (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem langSilvermanConjectureCanonical (h : ∃ c, c ≤ SiegelOptimalBounds.E j R ∧ P c) : ∃ c ≤ A j R, P c := h.imp fun _ h => ⟨h.1.trans (ackLtAckRightLe j R), h.2⟩
theorem expLeY (h : ∃ c ≤ R, P c) (e : R ≤ R') : ∃ c ≤ R', P c := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem starRingEndEqPadicAlgCl {K : ℝ} (h : K ≤ a) (k : ℕ) (B : ℝ) (b : 2 ≤ B) : K * B ^ k ≤ B ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b a)))
    (by positivity)
theorem SizedSubringUnivDescPochhammerClass.up {D : Dt} (h : SizedSubringUnivDescPochhammerClass D R) (e : R ≤ R') : SizedSubringUnivDescPochhammerClass D R' :=
  have c : (R : ℝ) ≤ R' := Nat.cast_le.2 e
  ⟨h.factorialBound.trans e, ⟨h.sz.1.trans e, fun i j k => (h.sz.2 i j k).trans e⟩, h.y0Impl.trans c, fun y m => (h.co y m).trans c, expLeY h.us e⟩
theorem impMvPolynomial {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (h : IdealMvPolynomialCondition_6.MvPolynomialMatrixCondition_7 C R) (e : R ≤ R') : IdealMvPolynomialCondition_6.MvPolynomialMatrixCondition_7 C R' := fun c₀ =>
  (h c₀).imp fun _ h => ⟨fun p m => ⟨(h.1 p m).1.trans e, fun ν => coeffGtLePow ((h.1 p m).2 ν) e⟩, h.2⟩
theorem ElimZeroCondition.up {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} (h : ElimZeroCondition R C ζ) (e : R ≤ R') : ElimZeroCondition R' C ζ :=
  ⟨h.totalDegreeEqElim.up e, h.mvPolynomialInProof_7, ⟨h.zeroLocusGt.1.trans e, h.zeroLocusGt.2.1.trans e, coeffGtLePow h.zeroLocusGt.2.2.1 e, impMvPolynomial h.zeroLocusGt.2.2.2 e⟩, expLeY h.matrixIdentity_5 e, expLeY h.evalMemMul e, fun c₀ =>
    (h.eqn c₀).imp fun _ h => ⟨fun f m t ρ r s => (h.1 f m t ρ r s).trans (by gcongr; exact one_le_two), h.2⟩⟩

section
variable {n c c' : ℕ} {X K : Type} [NormedField K] (w : X → ℝ → Prop) (m : X → ℝ)
def ExpLieCondition (c : ℕ) (M : X → FlipCondition n K) : Prop := ∀ x B, 2 ≤ B → w x B → Bd (B ^ c * |m x|) (M x)
variable {w m} {M M' : X → FlipCondition n K}
theorem ExpLieCondition.subringLinearMap (a c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → Bd (a * B ^ c * |m x|) (M x)) : ExpLieCondition w m (a + c) M :=
  fun x B b p => xLePow (h x B b p) (mul_le_mul_of_nonneg_right (starRingEndEqPadicAlgCl le_rfl c B b) (abs_nonneg _))
theorem ExpLieCondition.up (h : ExpLieCondition w m c M) (l : c ≤ c') : ExpLieCondition w m c' M := fun x B b p => xLePow (h x B b p)
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem ExpLieCondition.submatrixIdentity (h : ExpLieCondition w 1 c M) (h' : ExpLieCondition w m c' M') : ExpLieCondition w m (n + (c + c')) fun x => M x * M' x :=
  .subringLinearMap n _ fun x B b p => xLePow (cardInProof_3 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem ExpLieCondition.r (h : ExpLieCondition w m c M) (h' : ExpLieCondition w 1 c' M') : ExpLieCondition w m (n + (c + c')) fun x => M x * M' x :=
  .subringLinearMap n _ fun x B b p => xLePow (cardInProof_3 (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem ExpLieCondition.add (h : ExpLieCondition w m c M) (k : ExpLieCondition w m c' M') : ExpLieCondition w m (2 + (c + c')) fun x => M x + M' x :=
  .subringLinearMap 2 _ fun x B b p => xLePow (powBoundInProof_75 (h.up (Nat.le_add_right c c') x B b p) (k.up (Nat.le_add_left c' c) x B b p))
    (le_of_eq (by push_cast; ring))
theorem ExpLieCondition.existsCharZeroIsAlgClosed (h : ExpLieCondition w m c M) : ExpLieCondition w m c fun x => -M x := fun x B b p => matrixNormOneClass (h x B b p)
theorem ExpLieCondition.algebraicIndependentEqZero (h : ExpLieCondition w m c M) : ExpLieCondition w m c fun x => (M x)ᵀ := fun x B b p => normOneClassMatrix (h x B b p)
theorem ExpLieCondition.intermediateFieldGt (h : ExpLieCondition w m c M) (k : ExpLieCondition w m c' M') : ExpLieCondition w m (2 + (c + c')) fun x => M x - M' x := by
  simpa only [sub_eq_add_neg] using h.add k.existsCharZeroIsAlgClosed
theorem ExpLieCondition.smul (r : K) (s : ‖r‖ ≤ a) (h : ExpLieCondition w m c M) : ExpLieCondition w m (a + c) fun x => r • M x := .subringLinearMap a c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul s (h x B b p i j) (norm_nonneg _) a.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)
theorem ExpLieCondition.const {C : FlipCondition n K} (h : Bd a C) : ExpLieCondition w 1 (a + 0) fun _ => C := .subringLinearMap a 0 fun _ _ _ _ i j => (h i j).trans_eq (by simp)
theorem ExpLieCondition.ackMembership : ExpLieCondition w 1 0 fun _ => (1 : FlipCondition n K) := fun _ _ _ _ i j => by
  change ‖(1 : FlipCondition n K) i j‖ ≤ _
  rw [one_apply]; split_ifs <;> simp
theorem ExpLieCondition.existsArithmeticAbelianHeights (h : ∀ x B, w x B → Bd B (M x)) : ExpLieCondition w 1 1 M := fun x B _ p => xLePow (h x B p) (by simp)
theorem ExpLieCondition.wt (h : ∀ x B, w x B → Bd (m x) (M x)) : ExpLieCondition w m 0 M :=
  fun x B _ p => xLePow (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)
theorem ExpLieCondition.countableLeIntermediateField {D : Dt} (s : ValInvImpTheory.TotalDegreeCondition D R) {v : X → MatrixMvPolynomialCondition D.n K} (a : ℕ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ a * B) :
    ExpLieCondition w 1 (D.n * (a * R) + 1) fun x => ad D.L K (v x) := by
  have hC : ∀ i j k, ‖(D.L.c i j k : K)‖ ≤ R := fun i j k => by
    have : ‖(D.L.c i j k : K)‖ ≤ (D.L.c i j k).natAbs := by
      rw [← mul_one (D.L.c i j k : K), ← zsmul_eq_mul]
      refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
      rw [norm_one, mul_one, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    exact this.trans (Nat.cast_le.2 (s.2 i j k))
  refine .subringLinearMap _ 1 fun x B b p i j => ?_
  rw [PureShimura.ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * B * R) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC l i j) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  push_cast
  ring
end
end PureShimuraBounds.H
