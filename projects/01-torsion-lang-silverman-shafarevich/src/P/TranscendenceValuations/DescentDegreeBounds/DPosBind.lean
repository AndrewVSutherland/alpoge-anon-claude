import P.TranscendenceValuations.AckermannDegreeBounds.BindTotalDegreeLeOfDvdOfIsDomain
import P.TranscendenceValuations.AckermannDegreeBounds.BindPderiv
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.C.ImpHidingTheory
open MvPolynomial hiding funext
open Module ProjectiveDynamics.CurveOrbitUltraproduct
open Matrix hiding map
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl)
noncomputable section

theorem affineHeightEqLogHeight_2 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (j : L →+* AlgebraicClosureCarrier) (x : ι → L) : affineHeightImpl (j ∘ x) = ProjectiveDynamics.varLocalHeight x :=
  ProjectiveDynamics.X.aevalIdentityEqLogHeight j x
theorem affineHeightEqHeight_2 {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → AlgebraicClosureCarrier} {y : κ → AlgebraicClosureCarrier}
    (a : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : affineHeightImpl y ≤ affineHeightImpl x := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := ProjectiveDynamics.X.existsNumberField_6 x y
  rw [affineHeightEqLogHeight_2, affineHeightEqLogHeight_2]
  exact ProjectiveDynamics.elimExactsLe fun b => (a b).imp (map_eq_zero j).1 fun ⟨c, u⟩ =>
    ⟨c, u.imp (fun v => j.injective v) fun v => j.injective (v.trans (map_neg j _).symm)⟩
theorem coeffEqP_6 {L : Type} [Field L] {m : ℕ} {P : Fin 3 → ProjectiveDynamics.ModelEmbZetaZetaData L 1} (b : ∀ i, (P i).IsHomogeneous m) :
    ProjectiveDynamics.T.powIffCast (fun p : ProjectiveDynamics.T.toLexInProof m => (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 i)) = P := funext fun i => by
  unfold ProjectiveDynamics.T.powIffCast ProjectiveDynamics.aevalEqZero
  exact powerSeriesExpand (σ := Fin (1 + 1)) (b i)
theorem ht : matrixInProof_38 (k := AlgebraicClosureCarrier) @affineHeightImpl where
  sub := affineHeightEqHeight_2
  mul := ProjectiveDynamics.X.aevalIdentityBound_7
  lin := fun {ι κ _ _} A x => by
    obtain ⟨L, _, _, j, A, x, rfl, rfl⟩ := ProjectiveDynamics.X.existsNumberField_6 A x
    rw [show (fun l => ∑ i, (j ∘ A) (l, i) * (j ∘ x) i) = j ∘ fun l => ∑ i, A (l, i) * x i from funext fun l => by simp,
      affineHeightEqLogHeight_2, affineHeightEqLogHeight_2, affineHeightEqLogHeight_2]
    cases isEmpty_or_nonempty κ
    · exact (ProjectiveDynamics.elimExactsLe fun _ => .inl (Fintype.sum_empty _)).trans
        (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (ProjectiveDynamics.valueNonneg_7 _)))
    · exact ProjectiveDynamics.sumLeCard_27 A x
  smul := fun x _ => ValuationHeightToolkit.affineHeightIdentity x
  one := ValuationHeightToolkit.affineHeightEqZero 1
  mono := ProjectiveDynamics.X.aevalIdentityBound_10
  small := fun {ρ κ _} R J J0Impl a v v0 z => by
    obtain ⟨β, s, -, e, i⟩ := exists_linearIndependent' AlgebraicClosureCarrier R
    have := i.finite_of_isNoetherian
    have := Fintype.ofFinite β
    obtain ⟨L, _, _, j, A, v, u, rfl⟩ := ProjectiveDynamics.X.existsNumberField_6 (fun p : β × κ => R (s p.1) p.2) v
    have r : ∀ b, R (s b) = j ∘ fun c => A (b, c) := fun b => funext fun c => congrFun u (b, c)
    have d : ∀ b w, R (s b) ⬝ᵥ j ∘ w = j ((fun c => A (b, c)) ⬝ᵥ w) := fun b w => by rw [r, j.map_dotProduct]
    obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := ProjectiveDynamics.small (fun b c => A (b, c)) J0Impl (fun b => (affineHeightEqLogHeight_2 j _).ge.trans (r b ▸ a (s b))) LinearMap.id
      ⟨v, fun x => v0 (funext fun c => (map_eq_zero j).2 (congrFun x c)), fun b => (map_eq_zero j).1 ((d b v).symm.trans (z _))⟩
    refine ⟨j ∘ w, fun x => finsuppStrictBound (funext fun c => (map_eq_zero j).1 (congrFun x c)), fun l => ?_, (affineHeightEqLogHeight_2 j w).trans_le w2Impl⟩
    have : R l ∈ Submodule.span AlgebraicClosureCarrier (Set.range (R ∘ s)) := e ▸ Submodule.subset_span ⟨l, rfl⟩
    generalize R l = y at this
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact (d b w).trans ((map_eq_zero j).2 (w1Impl b))
    | zero => exact zero_dotProduct _
    | add x y _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul c x _ p => rw [smul_dotProduct, p, smul_zero]
  root := fun {q P e m} a b n t z => by
    have u := coeffEqP_6 b
    refine (ProjectiveDynamics.T.aevalIdentityBound_6 a _ (u.symm ▸ n) (u.symm ▸ z)).trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (affineHeightEqHeight_2 fun p => or_iff_not_imp_left.2 fun w => ?_) e.cast_nonneg) _) _)
    exact ⟨⟨p.1, _, mem_support_iff.2 w⟩, .inl rfl⟩
variable {ι : Type} [Fintype ι] {N e m D : ℕ} {S : ℝ}
omit [Fintype ι] in
theorem mvPolynomialNeZero_2 {P : ι → AddSubmonoidSubmoduleCarrier N} (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : P ≠ 0 := fun z => one_ne_zero (n 1 fun i => by simp [z])
theorem mvPolynomialIffAeval {P : ι → AddSubmonoidSubmoduleCarrier N} (g : ∀ i, (P i).IsHomogeneous e) (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : MvPolynomialIsHomogeneousCondition_30 e P := fun G h c => by
  obtain ⟨r, q, q1Impl, q2Impl⟩ := FunctionFieldHeights.natDegreeEqZMod P e g n
  have a : ∀ i j, X i ^ (r + e) * G j = (∑ l, q i l * G l) * P j := fun i j => by
    rw [← q2Impl, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (mvPolynomialNeZero_2 n)
  obtain ⟨t, u⟩ := (ProjectiveDynamics.EncPrimrecCondition.finrankEqSubmodule AlgebraicClosureCarrier N (r + e)).diagonalEqZero (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (q1Impl i l).mul (h l)) fun i l => mul_right_cancel₀ hj (by
      rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (r + e) (X_ne_zero 0)) (by rw [a, u, ← mul_assoc, mul_comm _ (C t)]; rfl)⟩
theorem affineHeightLePow_3 {P : ι → AddSubmonoidSubmoduleCarrier 1} (c : Fintype.card ι ≤ 3) (m0 : 0 < m) (d : m ≤ D) (g : ∀ i, (P i).IsHomogeneous m)
    (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) {Y : Set (SubmoduleSubringCarrier 1)} (genIdentity : ProjectiveDynamics.GeneralPositionImpl (2 * D) Y) (s : 1 ≤ S)
    (b : ∀ x ∈ Y, affineHeightImpl x + affineHeightImpl (fun i => eval x (P i)) ≤ S) :
    hvImpl @affineHeightImpl P ≤ (156 * D ^ 4 : ℕ) * S ∧ ∀ t, LinearIndependentEvalCondition P t → affineHeightImpl t ≤ (352 * D ^ 4 : ℕ) * S := by
  have d1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (m0.trans_le d)
  have d2 : (m : ℝ) ≤ D := Nat.cast_le.2 d
  have a := ht.factorialBound_4 g (mvPolynomialNeZero_2 n) (mvPolynomialIffAeval g n) (fun G u => ProjectiveDynamics.gEqZero.1 genIdentity G _ u (by omega)) (J := D * S) (by positivity) (fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b x y) D.cast_nonneg)
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (ValuationHeightToolkit.affineHeightNonneg _)) (le_mul_of_one_le_left (ValuationHeightToolkit.affineHeightNonneg _) d1))
    (c := 12 * D ^ 2) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul c (Nat.pow_le_pow_left (show m + 1 ≤ 2 * D by omega) _)).trans_eq (by ring))
  have r := zMod_4 (a := 12) (j := 1) d1 s
  push_cast at a r ⊢
  refine ⟨by linarith, fun t u => ?_⟩
  have := ht.differentiableOnIdentity_2 m0 g (mvPolynomialIffAeval g n) (not_forall.1 fun z => one_ne_zero (congrFun (n _ z) 0)) u
  have : (m : ℝ) ^ 2 ≤ D ^ 4 * S := ((pow_le_pow_left₀ m.cast_nonneg d2 2).trans (pow_le_pow_right₀ d1 (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) s)
  linarith
theorem existsElimSucc (φ : ℕ → subringInProof_17 1) (k : ℕ) {t} (u : LinearIndependentEvalCondition (comp φ k).F t) : ∃ i < k, LinearIndependentEvalCondition (φ i).F ((comp φ i).eNNRealIdentity t) := by
  induction k with
  | zero => exact (notEvalDistinctPderivX u).elim
  | succ k ih => exact (LinearIndependentEvalCondition.comp u).elim (fun v => let ⟨i, a, b⟩ := ih v; ⟨i, by omega, b⟩) fun v => ⟨k, by omega, v⟩

structure SubringGenEvalCanData (f : subringInProof_17 2) (J : ℕ) extends HasDerivAtCondition f (3 * J) where
  (D C₀ : ℕ)
  (U τ : ℝ)
  X : ℕ → Set (SubmoduleSubringCarrier 1)
  two : 2 ≤ f.d
  one : 1 ≤ τ ∧ 1 ≤ U
  le : ∀ j ≤ 3 * J, m j ≤ D
  gen : ∀ j ≤ 3 * J, ProjectiveDynamics.GeneralPositionImpl (2 * (f.d ^ 2 * D ^ 2)) (X j)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, affineHeightImpl t ≤ τ ∧ affineHeightImpl (mvPolynomialEqAeval (ι j) t) ≤ U
  evalDistinct : ∀ j < 3 * J, ∀ t ∈ X j, affineHeightImpl ((φ j).eNNRealIdentity t) ≤ τ
  ge : ∀ j < 3 * J, ∀ z, (φ j).d * affineHeightImpl z ≤ affineHeightImpl ((φ j).eNNRealIdentity z) + C₀ * (τ + 1)
namespace SubringGenEvalCanData
variable {f : subringInProof_17 2} {J j k : ℕ} (c : SubringGenEvalCanData f J) {t : SubmoduleSubringCarrier 1}
def W : ℝ := c.τ + c.U / f.d ^ J
def Φ (j k : ℕ) : subringInProof_17 1 := comp (fun i => c.φ (j + i)) k
def θ (u : ℕ) : ℝ := ((2 * c.C₀ + (u + 704 * f.d ^ 8)) * c.D ^ 7 : ℕ) * c.W
theorem oneBound_21 : 1 ≤ c.D := (c.pr 0).aIdentity.trans_le (c.le 0 (Nat.zero_le _))
theorem uniformPointsIffValuationSubring : c.τ ≤ c.W := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans c.one.2) (by positivity))
theorem matrixInProof_59 : 1 ≤ c.τ + c.U := by linarith [c.one.1, c.one.2]
theorem submoduleInProof_158 : c.τ + c.U ≤ f.d ^ J * c.W := addBound (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)) (zero_le_one.trans c.one.1)
theorem pNeNatDegree_2 (a : j + k ≤ 3 * J) {B n u : ℕ} (b : affineHeightImpl ((c.Φ j k).eNNRealIdentity t) ≤ B * (f.d ^ k * c.W)) (n1 : 1 ≤ n)
    (e : B ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : affineHeightImpl t ≤ n * c.θ u := by
  have hOneBound_28 := c.one.1
  have : ∀ k, j + k ≤ 3 * J → (f.d : ℝ) ^ k * (c.m j * affineHeightImpl t - c.D * (c.C₀ * (c.τ + 1))) ≤
      c.m (j + k) * affineHeightImpl ((c.Φ j k).eNNRealIdentity t) - c.D * (c.C₀ * (c.τ + 1)) := fun k => by
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_mul, show (c.Φ j 0).eNNRealIdentity t = t from funext fun i => aeval_X _ _]; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, show (c.Φ j (k + 1)).eNNRealIdentity t = (c.φ (j + k)).eNNRealIdentity ((c.Φ j k).eNNRealIdentity t) from FunctionFieldHeights.EncPrimrecCondition.pullDPosIdentity _ _ _]
      exact residueIffSub (ih (by omega)) (by exact_mod_cast (c.step (j + k) a).1) (c.ge _ a _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (c.le _ a)) (by exact_mod_cast c.two) (by positivity)
  refine (rangeInclusionGen (this k a) (pow_pos (Nat.cast_pos.2 f.d_pos) _) (Nat.one_le_cast.2 (c.pr j).aIdentity) (Nat.cast_le.2 (c.le _ a))
    (Nat.cast_nonneg _) (ValuationHeightToolkit.affineHeightNonneg _) (ValuationHeightToolkit.affineHeightNonneg _) (Nat.cast_nonneg _) b hOneBound_28 c.uniformPointsIffValuationSubring).trans ?_
  rw [θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ImpHidingTheory.matrixEqN c.oneBound_21 n1 e) (zero_le_one.trans (hOneBound_28.trans c.uniformPointsIffValuationSubring))
theorem affineHeightLePow (a : j ≤ 3 * J) : hvImpl @affineHeightImpl (c.ι j) ≤ (156 * c.D ^ 4 : ℕ) * (c.τ + c.U) ∧
    ∀ t, LinearIndependentEvalCondition (c.ι j) t → affineHeightImpl t ≤ (352 * c.D ^ 4 : ℕ) * (c.τ + c.U) :=
  affineHeightLePow_3 (Fintype.card_fin 3).le (c.pr j).aIdentity (c.le j a) (c.pr j).hom.1 (c.pr j).nz ((c.gen j a).mono (Nat.mul_le_mul_left _
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)))) subset_rfl) c.matrixInProof_59
    fun x y => add_le_add (c.low j a x y).1 (c.low j a x y).2
theorem pull (a : j + k ≤ 3 * J) {V : AddSubmonoidSubmoduleCarrier 2} (v : V.IsHomogeneous e) : ∃ x : AlgebraicClosureCarrier, x ≠ 0 ∧
    (c.Φ j k).pull (bind₁ (c.ι (j + k)) V) = C x * bind₁ (c.ι j) ((f.pow k).pull V) :=
  let ⟨x, x0, w⟩ := (aevalIdentity_5 f _ c.toHasDerivAtCondition j k a).2
  ⟨x ^ e, pow_ne_zero _ x0, (bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · V) (funext w)).trans (FunctionFieldHeights.mvPolynomialIdentity_14 v (C x) _)).trans
    (congrArg₂ _ (map_pow C x e).symm (bind₁_bind₁ _ _ _).symm))⟩
theorem evalGt (a : j ≤ 2 * J) {V : AddSubmonoidSubmoduleCarrier 2} (v : V.IsHomogeneous e) (algebraMapIdentity_6 : e ≤ k) {H n u : ℕ} (h : homogeneousComponentEqBind V ≤ H * (c.τ + c.U))
    (q : ¬ c.q (j + J) ∣ V) (z : eval (mvPolynomialEqAeval (c.ι j) t) ((f.pow J).pull V) = 0) (n1 : 1 ≤ n)
    (l : (k + 2) ^ 3 * c.D ^ 2 + (H + k * (156 * c.D ^ 4)) ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : affineHeightImpl t ≤ n * c.θ u := by
  have b : j + J ≤ 3 * J := by omega
  obtain ⟨x, -, w⟩ := c.pull b v
  refine c.pNeNatDegree_2 b ((ht.root v (c.pr _).hom.1 (mt (rootsIffNatDegree (c.pr _) v).1 q) _ (((c.Φ j J).aevalIdentity_22 t _).symm.trans (by
    rw [w, map_mul]; exact mul_eq_zero_of_right _ ((aevalIdentity_82 _ _ _).symm.trans z)))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left c.submoduleInProof_158 (Nat.cast_nonneg _)))) n1 l
  conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul k, add_mul, add_mul, mul_assoc]
  exact add_le_add ((Nat.cast_le.2 (algebraMapNeZero c.oneBound_21 (c.le _ b) algebraMapIdentity_6)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c.matrixInProof_59))
    (add_le_add h (mul_le_mul (Nat.cast_le.2 algebraMapIdentity_6) (c.affineHeightLePow b).1 (ValuationHeightToolkit.affineHeightNonneg _) (Nat.cast_nonneg _)))
theorem linearIndependentIff (a : j ≤ 2 * J) {V : AddSubmonoidSubmoduleCarrier 2} (v : intermediateFieldAlgebraicNumbers_2 k V) {u : ℕ} (h : homogeneousComponentEqBind V ≤ k * (u * c.U)) (q : ¬ c.q (j + J) ∣ V)
    (z : eval (mvPolynomialEqAeval (c.ι j) t) ((f.pow J).pull V) = 0) : affineHeightImpl t ≤ (k + 2) ^ 3 * c.θ u := by
  exact_mod_cast c.evalGt a v.1.2 v.2 (H := k * u) (h.trans (by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans c.one.1)) (Nat.cast_nonneg _))) q z
    (Nat.pow_pos (Nat.succ_pos _)) (n2Impl c.oneBound_21 (Nat.pow_pos f.d_pos))
theorem spanIff {i : ℕ} (a : i ≤ 2 * J) (b : j ≤ 2 * J) (n : i ≠ j) (u : ℕ) (z : eval (mvPolynomialEqAeval (c.ι j) t) (c.q i) = 0) : affineHeightImpl t ≤ c.θ u := by
  have l : i + J ≤ 3 * J := by omega
  have p := c.pr (i + J)
  have d := c.le _ l
  have d1 := c.oneBound_21
  have s := c.matrixInProof_59
  obtain ⟨G, EvalEvalCondition, submonoidInProof, G2, MvPolynomialIdealCondition⟩ := ht.mvPolynomialNeIsHomogeneous_3 (P := fun _ : Unit => c.q (i + J)) (fun _ => p.hom.2)
    (fun x => p.prime.ne_zero (congrFun x ())) (fun (_ : c.X (i + J)) _ => 1) (fun x => mvPolynomialEqAeval (c.ι (i + J)) x.1)
    (J := c.D * (c.τ + c.U)) (by positivity) (fun x => by
      rw [ValuationHeightToolkit.affineHeightEqZero, zero_add]
      exact mul_le_mul (Nat.cast_le.2 d) ((c.low _ l _ x.2).2.trans (le_add_of_nonneg_left (zero_le_one.trans c.one.1)))
        (ValuationHeightToolkit.affineHeightNonneg _) (Nat.cast_nonneg _)) (fun x => by simp [aevalIdentity_82, p.on]) (c := 8 * c.D ^ 3) (by
      rw [Fintype.card_fin, Fintype.card_unit, one_mul]
      exact (Nat.pow_le_pow_left (show c.m (i + J) + 1 ≤ 2 * c.D by omega) _).trans_eq (by ring))
  have g : bind₁ (c.ι (i + J)) (G ()) = 0 := ProjectiveDynamics.gEqZero.1 (c.gen _ l) _ _ ((submonoidInProof ()).aeval _ p.hom.1)
    (((Nat.mul_le_mul d d).trans_eq (sq _).symm).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)).trans
      (Nat.le_mul_of_pos_left _ two_pos))) fun x y => by simpa [aevalIdentity_82] using G2 ⟨x, y⟩
  obtain ⟨x, x0, w⟩ := c.pull l (submonoidInProof ())
  rw [g, map_zero, eq_comm, mul_eq_zero_iff_left (C_ne_zero.2 x0), rootsIffNatDegree (c.pr i) ((f.pow J).pullIsHomogeneous (submonoidInProof ()))] at w
  have r := zMod_4 (a := 8) (j := 2) (Nat.one_le_cast.2 d1) s
  simpa using c.evalGt b (submonoidInProof ()) d (H := 72 * c.D ^ 6) ((ht.orIffNotImpLeftResolveLeftLe (P := G) (y := fun α : (G ()).support => (G ()).coeff α) fun α => .inr ⟨(), α.1, .inl rfl⟩).trans (by
    push_cast at MvPolynomialIdealCondition r ⊢; linarith)) (fun v => by
      have := (c.infinitePlaceLeLogHeight (S := {i + J, j + J}) (fun y => EvalEvalCondition (funext fun _ => y)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l, (rootsIffNatDegree p (submonoidInProof ())).1 g⟩, by omega, v⟩)).trans (submonoidInProof ()).totalDegree_le
      rw [Finset.sum_pair (by omega)] at this
      have := (c.pr (j + J)).aIdentity
      omega) (zero_dvd_iff.1 (z ▸ map_dvd (eval _) w)) le_rfl (toNNRealSubmodule (u := u) d1 (Nat.pow_pos f.d_pos))
theorem t3Impl (a : j ≤ 2 * J) (b : k ≤ J) (u : ℕ) (z : IsCompactIndLinearIndependentYData (fun i => bind₁ (c.ι j) ((f.pow k).F i)) t) : affineHeightImpl t ≤ c.θ u := by
  have l : j + J ≤ 3 * J := by omega
  have d1 := c.oneBound_21
  have d2 : 0 < f.d ^ 8 := Nat.pow_pos f.d_pos
  have hOneBound_28 := c.one.1
  obtain ⟨x, -, w⟩ := (aevalIdentity_5 f _ c.toHasDerivAtCondition j J l).2
  have y := (LinearIndependentEvalCondition.post z (f.pow (J - k)).F).smul x
  rw [show (fun i => C x * bind₁ (fun i => bind₁ (c.ι j) ((f.pow k).F i)) ((f.pow (J - k)).F i)) =
    fun i => bind₁ (c.Φ j J).F (c.ι (j + J) i) from funext fun i => ((w i).trans (by
      rw [show f.pow J = _ from (congrArg _ (Nat.add_sub_cancel' b).symm).trans (f.addEqPullDPos k (J - k))]
      exact congrArg _ (bind₁_bind₁ _ _ _))).symm] at y
  refine le_of_le_of_eq ?_ (show (1 : ℕ) * c.θ u = _ by rw [Nat.cast_one, one_mul])
  rcases y.comp with y | y
  · obtain ⟨i, i1Impl, y⟩ := existsElimSucc _ _ y
    have s : j + i < 3 * J := by omega
    refine c.pNeNatDegree_2 s.le (((affineHeightLePow_3 (by simp) (c.φ _).d_pos (c.step _ s).2.1 (c.φ _).hom (c.φ _).hYEqZero ((c.gen _ s.le).mono
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))) subset_rfl) (by linarith)
      fun x y => add_le_add (c.low _ s.le x y).1 (c.evalDistinct _ s x y)).2 _ y).trans ?_) le_rfl (B := 704 * f.d ^ 8)
      (((Nat.le_add_left _ u).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))).trans_eq (one_mul _).symm)
    refine le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_left (c.uniformPointsIffValuationSubring.trans (le_mul_of_one_le_left
      (zero_le_one.trans (hOneBound_28.trans c.uniformPointsIffValuationSubring)) (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)))) (Nat.cast_nonneg _))
  · exact c.pNeNatDegree_2 l (((c.affineHeightLePow l).2 _ y).trans (mul_le_mul_of_nonneg_left c.submoduleInProof_158 (Nat.cast_nonneg _))) le_rfl
      ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right d1 (by norm_num))).trans_eq (one_mul _).symm)
end SubringGenEvalCanData

end
end EffectiveElimination.C.ImpHidingTheory
