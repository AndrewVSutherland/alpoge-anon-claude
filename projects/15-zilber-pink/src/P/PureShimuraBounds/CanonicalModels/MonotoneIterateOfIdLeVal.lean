import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition
import P.PureShimuraBounds.CongruenceSpans.CheckSynthOrderLtAckRight
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt

set_option autoImplicit false
namespace PureShimuraBounds.CanonicalModels
open PureShimura PureShimura.Dt
open InvariantKernel (MatrixZModCondition)
variable {F G : ℕ → ℕ} {D : Dt} {R R' B B' j k r M : ℕ} {κ : Type}
theorem addIdentity_20 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem monotoneInProof_9 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem monotoneIterateOfIdLeLtAckRightLe_2 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem rBound_3 (j R : ℕ) : R ≤ A j R := monotoneIterateOfIdLeLtAckRightLe_2 j.zero_le R
theorem specialisesElim (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.polynomialIdentity_2 b).trans (N.factorialBound b)
theorem submoduleCompletion_10 (h : 9 ≤ j) : submoduleCompletion (A j) := ⟨monotoneInProof_9 j, monotoneIterateOfIdLeLtAckRightLe_2 h⟩
theorem succHG (g : submoduleCompletion F) (R : ℕ) : R ≤ F R := (rBound_3 9 R).trans (g.le R)
theorem matrixEqTrace (g : submoduleCompletion F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (succHG g) h R
theorem monotoneInProof_20 (g : submoduleCompletion F) (j : ℕ) : Monotone F^[j] := g.mono.iterate j
theorem submoduleCompletion_4 (g : submoduleCompletion F) (h : 0 < j) : submoduleCompletion F^[j] := ⟨monotoneInProof_20 g j, fun R => (g.le R).trans (matrixEqTrace g (j := 1) h R)⟩
theorem mulLePow_15 (g : submoduleCompletion F) (j R : ℕ) : A (9 * j) R ≤ F^[j] R := by
  induction j with
  | zero => rfl
  | succ j h => rw [Nat.mul_succ, add_comm, ← addIdentity_20, Function.iterate_succ_apply']; exact (g.le _).trans (g.mono h)
theorem powLeAck_3 (F : ℕ → ℕ) (j : ℕ) : casesZero^[j] F = F^[99 ^ j] := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem impOfNatLe {K : Type} [CommRing K] {z : K} (h : IsAlgebraicSubringCondition R z) (l : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun i => (u.2.2.1 i).trans (Nat.cast_le.2 l), u.2.2.2⟩
theorem monotoneIterateOfIdLe {K α : Type} [Field K] [LstSubgroupCondition K α] {z : α} (h : MvPolynomialMatrixCondition K R z) (l : R ≤ R') : MvPolynomialMatrixCondition K R' z := fun i => impOfNatLe (h i) l
theorem matrixCommuteEq {α : Type} [LstSubgroupCondition ℂ α] {S : α → Prop} (h : ElimCardValuationSubringCondition R S) (l : R ≤ R') : ElimCardValuationSubringCondition R' S := fun w a w' a' e =>
  h w a w' a' fun P Q p q => e P Q ⟨p.1.trans l, fun m => impOfNatLe (p.2 m) l⟩ ⟨q.1.trans l, fun m => impOfNatLe (q.2 m) l⟩
theorem ofNatLeSubsemiringDep (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, monotoneIterateOfIdLe h.2.2 l⟩
theorem subalgebraInProof_36 {σ τ : Type} {α : Matrix σ τ ℚ} (h : subalgebraInProof_3 R α) (l : R ≤ R') : subalgebraInProof_3 R' α := fun i j => impOfNatLe (h i j) l
theorem subringInProof_92 (h : subringInProof M R) (l : R ≤ R') : subringInProof M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem memPtsCastLe {Γ} (h : MatrixZModCondition D Γ R) (l : R ≤ R') : MatrixZModCondition D Γ R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem castLeSubgroup {n} {γ : memPts n} (h : subringMvPolynomial R γ) (l : R ≤ R') : subringMvPolynomial R' γ :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.2 l), (h i j).2.trans (Nat.cast_le.2 l)⟩
theorem subgroupClosureMono (h : SubMembershipSubgroupCondition D M R) (l : R ≤ R') : SubMembershipSubgroupCondition D M R' :=
  ⟨h.1.trans (Subgroup.closure_mono fun _ u => ⟨u.1, castLeSubgroup u.2 l⟩), fun γ m => (h.2 γ m).imp fun _ u => ⟨castLeSubgroup u.1 l, u.2⟩⟩
theorem expAevalIdentity.mono {x : κ → ℂ} (h : expAevalIdentity R x) (l : R ≤ R') : expAevalIdentity R' x := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => impOfNatLe (u.2 i) l⟩⟩
theorem subgroupEquiv_3.mono {y} (h : subgroupEquiv_3 D R y) (l : R ≤ R') : subgroupEquiv_3 D R' y := ⟨h.1, monotoneIterateOfIdLe h.2 l⟩
theorem TotalDegreeMatrixCondition.mono {K K' : ℂ → Prop} {η : _ → Fin r → ℂ} {f : _ → κ → ℂ} (h : TotalDegreeMatrixCondition D K j η f) (l : ∀ z, K z → K' z) : TotalDegreeMatrixCondition D K' j η f :=
  h.imp fun _ => .imp fun _ u => ⟨u.1, fun i => ⟨(u.2 i).1, fun m => l _ ((u.2 i).2.1 m), (u.2 i).2.2⟩⟩
theorem addLeVal {η : _ → Fin r → ℂ} (h : GaloisActionOnPoints.BsImpl M k η) : BaseBaseInjAckData D M k η := ⟨h.2.2.2.1, h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, a, b⟩ =>
  AlgebraicCoordinates.K.subringInProof_61 (AlgebraicCoordinates.K.subringGtEval (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) a) b⟩⟩
variable (f : F ≤ G) (l : R ≤ R')
include f
theorem PullAddSubmonoidCondition.mono {Γ} {u : _ → Fin r → ℂ} (h : PullAddSubmonoidCondition F D B Γ k u) : PullAddSubmonoidCondition G D B Γ k u :=
  ⟨⟨memPtsCastLe h.sz.1 (f _), h.sz.2.1.trans (f _), fun B b y c => (h.sz.2.2 B b y c).mono (f _)⟩, h.isHomogeneousIdentity, h.sep⟩
theorem FiniteDimensionalSubringCondition.mono (h : FiniteDimensionalSubringCondition F) : FiniteDimensionalSubringCondition G := fun D R y s p => ⟨(h D R y s p).1.imp fun _ u => ⟨u.1, u.2.mono (f _)⟩, fun α a b c =>
  let ⟨u, v, N, w, w'⟩ := (h D R y s p).2 α a b c
  ⟨⟨u.1, fun a z => (u.2 a z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (f _))
    (pos_of_mul_pos_left (one_pos.trans_le ((u.2 a z).trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)).le)⟩, v, N, w.trans (f _), w'⟩⟩
theorem MatrixSubalgebraCondition_2.mono (h : MatrixSubalgebraCondition_2 F) : MatrixSubalgebraCondition_2 G := fun D R s => let ⟨m, E, π, ι, a, b⟩ := h D R s
  ⟨m, E, π, ι, fun j => ⟨ofNatLeSubsemiringDep (a j).1 (f _), (a j).2.1, subalgebraInProof_36 (a j).2.2.1 (f _), subalgebraInProof_36 (a j).2.2.2.1 (f _), (a j).2.2.2.2⟩, b⟩
theorem MatrixSubringCondition_10.mono (h : MatrixSubringCondition_10 F) : MatrixSubringCondition_10 G := fun H D φ z M R a b c d e i j k m =>
  (h H D φ z M R a b c d e i j k m).imp fun _ u => ⟨memPtsCastLe u.1 (f _), u.2⟩
theorem SubgroupEquivSubalgebraCondition.mono (h : SubgroupEquivSubalgebraCondition F) : SubgroupEquivSubalgebraCondition G := fun D R c a b => (h D R c a b).imp fun _ u => ⟨subalgebraInProof_36 u.1 (f _), subalgebraInProof_36 u.2.1 (f _), u.2.2⟩
omit f in
theorem iterateSuccApplyLeAddLeft (g : submoduleCompletion F) (h : SubmoduleIsHomogeneousCondition F) (j : ℕ) : SubmoduleIsHomogeneousCondition F^[j + 1] := fun D R s =>
  have e : F^[j + 1] R = F (F^[j] R) := Function.iterate_succ_apply' _ _ _
  have l := matrixEqTrace g (Nat.le_add_left 1 j) R
  ⟨e ▸ (h D _ (ofNatLeSubsemiringDep s (matrixEqTrace g j.zero_le R))).1, fun U y N v a b c i k => ((h D R s).2.1 U y N v a b c i k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sq_nonneg _)), fun M a b => subgroupClosureMono ((h D R s).2.2 M a b) l⟩
include l
theorem Val.mono {u : _ → κ → ℂ} (h : Val F D R u) : Val G D R' u := fun B b y c => (h B (l.trans b) y c).mono (f _)
theorem SubgroupSubgroupOfCarrier.mono (h : SubgroupSubgroupOfCarrier F D R) : SubgroupSubgroupOfCarrier G D R' := ⟨ofNatLeSubsemiringDep h.sd l, fun B b Γ k n u x y z => (h.dim B (l.trans b) Γ k n u x y z).trans
  (Nat.mul_le_mul_right _ (f _)), fun B b Γ k k' u x y z => h.subringEqOne B (l.trans b) Γ k k' u x y fun y c => z y (c.mono (f _)),
    fun B b M m => subgroupClosureMono (h.gen B (l.trans b) M m) (f _)⟩
theorem SubringSubMembershipCondition_2.mono (h : SubringSubMembershipCondition_2 F D R) : SubringSubMembershipCondition_2 G D R' := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h B (l.trans b) M m; ⟨Γ, a, k, r, u, c.mono f⟩
theorem SrcCompatAevalIffTgtData.mono {P Q : ∀ (_ _ : ℕ) {r : ℕ}, (MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) → Prop} (h : SrcCompatAevalIffTgtData F D P R) (q : ∀ M w r η, @P M w r η → Q M w η) :
    SrcCompatAevalIffTgtData G D Q R' := fun B b M m x y z => let ⟨w, r, η, a, c, d, e⟩ := h B (l.trans b) M m x y z
  ⟨w, r, η, a, c.trans (f _), q _ _ _ _ d, e.mono f le_rfl⟩
end PureShimuraBounds.CanonicalModels
