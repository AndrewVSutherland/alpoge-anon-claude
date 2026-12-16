import P.ShafarevichVarieties.EffectiveDefinability.IsSaturated
set_option autoImplicit false
namespace EffectiveDefinability.ExistsLtSuccRightPairUnpairTheory
open NatPairUnpairPairTheory
abbrev matrixInProof_44 (M : AlgebraicNumbersMatrixIntermediate) (f : ℕ → ℕ → ℕ) (x y : M.T .n) : M.T .n := M.ap (a := .n) (b := .n) (c := .n) f x y
def R (f : ℕ → ℕ → ℕ) : Prop := subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ a b, matrixInProof_44 M f (dNotMemAdjoin M a) (dNotMemAdjoin M b) = dNotMemAdjoin M (f a b)
abbrev T2Impl (t : ∀ M : AlgebraicNumbersMatrixIntermediate, padicAlgCl M [.n, .n] → M.T .n) : Prop := matrixInProof_24 (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) [subInProof_46.n, subInProof_46.n] subInProof_46.n t
theorem matrixAddBoundGt : T2Impl fun _ e => e.2.1 := (matrixInProof_24.tendstoGtCoeff subInProof_46.n (matrixInProof_24.hd (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) [] subInProof_46.n) :)
theorem idealSpan_4 : T2Impl fun _ e => e.1 := matrixInProof_24.hd [subInProof_46.n] subInProof_46.n
theorem tendstoGtAtTop_2 : T2Impl fun M _ => dNotMemAdjoin M 0 := matrixInProof_24.addBound_2 (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) [subInProof_46.n, subInProof_46.n] subInProof_46.n (0 : ℕ)
variable {t u : ∀ M : AlgebraicNumbersMatrixIntermediate, padicAlgCl M [.n, .n] → M.T .n} {f g h p : ℕ → ℕ → ℕ}
theorem aevalIdentity_46 (f : ℕ → ℕ → ℕ) (a : T2Impl t) (b : T2Impl u) : T2Impl fun M e => matrixInProof_44 M f (t M e) (u M e) := (matrixInProof_24.ap (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) (a := subInProof_46.n) (b := subInProof_46.n) (c := subInProof_46.n) f a b :)
theorem ev (a : T2Impl t) (b : T2Impl u) (e : ∀ x y : ℕ, t (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (y, x, ()) = u (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (y, x, ())) : subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ x y : M.T subInProof_46.n, t M (y, x, ()) = u M (y, x, ()) :=
  ⟨_, (MatrixPderivGtNotAndCases.eq a b).all.all, e, fun _ h => h⟩
theorem aevalEqPolynomial_2 (M : AlgebraicNumbersMatrixIntermediate) (a : ℕ) : dNotMemAdjoin M (a + 1) = matrixInProof_44 M (fun a _ => a + 1) (dNotMemAdjoin M a) (dNotMemAdjoin M a) := Function.iterate_succ_apply' _ _ _
theorem computableGt : R fun a _ => a := (ev (aevalIdentity_46 (fun a _ => a) matrixAddBoundGt idealSpan_4) matrixAddBoundGt fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem snd : R fun _ b => b := (ev (aevalIdentity_46 (fun _ b => b) matrixAddBoundGt idealSpan_4) idealSpan_4 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem evalGt : R fun _ _ => 0 := (ev (aevalIdentity_46 (fun _ _ => 0) matrixAddBoundGt idealSpan_4) tendstoGtAtTop_2 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem succLeMul : R fun a _ => a + 1 := (ev (aevalIdentity_46 (fun a _ => a + 1) matrixAddBoundGt idealSpan_4) (aevalIdentity_46 (fun a _ => a + 1) matrixAddBoundGt matrixAddBoundGt) fun _ _ => rfl).mono fun M e a _ => (e _ _).trans (aevalEqPolynomial_2 M a).symm
theorem R.renameEqCoeff (a : R f) (b : R g) (c : R h) : R fun x y => f (g x y) (h x y) :=
  ((ev (aevalIdentity_46 (fun x y => f (g x y) (h x y)) matrixAddBoundGt idealSpan_4) (aevalIdentity_46 f (aevalIdentity_46 g matrixAddBoundGt idealSpan_4) (aevalIdentity_46 h matrixAddBoundGt idealSpan_4)) fun _ _ => rfl).depGt (a.depGt (b.depGt c))).mono fun M e x y =>
    (e.1 _ _).trans ((congrArg₂ (matrixInProof_44 M f) (e.2.2.1 x y) (e.2.2.2 x y)).trans (e.2.1 _ _))
theorem R.subringLinearMap (a : R f) (e : ∀ x y, g x y = f x y) : R g := (funext₂ e : g = f) ▸ a
theorem matrixInProof_12 (a : R f) (b : R g) (c : R p) (e0 : ∀ x, h x 0 = f x x) (e1 : ∀ x y, h x (y + 1) = g (p x y) (h x y)) : R h :=
  (((ev (aevalIdentity_46 h matrixAddBoundGt tendstoGtAtTop_2) (aevalIdentity_46 f matrixAddBoundGt matrixAddBoundGt) fun x _ => e0 x).depGt (ev (aevalIdentity_46 h matrixAddBoundGt (aevalIdentity_46 (fun a _ => a + 1) idealSpan_4 idealSpan_4)) (aevalIdentity_46 g (aevalIdentity_46 p matrixAddBoundGt idealSpan_4) (aevalIdentity_46 h matrixAddBoundGt idealSpan_4)) e1)).depGt (a.depGt (b.depGt c))).mono
    fun M e x y => by
      induction y with
      | zero => exact (e.1.1 _ (dNotMemAdjoin M 0)).trans ((e.2.1 x x).trans (congrArg _ (e0 x).symm))
      | succ y ih =>
        rw [aevalEqPolynomial_2, e1]
        exact (e.1.2 _ _).trans ((congrArg₂ (matrixInProof_44 M g) (e.2.2.2 x y) ih).trans (e.2.2.1 _ _))
theorem add : R (· + ·) := matrixInProof_12 computableGt (succLeMul.renameEqCoeff snd snd) computableGt (fun _ => rfl) fun _ _ => rfl
theorem mul : R (· * ·) := matrixInProof_12 evalGt (add.renameEqCoeff snd computableGt) computableGt (fun _ => rfl) fun _ _ => rfl
theorem intermediateFieldGt : R (· - ·) := matrixInProof_12 computableGt (matrixInProof_12 (h := fun _ b => b - 1) evalGt computableGt snd (fun _ => rfl) fun _ _ => rfl) computableGt (fun _ => rfl) fun _ _ => rfl
theorem evalEqZero : R Nat.pair := by
  have o := succLeMul.renameEqCoeff evalGt evalGt
  have i := intermediateFieldGt.renameEqCoeff o (intermediateFieldGt.renameEqCoeff snd computableGt)
  refine (add.renameEqCoeff (mul.renameEqCoeff (intermediateFieldGt.renameEqCoeff o i) (add.renameEqCoeff (mul.renameEqCoeff snd snd) computableGt)) (mul.renameEqCoeff i (add.renameEqCoeff (add.renameEqCoeff (mul.renameEqCoeff computableGt computableGt) computableGt) snd))).subringLinearMap fun x y => ?_
  rw [Nat.pair]
  split_ifs with l
  · simp [show 1 - (y - x) = 0 by omega]
  · simp [show y - x = 0 by omega]
theorem fderivIdentity {l : ℕ → ℕ} (a : R f) (e : ∀ x y, l (Nat.pair x y) = f x y) : R fun x _ => l x :=
  (((ev (aevalIdentity_46 (fun x _ => l x) matrixAddBoundGt idealSpan_4) (aevalIdentity_46 (fun x _ => l x) matrixAddBoundGt matrixAddBoundGt) fun _ _ => rfl).depGt (ev (aevalIdentity_46 (fun x _ => l x) (aevalIdentity_46 Nat.pair matrixAddBoundGt idealSpan_4) (aevalIdentity_46 Nat.pair matrixAddBoundGt idealSpan_4)) (aevalIdentity_46 f matrixAddBoundGt idealSpan_4) e)).depGt
    (a.depGt evalEqZero)).mono fun M q x y => by
      obtain ⟨⟨b, c⟩, rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = x := ⟨_, Nat.pair_unpair x⟩
      refine (q.1.1 _ _).trans ?_
      show matrixInProof_44 M _ (dNotMemAdjoin M (b.pair c)) (dNotMemAdjoin M (b.pair c)) = dNotMemAdjoin M (l (b.pair c))
      rw [e, ← q.2.2 b c]
      exact (q.1.2 _ _).trans (q.2.1 b c)
theorem monicEqAlgebraMap {l : ℕ → ℕ} (a : Nat.Primrec l) : R fun x _ => l x := by
  have le : R fun x _ => x.unpair.1 := fderivIdentity computableGt fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have relIndexNeZero : R fun x _ => x.unpair.2 := fderivIdentity snd fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  induction a with
  | zero => exact evalGt
  | succ => exact succLeMul
  | left => exact le
  | right => exact relIndexNeZero
  | pair _ _ a b => exact evalEqZero.renameEqCoeff a b
  | comp _ _ a b => exact a.renameEqCoeff b b
  | @prec f g _ _ a b =>
    exact (matrixInProof_12 (h := fun z n => n.rec (f z) fun y IH => g (z.pair (y.pair IH))) a (b.renameEqCoeff (evalEqZero.renameEqCoeff le (evalEqZero.renameEqCoeff relIndexNeZero snd)) snd) evalEqZero (fun _ => rfl)
      fun x y => (congrArg (fun q : ℕ × ℕ => g (q.1.pair (q.2.pair _))) (Nat.unpair_pair x y)).symm).renameEqCoeff le relIndexNeZero

theorem rep : EffectiveDefinability.PrimrecSubringCondition := by
  refine ⟨fun f a => ((monicEqAlgebraMap (Primrec₂.unpaired'.2 a)).renameEqCoeff evalEqZero evalEqZero).subringLinearMap fun x y => (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair x y)).symm, ?_⟩
  have z := MatrixPderivGtNotAndCases.pderivGt (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) (a := subInProof_46.n) (b := subInProof_46.n) (· < ·) matrixAddBoundGt tendstoGtAtTop_2
  have a := MatrixPderivGtNotAndCases.pderivGt (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) (a := subInProof_46.n) (b := subInProof_46.n) (· < ·) matrixAddBoundGt (aevalIdentity_46 (fun a _ => a + 1) idealSpan_4 idealSpan_4)
  have b := MatrixPderivGtNotAndCases.pderivGt (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) (a := subInProof_46.n) (b := subInProof_46.n) (· < ·) matrixAddBoundGt idealSpan_4
  have c := MatrixPderivGtNotAndCases.eq matrixAddBoundGt idealSpan_4
  refine ⟨_, (z.not.and ((a.and (b.not.and c.not)).not.and ((b.and a.not).not.and (c.and a.not).not))).all.all, fun (x y : ℕ) => ?_, fun M e x n => ?_⟩
  · show ¬ x < 0 ∧ ¬ (x < y + 1 ∧ ¬ x < y ∧ ¬ x = y) ∧ ¬ (x < y ∧ ¬ x < y + 1) ∧ ¬ (x = y ∧ ¬ x < y + 1)
    omega
  induction n with
  | zero => exact iff_of_false (e x x).1 fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨-, p, q, r⟩ := e x (dNotMemAdjoin M n)
    rw [aevalEqPolynomial_2, Nat.exists_lt_succ_right, ← ih]
    exact ⟨fun l => by_contra fun o => p ⟨l, not_or.1 o⟩, fun l => by_contra fun o => l.elim (fun l => q ⟨l, o⟩) fun l => r ⟨l, o⟩⟩
end EffectiveDefinability.ExistsLtSuccRightPairUnpairTheory
