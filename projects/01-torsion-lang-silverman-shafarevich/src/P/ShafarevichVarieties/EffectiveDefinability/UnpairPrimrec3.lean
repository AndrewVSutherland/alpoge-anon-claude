import P.ShafarevichVarieties.EffectiveDefinability.IsSaturated
set_option autoImplicit false

noncomputable section
namespace EffectiveDefinability.NatDoubleNatDoubleSuccTheory
open NatPairUnpairPairTheory
theorem valuationEqOne_3 : Primrec₂ fun a _ : ℕ => 2 * a := (Primrec.nat_double.comp Primrec.fst).to₂
theorem subInProof_7 : Primrec₂ fun a _ : ℕ => 2 * a + 1 := (Primrec.nat_double_succ.comp Primrec.fst).to₂
theorem p3Impl : Primrec₂ fun a _ : ℕ => a.unpair.2 := (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to₂
theorem primrecGtPair : Primrec₂ fun a i : ℕ => Nat.pair a.unpair.1 i := (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂
theorem primrecGt {f : ℕ → ℕ} (h : Primrec f) : Primrec₂ fun a _ : ℕ => f a := (h.comp Primrec.fst).to₂

section
variable {σ : Type} {L : σ → Type} {Γ : List σ} {φ ψ : ∀ M : AddBoundPderivGtSubmoduleAndData L, padicAlgCl M Γ → Prop} {s s' s'' : σ}
theorem continuousAtGt (h : MatrixPderivGtNotAndCases Γ φ) (e : ∀ M x, φ M x ↔ ψ M x) : MatrixPderivGtNotAndCases Γ ψ := (funext fun M => funext fun x => propext (e M x) : φ = ψ) ▸ h
theorem andNotGt (h : MatrixPderivGtNotAndCases Γ φ) (h' : MatrixPderivGtNotAndCases Γ ψ) : MatrixPderivGtNotAndCases Γ fun M x => φ M x → ψ M x :=
  continuousAtGt (h.and h'.not).not fun _ _ => ⟨fun u a => by_contra fun b => u ⟨a, b⟩, fun u a => a.2 (u a.1)⟩
theorem iffAndIffDef (h : MatrixPderivGtNotAndCases Γ φ) (h' : MatrixPderivGtNotAndCases Γ ψ) : MatrixPderivGtNotAndCases Γ fun M x => φ M x ↔ ψ M x := continuousAtGt ((andNotGt h h').and (andNotGt h' h)) fun _ _ => iff_def.symm
theorem existsSubring_4 {χ : ∀ M : AddBoundPderivGtSubmoduleAndData L, padicAlgCl M (s :: Γ) → Prop} (h : MatrixPderivGtNotAndCases (s :: Γ) χ) : MatrixPderivGtNotAndCases Γ fun M e => ∃ x : M.T s, χ M (x, e) := continuousAtGt h.not.all.not fun _ _ => not_forall_not
theorem ev {χ : ∀ M : AddBoundPderivGtSubmoduleAndData L, padicAlgCl M [] → Prop} (h : MatrixPderivGtNotAndCases [] χ) (t : χ (submoduleInProof_24 L) ()) : subringInProof_10 fun M => χ M () := ⟨χ, h, t, fun _ u => u⟩
theorem valueEqZero_36 : matrixInProof_24 (s :: Γ) s fun (_ : AddBoundPderivGtSubmoduleAndData L) e => e.1 := .hd Γ s
theorem valuationEqOne_9 : matrixInProof_24 (s' :: s :: Γ) s fun (_ : AddBoundPderivGtSubmoduleAndData L) e => e.2.1 := matrixInProof_24.tendstoGtCoeff s' (valueEqZero_36 (L := L) (Γ := Γ) (s := s))
theorem matrixGt_12 : matrixInProof_24 (s'' :: s' :: s :: Γ) s fun (_ : AddBoundPderivGtSubmoduleAndData L) e => e.2.2.1 := matrixInProof_24.tendstoGtCoeff s'' (valuationEqOne_9 (L := L) (Γ := Γ) (s := s) (s' := s'))
end

abbrev R (M : AlgebraicNumbersMatrixIntermediate) (φ : subringInProof_4) : M.T .n → M.T .e → Prop := M.pderivGt (a := .n) (b := .e) (φ.IsSaturatedImpl ℂ)
abbrev A (M : AlgebraicNumbersMatrixIntermediate) : M.T .e → M.T .n → M.T .k := M.ap (a := .e) (b := .n) (c := .k) fun e i => e i
abbrev N (M : AlgebraicNumbersMatrixIntermediate) (f : ℕ → ℕ → ℕ) : M.T .n → M.T .n → M.T .n := M.ap (a := .n) (b := .n) (c := .n) f
abbrev I (M : AlgebraicNumbersMatrixIntermediate) : M.T .e → M.T .e → M.T .e := M.ap (a := .e) (b := .e) (c := .e) (ilImpl (α := ℂ))
abbrev S (M : AlgebraicNumbersMatrixIntermediate) (r : ℕ → ℕ → ℕ) : M.T .n → M.T .e → M.T .e := M.ap (a := .n) (b := .e) (c := .e) fun (n : ℕ) (e : E) (i : ℕ) => e (r n i)
section
variable {Γ : List subInProof_46} {t t' : ∀ M : AlgebraicNumbersMatrixIntermediate, padicAlgCl M Γ → M.T .n} {u u' : ∀ M : AlgebraicNumbersMatrixIntermediate, padicAlgCl M Γ → M.T .e}
theorem submoduleZMod_10 (φ : subringInProof_4) (h : matrixInProof_24 Γ .n t) (h' : matrixInProof_24 Γ .e u) : MatrixPderivGtNotAndCases Γ fun M x => R M φ (t M x) (u M x) := MatrixPderivGtNotAndCases.pderivGt _ h h'
theorem tA (h : matrixInProof_24 Γ .e u) (h' : matrixInProof_24 Γ .n t) : matrixInProof_24 Γ .k fun M x => A M (u M x) (t M x) := matrixInProof_24.ap _ h h'
theorem matrixGt_3 (f : ℕ → ℕ → ℕ) (h : matrixInProof_24 Γ .n t) (h' : matrixInProof_24 Γ .n t') : matrixInProof_24 Γ .n fun M x => N M f (t M x) (t' M x) := matrixInProof_24.ap _ h h'
theorem addBoundGt (h : matrixInProof_24 Γ .e u) (h' : matrixInProof_24 Γ .e u') : matrixInProof_24 Γ .e fun M x => I M (u M x) (u' M x) := matrixInProof_24.ap _ h h'
theorem mvPowerSeries_4 (r : ℕ → ℕ → ℕ) (h : matrixInProof_24 Γ .n t) (h' : matrixInProof_24 Γ .e u) : matrixInProof_24 Γ .e fun M x => S M r (t M x) (u M x) := matrixInProof_24.ap _ h h'
theorem tendstoAtTop : matrixInProof_24 Γ .n fun (M : AlgebraicNumbersMatrixIntermediate) _ => dNotMemAdjoin M 0 := matrixInProof_24.addBound_2 (AnalyticOnNhdBallMapsToKroneckerData := AnalyticOnNhdBallMapsToKroneckerData) Γ .n (0 : ℕ)
theorem linearIndependentIff : matrixInProof_24 Γ .n fun (M : AlgebraicNumbersMatrixIntermediate) _ => dNotMemAdjoin M 1 := (matrixGt_3 (fun a _ => a + 1) (tendstoAtTop (Γ := Γ)) tendstoAtTop :)
theorem spanIff : matrixInProof_24 Γ .n fun (M : AlgebraicNumbersMatrixIntermediate) _ => dNotMemAdjoin M 2 := (matrixGt_3 (fun a _ => a + 1) (linearIndependentIff (Γ := Γ)) linearIndependentIff :)
end
theorem differentiableOnGtEval (φ : subringInProof_4) {χ : ∀ M : AlgebraicNumbersMatrixIntermediate, padicAlgCl M [subInProof_46.e, subInProof_46.n] → Prop} (h : MatrixPderivGtNotAndCases [subInProof_46.e, subInProof_46.n] χ) (t : ∀ (a : ℕ) (e : E), φ.IsSaturatedImpl ℂ a e ↔ χ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (e, a, ())) :
    subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ x e, R M φ x e ↔ χ M (e, x, ()) := (ev (iffAndIffDef (submoduleZMod_10 φ valuationEqOne_9 valueEqZero_36) h).all.all t).mono fun _ u => u

theorem mulIdentity_1227 {α : Type} (e e' : ℕ → α) (i : ℕ) : ilImpl e e' (2 * i) = e i := by
  rw [ilImpl, if_pos (Nat.mul_mod_right 2 i), Nat.mul_div_cancel_left i two_pos]
theorem addIdentity_1112 {α : Type} (e e' : ℕ → α) (i : ℕ) : ilImpl e e' (2 * i + 1) = e' i := by
  rw [ilImpl, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
theorem divLeSelfTransLtLt {α : Type} {e e' v v' : ℕ → α} {m : ℕ} (h : ∀ i < m, e i = v i) (h' : ∀ i < m, e' i = v' i) : ∀ i < m, ilImpl e e' i = ilImpl v v' i := fun i l => by
  rw [ilImpl, ilImpl, h _ ((Nat.div_le_self i 2).trans_lt l), h' _ ((Nat.div_le_self i 2).trans_lt l)]

theorem fin (K : Type) [Field K] (φ : subringInProof_4) : ∀ n, ∃ m, ∀ e v : ℕ → K, (∀ i < m, e i = v i) → (φ.IsSaturatedImpl K n e ↔ φ.IsSaturatedImpl K n v) := by
  induction φ with
  | add => exact fun n => ⟨3, fun e v h => show e 0 + e 1 = e 2 ↔ v 0 + v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | mul => exact fun n => ⟨3, fun e v h => show e 0 * e 1 = e 2 ↔ v 0 * v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | one => exact fun n => ⟨1, fun e v h => show e 0 = 1 ↔ v 0 = 1 by rw [h 0 (by omega)]⟩
  | not φ ih => exact fun n => (ih n).imp fun m a e v h => not_congr (a e v h)
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨m, a⟩ := ih n
    obtain ⟨m', b⟩ := ih' n
    exact ⟨m + m', fun e v h => and_congr (a e v fun i l => h i (by omega)) (b e v fun i l => h i (by omega))⟩
  | ex φ ih => exact fun n => (ih n).imp fun m a e v h => exists_congr fun e' => a _ _ (divLeSelfTransLtLt h fun _ _ => rfl)
  | all φ ih =>
    intro n
    choose m a using ih
    exact ⟨(Finset.range n.unpair.2).sup fun j => m (Nat.pair n.unpair.1 j), fun e v h => forall₂_congr fun j l => a _ e v fun i u =>
      h i (u.trans_le (Finset.le_sup (f := fun j => m (Nat.pair n.unpair.1 j)) (Finset.mem_range.2 l)))⟩
  | supportEqAlgebraMap f r hf hr φ ih =>
    intro n
    obtain ⟨m, a⟩ := ih (f n)
    exact ⟨(Finset.range m).sup (r n) + 1, fun e v h => a _ _ fun i l => h _ (Nat.lt_succ_of_le (Finset.le_sup (f := r n) (Finset.mem_range.2 l)))⟩

theorem subringIdentity_19 (rep : PrimrecSubringCondition) : subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ e e', polynomialMvPolynomial_3 M (I M e e') = ilImpl (polynomialMvPolynomial_3 M e) (polynomialMvPolynomial_3 M e') := by
  have s : subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ e e' x, A M (I M e e') (N M (fun a _ => 2 * a) x x) = A M e x ∧ A M (I M e e') (N M (fun a _ => 2 * a + 1) x x) = A M e' x :=
    (ev (L := AnalyticOnNhdBallMapsToKroneckerData) ((MatrixPderivGtNotAndCases.eq (Γ := [subInProof_46.n, subInProof_46.e, subInProof_46.e]) (tA (addBoundGt matrixGt_12 valuationEqOne_9) (matrixGt_3 (fun a _ => 2 * a) valueEqZero_36 valueEqZero_36)) (tA matrixGt_12 valueEqZero_36)).and
      (MatrixPderivGtNotAndCases.eq (tA (addBoundGt matrixGt_12 valuationEqOne_9) (matrixGt_3 (fun a _ => 2 * a + 1) valueEqZero_36 valueEqZero_36)) (tA valuationEqOne_9 valueEqZero_36))).all.all.all fun (e e' : E) (x : ℕ) => ⟨mulIdentity_1227 e e' x, addIdentity_1112 e e' x⟩).mono fun _ u => u
  refine (s.depGt ((rep.1 _ valuationEqOne_3).depGt (rep.1 _ subInProof_7))).mono fun M h e e' => funext fun i => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [mulIdentity_1227]
    exact (congrArg (A M (I M e e')) (h.2.1 j j)).symm.trans (h.1 e e' _).1
  · rw [addIdentity_1112]
    exact (congrArg (A M (I M e e')) (h.2.2 j j)).symm.trans (h.1 e e' _).2

theorem mvPolynomialInProof_206 (rep : PrimrecSubringCondition) {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) : subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ a e, polynomialMvPolynomial_3 M (S M r (dNotMemAdjoin M a) e) = fun i => polynomialMvPolynomial_3 M e (r a i) := by
  have s : subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ x e y, A M (S M r x e) y = A M e (N M r x y) :=
    (ev (L := AnalyticOnNhdBallMapsToKroneckerData) (MatrixPderivGtNotAndCases.eq (Γ := [subInProof_46.n, subInProof_46.e, subInProof_46.n]) (tA (mvPowerSeries_4 r matrixGt_12 valuationEqOne_9) valueEqZero_36) (tA valuationEqOne_9 (matrixGt_3 r matrixGt_12 valueEqZero_36))).all.all.all fun _ _ _ => rfl).mono fun _ u => u
  exact (s.depGt (rep.1 r hr)).mono fun M h a e => funext fun i => (h.1 _ e _).trans (congrArg (A M e) (h.2 a i))

theorem repDetIdentity_2 : EncCondition := by
  intro rep detIdentity_2 φ
  induction φ with
  | add =>
    exact (differentiableOnGtEval .add (MatrixPderivGtNotAndCases.eq (matrixInProof_24.ap (c := subInProof_46.k) (fun x y : ℂ => x + y) (tA valueEqZero_36 tendstoAtTop) (tA valueEqZero_36 linearIndependentIff)) (tA valueEqZero_36 spanIff)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.1 (polynomialMvPolynomial_3 M e 0) (polynomialMvPolynomial_3 M e 1)).symm)
  | mul =>
    exact (differentiableOnGtEval .mul (MatrixPderivGtNotAndCases.eq (matrixInProof_24.ap (c := subInProof_46.k) (fun x y : ℂ => x * y) (tA valueEqZero_36 tendstoAtTop) (tA valueEqZero_36 linearIndependentIff)) (tA valueEqZero_36 spanIff)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.2.1 (polynomialMvPolynomial_3 M e 0) (polynomialMvPolynomial_3 M e 1)).symm)
  | one => exact (differentiableOnGtEval .one (MatrixPderivGtNotAndCases.eq (tA valueEqZero_36 tendstoAtTop) (matrixInProof_24.addBound_2 _ subInProof_46.k (1 : ℂ))) fun _ _ => Iff.rfl).mono fun M h F f a e => (h _ e).trans (Eq.congr_right f.2.2.symm)
  | not φ ih => exact ((differentiableOnGtEval φ.not (MatrixPderivGtNotAndCases.not (submoduleZMod_10 φ valuationEqOne_9 valueEqZero_36)) fun _ _ => Iff.rfl).depGt ih).mono fun M h F f a e => (h.1 _ e).trans (not_congr (h.2 F f a e))
  | and φ ψ ih ih' =>
    exact ((differentiableOnGtEval (φ.and ψ) (MatrixPderivGtNotAndCases.and (submoduleZMod_10 φ valuationEqOne_9 valueEqZero_36) (submoduleZMod_10 ψ valuationEqOne_9 valueEqZero_36)) fun _ _ => Iff.rfl).depGt (ih.depGt ih')).mono fun M h F f a e =>
      (h.1 _ e).trans (and_congr (h.2.1 F f a e) (h.2.2 F f a e))
  | ex φ ih =>
    refine ((differentiableOnGtEval φ.ex (existsSubring_4 (s := subInProof_46.e) (submoduleZMod_10 φ matrixGt_12 (addBoundGt valuationEqOne_9 valueEqZero_36))) fun _ _ => Iff.rfl).depGt (ih.depGt ((subringIdentity_19 rep).depGt detIdentity_2))).mono fun M h F f a e => (h.1 _ e).trans ?_
    obtain ⟨m, hm⟩ := @fin _ F φ a
    have k : ∀ e', R M φ (dNotMemAdjoin M a) (I M e e') ↔ @subringInProof_4.IsSaturatedImpl _ F φ a (ilImpl (polynomialMvPolynomial_3 M e) (polynomialMvPolynomial_3 M e')) := fun e' => by
      rw [← h.2.2.1 e e']
      exact h.2.1 F f a _
    refine ⟨fun ⟨e', u⟩ => ⟨_, (k e').1 u⟩, fun ⟨v, u⟩ => ?_⟩
    obtain ⟨e', he⟩ := h.2.2.2.2 v m
    exact ⟨e', (k e').2 ((hm _ _ (divLeSelfTransLtLt (fun _ _ => rfl) he)).2 u)⟩
  | all φ ih =>
    refine ((differentiableOnGtEval φ.all (MatrixPderivGtNotAndCases.all (s := subInProof_46.n) (andNotGt (MatrixPderivGtNotAndCases.pderivGt (a := subInProof_46.n) (b := subInProof_46.n) (fun x y : ℕ => x < y) valueEqZero_36 (matrixGt_3 (fun a _ => a.unpair.2) matrixGt_12 matrixGt_12))
      (submoduleZMod_10 φ (matrixGt_3 (fun a i => Nat.pair a.unpair.1 i) matrixGt_12 valueEqZero_36) valuationEqOne_9))) fun _ _ => Iff.rfl).depGt (ih.depGt (rep.2.depGt ((rep.1 _ p3Impl).depGt (rep.1 _ primrecGtPair))))).mono
        fun M h F f a e => (h.1 _ e).trans ?_
    have l : ∀ y, M.pderivGt (a := .n) (b := .n) (fun x y : ℕ => x < y) y (N M (fun a _ => a.unpair.2) (dNotMemAdjoin M a) (dNotMemAdjoin M a)) ↔ ∃ i < a.unpair.2, y = dNotMemAdjoin M i := fun y =>
      (iff_of_eq (congrArg (M.pderivGt (a := .n) (b := .n) (fun x y : ℕ => x < y) y) (h.2.2.2.1 a a))).trans (h.2.2.1 y _)
    have k : ∀ i, R M φ (N M (fun a i => Nat.pair a.unpair.1 i) (dNotMemAdjoin M a) (dNotMemAdjoin M i)) e ↔ @subringInProof_4.IsSaturatedImpl _ F φ (Nat.pair a.unpair.1 i) (polynomialMvPolynomial_3 M e) := fun i =>
      (iff_of_eq (congrArg (fun x => R M φ x e) (h.2.2.2.2 a i))).trans (h.2.1 F f _ e)
    refine ⟨fun u i b => (k i).1 (u _ ((l _).2 ⟨i, b, rfl⟩)), fun u y b => ?_⟩
    obtain ⟨i, c, rfl⟩ := (l y).1 b
    exact (k i).2 (u i c)
  | supportEqAlgebraMap g r hg hr φ ih =>
    refine ((differentiableOnGtEval (.supportEqAlgebraMap g r hg hr φ) (submoduleZMod_10 φ (matrixGt_3 (fun a _ => g a) valuationEqOne_9 valuationEqOne_9) (mvPowerSeries_4 r valuationEqOne_9 valueEqZero_36)) fun _ _ => Iff.rfl).depGt (ih.depGt ((mvPolynomialInProof_206 rep hr).depGt (rep.1 _ (primrecGt hg))))).mono
      fun M h F f a e => (h.1 _ e).trans ?_
    exact (iff_of_eq (congrArg (fun x => R M φ x (S M r (dNotMemAdjoin M a) e)) (h.2.2.2 a a))).trans ((h.2.1 F f _ _).trans
      (iff_of_eq (congrArg (@subringInProof_4.IsSaturatedImpl _ F φ (g a)) (h.2.2.1 a e))))
end EffectiveDefinability.NatDoubleNatDoubleSuccTheory
