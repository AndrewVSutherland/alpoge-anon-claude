import P.DiophantineApplications.TwoAdicResidueFields.ValuationSubringK

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : ValuationEvalCondition D B T} {m : Fin 4} {w v : Valuation F Γ}
def SubringLamCondition (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := ∀ i, i ≠ m → w (u i) = maxCoordinateValuation w u
def subringInProof_5 (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := w (u m) < maxCoordinateValuation w u
def subfieldInProof_2 (u : Fin 4 → F) (w : Valuation F Γ) : Prop := ∀ i, w (u i) = maxCoordinateValuation w u
theorem unfoldLeSupLe (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ maxCoordinateValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem subfieldSubring (w : Valuation F Γ) (u : Fin 4 → F) : subfieldInProof_2 u w ∨ ∃ m, subringInProof_5 u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (unfoldLeSupLe w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem subfieldInProof_2.subalgebraSubring (h : subfieldInProof_2 u w) (m : Fin 4) : SubringLamCondition u m w := fun i _ => h i
theorem valuationPos (w : Valuation F Γ) {x : F} (h : x ≠ 0) : 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem mDistinct_3 {i : Fin 4} (h : i ≠ 0) : algebraMapMemV m id i ≠ m := fun z => finCasesFinCasNe m i 0 h (z.trans (mIdentity_7 m).symm)
theorem SubringLamCondition.germFilter (h : SubringLamCondition u m w) (i : Fin 4) : w (germFilter (algebraMapMemV m u) i) = w (u (algebraMapMemV m id i)) / maxCoordinateValuation w u := by
  rw [FourTermFunctionFields.germFilter, map_div₀, Valuation.map_neg, finCasesEq u m i, finCasesEq u m 3, h _ (mDistinct_3 (i := 3) (by decide))]
theorem valuePos_92 (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) : 0 < maxCoordinateValuation w u := (valuationPos w (hu 0)).trans_le (unfoldLeSupLe w u 0)
theorem SubringLamCondition.cartanMatrixIdentity (h : SubringLamCondition u m w) (hu : ∀ i, u i ≠ 0) {i : Fin 4} (hi : i ≠ 0) : w (FourTermFunctionFields.germFilter (algebraMapMemV m u) i) = 1 := by
  rw [h.germFilter, h _ (mDistinct_3 hi), div_self (valuePos_92 hu w).ne']
theorem SubringLamCondition.g0Impl (h : SubringLamCondition u m w) (hu : ∀ i, u i ≠ 0) :
    w (FourTermFunctionFields.germFilter (algebraMapMemV m u) 0) ≤ 1 ∧ (w (FourTermFunctionFields.germFilter (algebraMapMemV m u) 0) < 1 ↔ subringInProof_5 u m w) := by
  rw [h.germFilter, mIdentity_7, div_le_one₀ (valuePos_92 hu w), div_lt_one₀ (valuePos_92 hu w)]
  exact ⟨unfoldLeSupLe _ _ _, Iff.rfl⟩
theorem subfieldInProof_2.g0Impl (h : subfieldInProof_2 u w) (hu : ∀ i, u i ≠ 0) (m : Fin 4) : w (germFilter (algebraMapMemV m u) 0) = 1 :=
  le_antisymm ((h.subalgebraSubring m).g0Impl hu).1 (le_of_not_gt fun z => (((h.subalgebraSubring m).g0Impl hu).2.1 z).ne (h m))
theorem dualNumberDirEq_2 (m i j : Fin 4) : psImpl E (algebraMapMemV m u) (algebraMapMemV m θ) i j = psImpl E u θ (algebraMapMemV m id i) (algebraMapMemV m id j) := by
  rw [psImpl, psImpl, subringIdentityColIdentity, subringIdentityColIdentity, finCasesEq u m i, finCasesEq u m j, finCasesEq θ m i, finCasesEq θ m j]
theorem dualNumberDirEq (S : DualNumberInProof 2 K F D) (d : S.Dir) {i : Fin 4} (h : S.w d (u i) = maxCoordinateValuation (S.w d) u) : S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u :=
  maxIdentity_3.2 fun j => DualNumberInProof.notLtAbsurdLe S d (maxIdentity_3.1 h j)
theorem SubringLamCondition.up {S : DualNumberInProof 2 K F D} {d : S.Dir} (h : SubringLamCondition u m (S.w d)) : SubringLamCondition u m S.finsuppStrictBound := fun i hi => dualNumberDirEq S d (h i hi)
theorem subringInProof_5.totalDegreeIffEval {S : DualNumberInProof 2 K F D} (h : subringInProof_5 u m S.finsuppStrictBound) (d : S.Dir) : subringInProof_5 u m (S.w d) :=
  (unfoldLeSupLe _ _ _).lt_of_ne fun z => h.ne (dualNumberDirEq S d z)
theorem tendstoGtAtTop_10 (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} {Y : Γ} (hY : primrecSucc Y = 0) (h : ∀ d, S.w d g < Y) : S.finsuppStrictBound g < Y :=
  (aMemIntermediateField_2 S d hY (h d).le).lt_of_ne fun z => by
    have n : g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((aevalIdentity_5 S d (primrecSuccEqZero_3 S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, multiplicativeIff (by simpa) (by simpa), S.size, S.hPrimrecSuccEqZero] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem statement_eq_proof_type {f : F} {Y : Γ} (h : Y < w f) : w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem mapDivDivLeOneEq (hu : ∀ i, u i ≠ 0) (h : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j : Fin 4}
    (hj : w (u j) = maxCoordinateValuation w u) : v (u j) = maxCoordinateValuation v u := maxIdentity_3.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (valuationPos w (hu j))]; exact maxIdentity_3.1 hj i)
  rwa [map_div₀, div_le_one₀ (valuationPos v (hu j))] at this

variable (C u) in
structure SubfieldExplicitInequalities : Prop where
  ne : ∀ i, u i ≠ 0
  rtImpl : ∀ e i j, u i / u j ∈ matrixInProof_24 C e
  notBallCountable : ∀ e m, subringInProof_5 u m (W C e) → SubringLamCondition u m (W C e)
  mv : ∃ e : KillKillData C, MatrixAlgCondition u (C.S e.1)
namespace SubfieldExplicitInequalities
variable (h : SubfieldExplicitInequalities u C)
include h
theorem differentiableOnGtFderiv (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.cardBound (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem detNeAlgebraMap {x : C.V} (a : MatrixAlgCondition u (C.S x)) : subfieldInProof_2 u (C.S x).finsuppStrictBound := (subfieldSubring _ _).resolve_right fun ⟨m, b⟩ =>
  notPrimrecSuccMultiplicativeIff h.ne _ (fun d => h.notBallCountable ⟨x, d⟩ m (b.totalDegreeIffEval d) _ (mDistinct_3 (i := 1) (by decide))) a
theorem top {e e' : KillKillData C} (he : C.Edge e e') {i : Fin 4} (a : W C e (u i) = maxCoordinateValuation (W C e) u) :
    W C e' (u i) = maxCoordinateValuation (W C e') u := maxIdentity_3.2 fun j => (iffEdgeMapDiv C he (h.ne i) (h.rtImpl e j i)).1 (maxIdentity_3.1 a j)
theorem nMembership_6 {x : C.V} (nb : ¬ MatrixAlgCondition u (C.S x)) {d : (C.S x).Dir} (a : subringInProof_5 u m ((C.S x).w d)) : subringInProof_5 u m (C.S x).finsuppStrictBound :=
  (unfoldLeSupLe _ _ _).lt_of_ne fun z => a.ne (maxIdentityAlgebraMapEq h.ne _ nb z d)
theorem subringGt_10 (m : Fin 4) : SpaceMvPolynomialIsCoveringMapOnData C (fun x => MatrixAlgCondition u (C.S x)) fun e => subringInProof_5 u m (W C e) :=
  ⟨fun _ _ he a => (unfoldLeSupLe _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.nMembership_6 nb a).totalDegreeIffEval d', h.mv⟩
theorem subfieldGt_2 : SpaceMvPolynomialIsCoveringMapOnData C (fun x => MatrixAlgCondition u (C.S x)) fun e => subfieldInProof_2 u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => maxIdentityAlgebraMapEq h.ne _ nb (dualNumberDirEq _ d (a i)) d', h.mv⟩
theorem submoduleEqM {e : KillKillData C} {m' : Fin 4} (a : subringInProof_5 u m (W C e)) (b : subringInProof_5 u m' (W C e)) : m' = m :=
  by_contra fun z => b.ne (h.notBallCountable e m a m' z)
omit h in
theorem subfieldSubring_2 {x : C.V} (a : SubringLamCondition u m (C.S x).finsuppStrictBound) : subfieldInProof_2 u (C.S x).finsuppStrictBound ∨ subringInProof_5 u m (C.S x).finsuppStrictBound :=
  (subfieldSubring _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z) : k = m) ▸ b
theorem iteratedPreimage (f : Fin 4 → F) (g : F) {Y : Γ} (ContainsSpecialLinearPtsCondition : Y ≠ 0) (hY : primrecSucc Y = 0) (hT : ∀ e m, f m ∈ matrixInProof_24 C e ∧ g ∈ matrixInProof_24 C e)
    (hC : ∀ x m, subfieldInProof_2 u (C.S x).finsuppStrictBound → Y < (C.S x).finsuppStrictBound (f m) ∨ Y < (C.S x).finsuppStrictBound g → (C.S x).finsuppStrictBound (f m - g) < (C.S x).finsuppStrictBound g)
    (hS : ∀ e m, subringInProof_5 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e (f m)))
    (hU : ∀ e, subfieldInProof_2 u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e g)) :
    ((∀ e m, subringInProof_5 u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, SubringLamCondition u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (f m) ≤ Y) ∨
      ∀ e m, subringInProof_5 u m (W C e) → f m ≠ 0 ∧ primrecSucc (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p : KillKillData C → F, (∀ e m, subringInProof_5 u m (W C e) → p e = f m) ∧ ∀ e, subfieldInProof_2 u (W C e) → p e = g :=
    ⟨fun e => if a : ∃ m, subringInProof_5 u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.submoduleEqM a (Exists.choose_spec (⟨m, a⟩ : ∃ m, subringInProof_5 u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key : ∀ e : KillKillData C, subfieldInProof_2 u (C.S e.1).finsuppStrictBound → Y < (C.S e.1).finsuppStrictBound (p e) ∨ Y < (C.S e.1).finsuppStrictBound g →
      (C.S e.1).finsuppStrictBound (p e - g) < (C.S e.1).finsuppStrictBound g := fun e a b => by
    rcases subfieldSubring (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact statement_eq_proof_type (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (primrecSuccEqZero_4 C p ContainsSpecialLinearPtsCondition hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases subfieldSubring (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases subfieldSubring (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.subfieldGt_2.edge _ _ he c)).trans (p2 e c).symm, (p1 e' m ((h.subringGt_10 m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases subfieldSubring (C.S x).finsuppStrictBound u with c | ⟨m, c⟩
    · have k1Impl := key ⟨x, d⟩ c (Or.inl a)
      have k2Impl := (C.S x).finsuppStrictBound.map_eq_of_sub_lt k1Impl
      have := (C.S x).finsuppStrictBound.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq k2Impl))) k1Impl
      rwa [sub_sub_sub_cancel_right, ← k2Impl] at this
    · rw [p1 ⟨x, d'⟩ m (c.totalDegreeIffEval d'), ← p1 ⟨x, d⟩ m (c.totalDegreeIffEval d)]; exact statement_eq_proof_type a
  · rcases subfieldSubring (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.differentiableOnGtFderiv x
    have mvPolynomialInProof := aMemIntermediateField_2 _ d hY (a ⟨x, d⟩)
    rcases subfieldSubring_2 b with c | c
    · refine le_of_not_gt fun z => ?_
      have k1Impl := z.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact mvPolynomialInProof.not_gt (k1Impl.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr k1Impl))).symm)
    · exact p1 ⟨x, d⟩ m (c.totalDegreeIffEval d) ▸ mvPolynomialInProof
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end SubfieldExplicitInequalities

end Arithmetic.FourTermFunctionFields
