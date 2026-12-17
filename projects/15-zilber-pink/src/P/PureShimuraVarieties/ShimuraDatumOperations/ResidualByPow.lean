import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix
import P.PureShimuraVarieties.ShimuraDatumOperations.FwdE

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open Matrix Module MvPolynomial PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity evalDistinct)
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x y : MatrixMvPolynomialCondition D.n α} {x' y' : MatrixMvPolynomialCondition D'.n α}
theorem elimIdentity_16 (a) : degreeOfEqMinpoly e x x' (e a) = Sum.elim x x' a := by simp only [degreeOfEqMinpoly, Function.comp_apply, Equiv.symm_apply_apply]
theorem inlIdentity_8 (a) : degreeOfEqMinpoly e x x' (e (.inl a)) = x a := elimIdentity_16 _
theorem inrIdentity_3 (a) : degreeOfEqMinpoly e x x' (e (.inr a)) = x' a := elimIdentity_16 _
variable (e) in
theorem uIdentity_2 (u : MatrixMvPolynomialCondition E.n α) : ∃ x x', u = degreeOfEqMinpoly e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [inlIdentity_8, inrIdentity_3]⟩
theorem injectiveGt_5 : degreeOfEqMinpoly e x x' = degreeOfEqMinpoly e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [inlIdentity_8] using congrFun h (e (.inl a)),
    funext fun a => by simpa only [inrIdentity_3] using congrFun h (e (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem letIToAlgebraGt (f : α → β) : f ∘ degreeOfEqMinpoly e x x' = degreeOfEqMinpoly e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, inlIdentity_8, inrIdentity_3]
theorem pairPrimrecRelGt (P : α → Prop) : (∀ i, P (degreeOfEqMinpoly e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, inlIdentity_8, inrIdentity_3])
end
section
variable {R : Type} [CommRing R] {x y : MatrixMvPolynomialCondition D.n R} {x' y' : MatrixMvPolynomialCondition D'.n R} {A A' : FlipCondition D.n R} {B B' : FlipCondition D'.n R}
theorem submoduleLePow : degreeOfEqMinpoly e x x' - degreeOfEqMinpoly e y y' = degreeOfEqMinpoly e (x - y) (x' - y') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Pi.sub_apply, inlIdentity_8, inrIdentity_3]
theorem iffFunextIffAndCongr : degreeOfEqMinpoly e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((pairPrimrecRelGt (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem fromBlocksIdentity_6 (a b) : fromBlocksIdentity e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [fromBlocksIdentity, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem surjectiveMulVecEq : fromBlocksIdentity e A B *ᵥ degreeOfEqMinpoly e x x' = degreeOfEqMinpoly e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, inlIdentity_8, inrIdentity_3, fromBlocksIdentity_6, Fintype.sum_sum_type] <;> simp
theorem eIdentity_5 : fromBlocksIdentity e A B * fromBlocksIdentity e A' B' = fromBlocksIdentity e (A * A') (B * B') := by
  simp only [fromBlocksIdentity, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem matrixEqOne_26 : fromBlocksIdentity e (1 : FlipCondition D.n R) 1 = 1 := by rw [fromBlocksIdentity, fromBlocks_one, reindex_apply, submatrix_one_equiv]
theorem injectiveInProof_73 : fromBlocksIdentity e A B = fromBlocksIdentity e A' B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => let k := fromBlocks_inj.1 ((reindex e e).injective h); ⟨k.1, k.2.2.2⟩, fun h => by rw [h.1, h.2]⟩
theorem castIdentity_5 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (fromBlocksIdentity e A B).map f = fromBlocksIdentity e (A.map f) (B.map f) := by
  rw [fromBlocksIdentity, fromBlocksIdentity, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
end
theorem expSymIff_4 {N : ℕ} {A A' : FlipCondition D.n ℤ} {B B' : FlipCondition D'.n ℤ} : expSym N (fromBlocksIdentity e A B) (fromBlocksIdentity e A' B') ↔ expSym N A A' ∧ expSym N B B' := by
  rw [expSymIffCastRingHom, expSymIffCastRingHom, expSymIffCastRingHom, castIdentity_5 _ (map_zero _), castIdentity_5 _ (map_zero _), injectiveInProof_73]
theorem expSym_26 {N : ℕ} {A : FlipCondition D.n ℤ} {B : FlipCondition D'.n ℤ} (a : expSym N A 1) (b : expSym N B 1) : expSym N (fromBlocksIdentity e A B) 1 := by
  rw [← matrixEqOne_26 (e := e)]; exact expSymIff_4.2 ⟨a, b⟩
theorem expSym_48 {N : ℕ} {A B : FlipCondition D.n ℤ} (h : expSym N A B) (a : MatrixMvPolynomialCondition D.n ℤ) : expSym N (ad D.L ℤ (A *ᵥ a)) (ad D.L ℤ (B *ᵥ a)) :=
  expSymIffCastRingHom.2 (by
    rw [mapMatrixIdentity_8, mapMatrixIdentity_8]
    exact congrArg _ (funext fun i => ((RingHom.map_mulVec _ A a i).trans (by rw [expSymIffCastRingHom.1 h])).trans
      (RingHom.map_mulVec _ B a i).symm))
theorem surjectiveExactsGt (u : ℕ → FlipCondition D.n ℤ) (v : ℕ → FlipCondition D'.n ℤ) : mvPolynomialIsHomogeneous_2 (fun N => fromBlocksIdentity e (u N) (v N)) = fromBlocksIdentity e (mvPolynomialIsHomogeneous_2 u) (mvPolynomialIsHomogeneous_2 v) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [fromBlocksIdentity_6]
  refine (congrArg hat (funext fun N => fromBlocksIdentity_6 (e := e) (A := u N) (B := v N) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, map_zero hat, map_zero hat, rfl]

variable {x y : MatrixMvPolynomialCondition D.n ℝ} {x' y' : MatrixMvPolynomialCondition D'.n ℝ}
theorem arithmeticActionIdentity_36 {γ : memPts E.n} {a : memPts D.n} {b : memPts D'.n} (h : γ.1 = fromBlocksIdentity e a.1 b.1) :
    arithmeticAction γ (degreeOfEqMinpoly e x x') = degreeOfEqMinpoly e (arithmeticAction a x) (arithmeticAction b x') := by rw [arithmeticAction, h, castIdentity_5 _ Int.cast_zero, surjectiveMulVecEq]; rfl
theorem iffCastMulIdentity (h : SubgroupZModCondition_2 e) {a : MatrixMvPolynomialCondition D.n ℚ} {a' : MatrixMvPolynomialCondition D'.n ℚ} : HdImpl E (degreeOfEqMinpoly e x x') (degreeOfEqMinpoly e a a') ↔ HdImpl D x a ∧ HdImpl D' x' a' := by
  rw [HdImpl, show isAdicCompleteIdeal (degreeOfEqMinpoly e a a') = degreeOfEqMinpoly e (isAdicCompleteIdeal a) (isAdicCompleteIdeal a') from letIToAlgebraGt Rat.cast, h.1, surjectiveMulVecEq, iffFunextIffAndCongr]; rfl
theorem mulIdentity_345 {κ κ' : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ) :
    intermediateFieldIdentity e θ θ' (degreeOfEqMinpoly e x x') = fun p => θ x p.1 * θ' x' p.2 := funext fun p => by simp only [intermediateFieldIdentity, inlIdentity_8, inrIdentity_3]

theorem pm (lp : SubMembershipMemPtsCondition) : submonoidInProof_3 := fun D D' E e h T T' => by
  obtain ⟨l1, l2Impl, -⟩ := lp D D' E e h
  refine ⟨⟨fun σ z z' w => ∃ x y u x' y' u', T.SrcTgtCoreConditionToRData σ x y u ∧ T'.SrcTgtCoreConditionToRData σ x' y' u' ∧ z = degreeOfEqMinpoly e x x' ∧ z' = degreeOfEqMinpoly e y y' ∧
    ∀ N, 0 < N → expSym N (w N) (fromBlocksIdentity e (u N) (u' N)), ?_, fun z hz z' w => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨a1, a2, a3, a4Impl, ackBound_2⟩ := T.wf _ _ _ _ m
    obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := T'.wf _ _ _ _ m'
    refine ⟨(h.2.1 _ _).2 ⟨a1, b1Impl⟩, (h.2.1 _ _).2 ⟨a2, b2Impl⟩, expSym_2 (c 3 three_pos) (expSym_26 a3 b3Impl), fun N N' p d =>
      expSym_2 (c N (Nat.pos_of_dvd_of_pos d p)) (expSym_2 (expSymIff_4.2 ⟨a4Impl N N' p d, b4Impl N N' p d⟩) (isSymmInProof (expSym_4 d (c N' p)))),
      fun N p a => ?_⟩
    obtain ⟨a, a', rfl⟩ := uIdentity_2 e a
    refine ⟨expSym_2 (expSym_5 (c N p) expSym_3) (expSym_2 ?_ (isSymmInProof (expSym_5 (expSym_48 (c N p) _) (c N p)))), fun k i => ?_⟩
    · rw [surjectiveMulVecEq, h.1, h.1, eIdentity_5, eIdentity_5]; exact expSymIff_4.2 ⟨(ackBound_2 N p a).1, (pointSubmoduleLePow N p a').1⟩
    · rw [show zeroLocusGt (degreeOfEqMinpoly e a a') = degreeOfEqMinpoly e (zeroLocusGt a) (zeroLocusGt a') from letIToAlgebraGt Int.cast] at k
      have k' := fun z s z' s' => (iffCastMulIdentity h).1 (k (degreeOfEqMinpoly e z z') ((h.2.1 _ _).2 ⟨s, s'⟩))
      have : ∀ i, (N : ℤ) ∣ (fromBlocksIdentity e (u N) (u' N) *ᵥ degreeOfEqMinpoly e a a' - degreeOfEqMinpoly e a a') i := by
        rw [surjectiveMulVecEq, submoduleLePow]
        exact (pairPrimrecRelGt _).2 ⟨(ackBound_2 N p a).2 fun z s => (k' z s x' b1Impl).1, (pointSubmoduleLePow N p a').2 fun z s => (k' x a1 z s).2⟩
      have := dvd_add (subDivisibility (c N p) (degreeOfEqMinpoly e a a') i) (this i)
      rwa [← Pi.add_apply, sub_add_sub_cancel] at this
  · obtain ⟨x, x', rfl⟩ := uIdentity_2 e z
    obtain ⟨s, s'⟩ := (h.2.1 _ _).1 hz
    constructor
    · rintro ⟨_, y, u, _, y', u', m, m', q, rfl, c⟩
      obtain ⟨rfl, rfl⟩ := injectiveGt_5.1 q
      obtain ⟨a, a1, rfl, a2⟩ := (T.one _ s _ _).1 m
      obtain ⟨b, b1Impl, rfl, b2Impl⟩ := (T'.one _ s' _ _).1 m'
      obtain ⟨γ, g⟩ := l2Impl a b
      exact ⟨γ, (l1 3 γ dvd_rfl).2 ⟨a, a1, b, b1Impl, g⟩, (arithmeticActionIdentity_36 g).symm, fun N p =>
        expSym_2 (c N p) (by rw [g]; exact expSymIff_4.2 ⟨a2 N p, b2Impl N p⟩)⟩
    · rintro ⟨γ, g, rfl, c⟩
      obtain ⟨a, a1, b, b1Impl, g⟩ := (l1 3 γ dvd_rfl).1 g
      rw [g] at c
      exact ⟨x, _, fun _ => a.1, x', _, fun _ => b.1, (T.one _ s _ _).2 ⟨a, a1, rfl, fun _ _ => expSym_3⟩,
        (T'.one _ s' _ _).2 ⟨b, b1Impl, rfl, fun _ _ => expSym_3⟩, rfl, arithmeticActionIdentity_36 g, c⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨v, a, a'⟩ := T.inv _ _ _ _ m
    obtain ⟨v', b, b'⟩ := T'.inv _ _ _ _ m'
    exact ⟨fun N => fromBlocksIdentity e (v N) (v' N), ⟨y, x, v, y', x', v', a, b, rfl, rfl, fun _ _ => expSym_3⟩, fun N p =>
      expSym_2 (expSym_5 expSym_3 (c N p)) (by rw [eIdentity_5]; exact expSym_26 (a' N p) (b' N p))⟩
  · rintro σ σ' _ _ _ w w' ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ ⟨_, z, v, _, z', v', k, k', q, rfl, c'⟩
    obtain ⟨rfl, rfl⟩ := injectiveGt_5.1 q
    exact ⟨x, z, _, x', z', _, T.mul _ _ _ _ _ _ _ m k, T'.mul _ _ _ _ _ _ _ m' k', rfl, rfl, fun N p => by
      rw [← eIdentity_5]; exact expSym_5 (c' N p) (c N p)⟩
  · rintro M σ _ _ w p d ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ z hz
    obtain ⟨z, z', rfl⟩ := uIdentity_2 e z
    obtain ⟨t, v, a, a'⟩ := T.tot M _ _ _ _ p d m z ((h.2.1 _ _).1 hz).1
    obtain ⟨t', v', b, b'⟩ := T'.tot M _ _ _ _ p d m' z' ((h.2.1 _ _).1 hz).2
    exact ⟨_, fun N => fromBlocksIdentity e (v N) (v' N), ⟨z, t, v, z', t', v', a, b, rfl, rfl, fun _ _ => expSym_3⟩,
      expSym_2 (expSymIff_4.2 ⟨a', b'⟩) (isSymmInProof (c M p))⟩

theorem injectiveGtExpSym {T : ExpSymYData D} {T' : ExpSymYData D'} {P : ExpSymYData E} (i : ExpSymCondition e T T' P) {σ u v w} {N : ℕ} (p : 0 < N)
    (c : expSym N (w N) (fromBlocksIdentity e (u N) (v N))) (h : P.CoreConditionGeneralPosition σ w N (degreeOfEqMinpoly e x x') (degreeOfEqMinpoly e y y')) : T.CoreConditionGeneralPosition σ u N x y ∧ T'.CoreConditionGeneralPosition σ v N x' y' := by
  obtain ⟨w', m, c'⟩ := h
  obtain ⟨_, _, u', _, _, v', a, b, q, q', k⟩ := (i _ _ _ _).1 m
  obtain ⟨rfl, rfl⟩ := injectiveGt_5.1 q
  obtain ⟨rfl, rfl⟩ := injectiveGt_5.1 q'
  have := expSymIff_4.1 (expSym_2 (isSymmInProof (k N p)) (expSym_2 c' c))
  exact ⟨⟨u', a, this.1⟩, v', b, this.2⟩
theorem totImpMem (m0 : modelInProof_2) {T : ExpSymYData D} {σ u} {M : ℕ} (m : T.SrcTgtCoreConditionToRData σ x y u) (p : 0 < M) (d : 3 ∣ M) :
    ∀ z' ∈ D.X, ∃ z, T.CoreConditionGeneralPosition σ u M z z' := fun z' s =>
  let ⟨_, _, a, b⟩ := (m0 D T σ x y u m).1
  (T.tot M _ _ _ _ p d a z' s).imp fun z => (b M p z z').2
theorem residualByPow {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (B : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ a b : κ → ℂ, IdealIndRenameBindData (fun i => σ (a i)) (B *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  have q := h.eval₂ (C.comp σ.toRingHom) (fun i => ∑ j, C (B i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at q
  refine ⟨_, q, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e1 : (eval b).comp (C.comp σ.toRingHom) = σ.toRingHom := RingHom.ext fun _ => eval_C _
  have e2 : (fun i => eval b (∑ j, C (B i j) * MvPolynomial.X j)) = fun i => s * (σ.toRingHom ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e1, e2, SiegelModularVarieties.colIdentityMemValuationSubring.aevalIdentity_33 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← eval₂_comp]
  exact σ.map_eq_zero_iff.symm
theorem closedEvalDistinct_2 {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {R : A → A → Prop} {σ : ℂ ≃+* ℂ} (B : Matrix κ κ ℂ)
    (h : ∀ x x', R x x' → x ∈ X ∧ x' ∈ X ∧ IdealIndRenameBindData (fun i => σ (θ x i)) (B *ᵥ θ x')) (o : ∀ x' ∈ X, ∃ x, R x x')
    (w : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) W) : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) (evalDistinct R W) := by
  obtain ⟨S, a, rfl⟩ := w
  refine ⟨{g ∈ isHomogeneousIdentity θ | ∃ f ∈ S, ∀ x x', R x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left, Set.ext fun x' =>
    ⟨fun ⟨x, b, r⟩ => ⟨(h _ _ r).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩, fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := o x' b.1
  refine ⟨x, ⟨(h _ _ r).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := residualByPow σ B h1
  exact (e _ _ (h _ _ r).2.2).2 (b.2 (fun z => eval (θ z) Q) ⟨⟨k, Q, q, fun _ => trivial, rfl⟩, _, c,
    fun _ _ r => e _ _ (h _ _ r).2.2⟩)
theorem neIffMulNeZeroIff {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : ℂ ≃+* ℂ} {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {a a' : κ → ℂ}
    {b b' : κ' → ℂ} (h : IdealIndRenameBindData (fun i => σ (a i)) (A *ᵥ a')) (h' : IdealIndRenameBindData (fun i => σ (b i)) (B *ᵥ b')) :
    IdealIndRenameBindData (fun p : κ × κ' => σ (a p.1 * b p.2)) ((of fun p q => A p.1 q.1 * B p.2 q.2) *ᵥ fun q : κ × κ' => a' q.1 * b' q.2) := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨t, t0, e'⟩ := h'
  refine ⟨s * t, mul_ne_zero s0 t0, funext fun p => .trans (b := (A *ᵥ a') p.1 * (B *ᵥ b') p.2) ?_ ?_⟩
  · simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [e, e', Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem evalIdentity_12 (pd : divisorsImageImage) (pm : submonoidInProof_3) (baseEvalGt : BaseClosedCondition) (m0 : modelInProof_2) : submoduleInProof_14 := fun D D' C C' => by
  obtain ⟨E, e, h⟩ := pd D D'
  obtain ⟨P, i⟩ := pm D D' E e h (linExpSym C) (linExpSym C')
  refine ⟨E, e, P, h, i, fun M σ z z' w p d m W => ?_⟩
  have k := baseEvalGt D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨x, y, u, x', y', v, a, b, -, -, c⟩ := (i _ _ _ _).1 m
  obtain ⟨A, -, a'⟩ := C.lin M σ x y u p d a
  obtain ⟨B, -, b'⟩ := C'.lin M σ x' y' v p d b
  rw [k, k]
  refine closedEvalDistinct_2 (σ := σ) (of fun p q => A p.1 q.1 * B p.2 q.2) (fun s t r =>
    ⟨(P.wf _ _ _ _ r.choose_spec.1).1, (P.wf _ _ _ _ r.choose_spec.1).2.1, ?_⟩) (totImpMem m0 m p d)
  obtain ⟨s, s', rfl⟩ := uIdentity_2 e s
  obtain ⟨t, t', rfl⟩ := uIdentity_2 e t
  obtain ⟨⟨u', r1, r2⟩, v', addBound, zMod_4⟩ := injectiveGtExpSym i p (c M p) r
  rw [mulIdentity_345, mulIdentity_345]
  exact neIffMulNeZeroIff ((a' s (C.wf _ _ _ _ r1).1).2 t u' r1 r2) ((b' s' (C'.wf _ _ _ _ addBound).1).2 t' v' addBound zMod_4)

end PureShimura.AdelicGaloisAction.ShimuraDatumOperations
