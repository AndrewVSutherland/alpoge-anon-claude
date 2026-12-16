import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.CongruenceSpans.DifferentialRatFunc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.LtAckRightAckMonoRightTheory
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof Matrix MvPolynomial AckLeAckLtAckRightTheory K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero)
open K.P (rBound_3 starIdentity)
open scoped Classical
variable {R R' : ℕ} {κ κ' ρ ρ' Φ Φ' : Type}

def ValuationSubmonoidCondition (ι : Φ → ρ → κ) (w : κ → ℂ) (p : ρ → ℂ) : Prop := ∀ f k l, w (ι f k) * p l = w (ι f l) * p k
theorem impAevalIff {α β : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] {a : α} {b : β} (h : SubmoduleMatrixCondition ℂ R a b) (l : R ≤ R') : SubmoduleMatrixCondition ℂ R' a b :=
  fun j => (h j).imp fun _ h => ⟨matrixInProof_46 h.1 l, h.2⟩

theorem aevalLeT {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem exactsInProof_3 {α : Type} [LstSubgroupCondition ℂ α] [Fintype κ] {a : α} {w : κ → ℂ} (h : SubmoduleMatrixCondition ℂ R a w) (i : κ) : SubmoduleMatrixCondition ℂ R a (w i) := fun _ => h (i, ())
theorem exactsGt {α : Type} [LstSubgroupCondition ℂ α] [Fintype κ] {a : α} {u v : κ → ℂ} (h : ∀ i, SubmoduleMatrixCondition ℂ R a (u i)) (h' : ∀ i, SubmoduleMatrixCondition ℂ R a (v i)) :
    SubmoduleMatrixCondition ℂ R a fun i => (u i, v i) := by
  rintro ⟨i, _ | _⟩
  exacts [h i (), h' i ()]

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem algebraMapMemEval [Fintype κ] [Fintype κ'] {F : ℕ → ℕ} (r1 : SubringMatrixCondition_5 F) (b : ContainsSpecialLinearImpl R) (l : A 1 R ≤ R') {n k : ℕ} (n1 : Fintype.card κ ≤ R)
    (n2Impl : Fintype.card κ' ≤ R) (toNNRealSubmodule : n ≤ R) (powBoundInProof_3 : k ≤ R) {P : MvPolynomial κ ℂ} {P' : MvPolynomial κ' ℂ} (p : matrixInProof_9 R P) (p' : matrixInProof_9 R P')
    {w : κ → ℂ} {w' : κ' → ℂ} {δ c : ℂ} (h : SubmoduleMatrixCondition ℂ R' w w') (h' : SubmoduleMatrixCondition ℂ R' w δ) (i : κ) (j : κ') (z : eval w' P' * w i ^ (k * (n + 1)) ≠ 0)
    (e : c * (eval w' P' * w i ^ (k * (n + 1))) = δ * eval w P * w' j) : SubmoduleMatrixCondition ℂ (F R') w c := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n1⟩
  have : mulIdentity (cardGt b) (Fintype.card κ') 0 := ⟨n2Impl⟩
  have : mulIdentity (cardGt b) n 0 := ⟨toNNRealSubmodule⟩
  have : mulIdentity (cardGt b) k 0 := ⟨powBoundInProof_3⟩
  have := valuationSubringInProof.aevalEqEval (s := cardGt b) p
  have := valuationSubringInProof.aevalEqEval (s := cardGt b) p'
  have q : addSubmonoidInProof ℂ ((cardGt b).mvPolynomialInProof_3 50) fun a : ((κ → ℂ) × (κ' → ℂ) × ℂ) × ℂ => a.2 * (eval a.1.2.1 P' * a.1.1 i ^ (k * (n + 1))) -
      a.1.2.2 * eval a.1.1 P * a.1.2.1 j := natDegreeNeEval_2 (cardGt b) 50
  exact r1 _ ((κ' → ℂ) × ℂ) _ (le_trans b ((rBound_3 1 R).trans l)) ((containsSpecialLinearIntermediate b _).trans l) ((containsSpecialLinearIntermediate b _).trans l) w (w', δ) c (Sum.rec h h')
    (polynomialNotForall (K.P.mono q ((cardGtMvPolynomial b 50).trans l)) (sub_eq_zero.2 e) ⟨c + 1, by simpa only [← e, add_mul, one_mul, add_sub_cancel_left] using z⟩)

section
variable [Fintype κ] [Fintype κ'] [Fintype ρ] [Fintype ρ'] {G : (ρ → ℂ) × (ρ' → ℂ) → Prop} {Y : (κ' → ℂ) → Prop} {ι' : Φ' → ρ' → κ'}
  {l : κ'} {w' : κ' → ℂ} (b : ContainsSpecialLinearImpl R) (n2Impl : Fintype.card κ' ≤ R) (toNNRealSubmodule : Fintype.card ρ ≤ R) (powBoundInProof_3 : Fintype.card ρ' ≤ R) (g : ElimCardValuationSubringCondition R G) (y : ElimCardValuationSubringCondition R Y)
include b n2Impl toNNRealSubmodule powBoundInProof_3 g y

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem centerInvariant (n1 : Fintype.card κ ≤ R) {ι : Φ → ρ → κ} {w : κ → ℂ} (h : Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ ValuationSubmonoidCondition ι w p.1 ∧ ValuationSubmonoidCondition ι' w' p.2)
    (c : {w' | Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ ValuationSubmonoidCondition ι w p.1 ∧ ValuationSubmonoidCondition ι' w' p.2}.Countable) : SubmoduleMatrixCondition ℂ (A 3 R) w w' := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n1⟩
  have : mulIdentity (cardGt b) (Fintype.card κ') 0 := ⟨n2Impl⟩
  have : mulIdentity (cardGt b) (Fintype.card ρ) 0 := ⟨toNNRealSubmodule⟩
  have : mulIdentity (cardGt b) (Fintype.card ρ') 0 := ⟨powBoundInProof_3⟩
  have := (logDet.subringLinearMap (s := cardGt b) g).comp
  have := (logDet.subringLinearMap (s := cardGt b) y).comp
  have d : ElimCardValuationSubringCondition (A 1 R) fun q : (κ → ℂ) × (κ' → ℂ) => Y q.2 ∧ q.2 l = 1 ∧ ∃ p, G p ∧ ValuationSubmonoidCondition ι q.1 p.1 ∧ ValuationSubmonoidCondition ι' q.2 p.2 := by
    unfold ValuationSubmonoidCondition
    exact addSubmonoidImp b
  exact ((ForAllDataInProof.intermediateFieldInProof_10 _ _ (A 1 R) (le_trans b (rBound_3 1 R)) (containsSpecialLinearIntermediate b _) (containsSpecialLinearIntermediate b _) _ d () w w' h).2 c).1

theorem key0Impl {θ : ρ' → ℂ} (g0Impl : ∃ p, G (p, θ)) (g1 : ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • θ) (h : Y w' ∧ w' l = 1 ∧ ValuationSubmonoidCondition ι' w' θ)
    (u : ∀ w (s : ℂ), s ≠ 0 → Y w → w l = 1 → ValuationSubmonoidCondition ι' w (s • θ) → w = w') : MvPolynomialMatrixCondition ℂ (A 4 R) w' := by
  have : mulIdentity (cardGt b) (Fintype.card κ') 0 := ⟨n2Impl⟩
  obtain ⟨p, g0Impl⟩ := g0Impl
  refine ForAllDataInProof.algebraicIndependentAlgebraic_2.1 (Empty → ℂ) _ (A 3 R) (le_trans b (rBound_3 3 R)) ((containsSpecialLinearIntermediate b _).trans (aevalLeT (by omega) R))
    ((containsSpecialLinearIntermediate b _).trans (aevalLeT (by omega) R)) 0 w' (fun j => j.1.elim) (centerInvariant b n2Impl toNNRealSubmodule powBoundInProof_3 g y (ι' := ι') (l := l) (Φ := Empty)
      (ι := fun f _ => f) (by simp) ⟨h.1, h.2.1, _, g0Impl, fun f => f.elim, h.2.2⟩ ((Set.countable_singleton w').mono ?_))
  rintro w ⟨a, a', p, k, -, r⟩
  obtain ⟨s, s0, e⟩ := g1 p k
  exact u w s s0 a a' (e ▸ r)
end

section
variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {f : T.R}
theorem modelInProof_7 (h : modelInProof_2 m R) (l : R ≤ R') : modelInProof_2 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, P.eqvAddSubmonoid h.2.2.2.2.2 l⟩
theorem modelImp (h : ModelElimCondition m R) (l : R ≤ R') : ModelElimCondition m R' := ⟨modelInProof_7 h.1 l, fun I => (h.2 I).imp fun _ k => ⟨matrixInProof_46 k.1 l, k.2⟩⟩
theorem impImpLeft (h : SubringMonoCondition m R f) (l : R ≤ R') : SubringMonoCondition m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨matrixInProof_46 k.1 l, k.2⟩, h.2.2.2⟩
theorem mvPolynomialGerm (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.algebraicNumbersIdentity g⁻¹ f, inv_smul_smul]
theorem mulIdentity_1378 (m : T.AlgebraicNumbersMatrixIntermediate) (t : ℂˣ) (x : T.X) (i : m.κ) : inlEqPow m (t • x) i = t * inlEqPow m x i := (m.z1Impl i t x).trans (by rw [pow_one, inlEqPow])
theorem integrableGtNorm (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) : ∃ I, inlEqPow m x (I 0) ≠ 0 ∧ T.ev x (m.J I) ≠ 0 :=
  (m.imm x).imp fun _ h => mul_ne_zero_iff.1 ((map_mul (T.ev x) _ _).symm.trans_ne h.1)
theorem idealEqLog {x : T.X} {l : m.κ} (h : inlEqPow m x l ≠ 0) : inlEqPow m ((Units.mk0 _ h)⁻¹ • x) = fun i => inlEqPow m x i / inlEqPow m x l :=
  funext fun i => by rw [mulIdentity_1378, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
theorem qEqP {x : T.X} {l : m.κ} (t : ℂˣ) (h : inlEqPow m x l = 1) : inlEqPow m x = fun i => inlEqPow m (t • x) i / inlEqPow m (t • x) l :=
  funext fun i => by rw [mulIdentity_1378, mulIdentity_1378, h, mul_div_mul_left _ _ t.ne_zero, div_one]
theorem aevalIdentityEqMvPolynomial (h : submoduleAddSubmonoid m R f) : ∃ P : MvPolynomial m.κ ℂ, matrixInProof_9 R P ∧ ∀ x, T.ev x f = eval (inlEqPow m x) P := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨map (algebraMap AlgebraicNumbersImpl ℂ) P, ⟨le_trans (Finset.sup_mono (support_map_subset _ P)) p.1, fun μ => ?_⟩, fun x => ?_⟩
  · rw [coeff_map]; exact K.P.algebraMapIff_2 _ (p.2 μ)
  · rw [eval_map, ← aeval_def]; exact comp_aeval_apply _ _ P
theorem fixedFieldMemIcc {x x' : T.X} (h : inlEqPow m x' = inlEqPow m x) : ∃ γ : T.G, x' = γ • x :=
  (m.sep m.Γ m.op.1 le_rfl x x' fun f k => Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x') (T.ev x))
    (by rintro _ ⟨i, rfl⟩; exact congrFun h i) ((m.full f).1 k)).imp fun _ h => h.2

theorem inrGt_3 {θ : T.X → ρ → ℂ} {a : ℕ} (e : m.κ ≃ (Fin (a + 1) → ρ)) (h : ∀ x, ∃ s : ℂ, ∀ i, inlEqPow m x i = s * ∏ j, θ x (e i j)) :
    ∃ ι : (Fin a → ρ) → ρ → m.κ, (∀ x, ValuationSubmonoidCondition ι (inlEqPow m x) (θ x)) ∧
      ∀ x x' (s : ℂ), s ≠ 0 → ValuationSubmonoidCondition ι (inlEqPow m x) (s • θ x') → ∃ t : ℂˣ, inlEqPow m (t • x) = inlEqPow m x' := by
  choose s h using h
  refine ⟨fun f k => e.symm (Fin.cons k f), fun x f k l => ?_, fun x x' c c0 r => ?_⟩
  · simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨I, i0, -⟩ := integrableGtNorm m x
  obtain ⟨I', i1Impl, -⟩ := integrableGtNorm m x'
  simp only [h x, Fin.prod_univ_succ, mul_ne_zero_iff] at i0
  obtain ⟨s0, t0, p0⟩ := i0
  have k : ∀ k, θ x' k = θ x' (e (I 0) 0) / θ x (e (I 0) 0) * θ x k := fun k => by
    have := r (fun j => e (I 0) j.succ) k (e (I 0) 0)
    simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff t0]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 p0) c0) (by linear_combination -this)
  generalize θ x' (e (I 0) 0) / θ x (e (I 0) 0) = μ at k
  have q : ∀ i, inlEqPow m x' i = s x' * μ ^ (a + 1) / s x * inlEqPow m x i := fun i => by
    simp only [h, k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  exact ⟨.mk0 _ (left_ne_zero_of_mul (q _ ▸ i1Impl)), funext fun i => (mulIdentity_1378 ..).trans (q i).symm⟩

variable {F : ℕ → ℕ} (g : submoduleCompletion F)
include g
theorem relIntermediateField (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (aevalLeT h x).trans (g.le x)
theorem rangeIdentity_2 (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ casesZero F R := Function.monotone_iterate_of_id_le (relIntermediateField g 0) h R

theorem evalIff (r1 : SubringMatrixCondition_5 F) (de : SubmoduleAnalyticOnNhdCondition F) (can : T.EvalIsCompactCondition) (h : ModelElimCondition m R) (h' : ModelElimCondition m' R) {ξ : T.X} (ge : GeneralPositionImpl ξ) (γ : T.G)
    (rtImpl : ∀ l, inlEqPow m' (γ • ξ) l ≠ 0 → SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) fun i => inlEqPow m' (γ • ξ) i / inlEqPow m' (γ • ξ) l) (j : m'.κ) :
    SubmoduleMatrixCondition ℂ (F (F (F R))) (inlEqPow m ξ) (inlEqPow m' (γ • ξ) j) := by
  have b := h.1.1
  obtain ⟨I, i0, j0Impl⟩ := integrableGtNorm m ξ
  obtain ⟨I', i1Impl, j1Impl⟩ := integrableGtNorm m' (γ • ξ)
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f :=
    ⟨IsFractionRing.lift (g := (T.ev ξ : T.R →+* ℂ)) ge, IsFractionRing.lift_algebraMap _⟩
  have matrixInProof_30 : ∀ f, T.ext (T.ρ γ⁻¹).toRingEquiv (T.ι f) = T.ι (T.ρ γ⁻¹ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  choose t ht using fun b : Fin T.n => (T.rangeIff _).2 ⟨1, _, _, m.z1Impl (I b.succ), m.z1Impl (I 0), rfl⟩
  choose t' ht' using fun b : Fin T.n => (T.rangeIff _).2 ⟨1, _, _, m'.z1Impl (I' b.succ), m'.z1Impl (I' 0), rfl⟩
  choose u hu using fun b : Fin T.n => show T.ι (T.ρ γ⁻¹ _) / T.ι (T.ρ γ⁻¹ _) ∈ T.φ.range from
    (T.rangeIff _).2 ⟨1, _, _, (can γ⁻¹).2.1 _ _ (m'.z1Impl (I' b.succ)), (can γ⁻¹).2.1 _ _ (m'.z1Impl (I' 0)), rfl⟩
  have e1 : T.ev ξ (m.J I) = inlEqPow m ξ (I 0) ^ (T.k * (T.n + 1)) * e (T.integralIdentity t) := by
    rw [← he, m.jac I t ht, map_mul, map_pow, he, inlEqPow]
  have e2 : T.ev (γ • ξ) (m'.J I') = inlEqPow m' (γ • ξ) (I' 0) ^ (T.k * (T.n + 1)) * e (T.integralIdentity u) := by
    rw [← mvPolynomialGerm, ← he, ← matrixInProof_30, m'.jac I' t' ht', (can γ⁻¹).2.2 t' u fun b => by rw [hu, ht', map_div₀, matrixInProof_30, matrixInProof_30], map_mul, map_pow, matrixInProof_30,
      map_mul, map_pow, he, mvPolynomialGerm, inlEqPow]
  obtain ⟨P, p1, p2⟩ := aevalIdentityEqMvPolynomial (h.2 I)
  obtain ⟨P', q1Impl, q2Impl⟩ := aevalIdentityEqMvPolynomial (h'.2 I')
  have e3Impl := (q2Impl _).symm.trans (IntegralExpansions.P.matrixInProof_181 I' (Units.mk0 _ i1Impl)⁻¹ (γ • ξ))
  rw [idealEqLog i1Impl, Units.val_inv_eq_inv_val, Units.val_mk0] at e3Impl
  have l1 : R ≤ F R := relIntermediateField g 0 R
  have l2Impl : F R ≤ F (F R) := relIntermediateField g 0 _
  have d := de T m (F R) (modelInProof_7 h.1 l1) ξ e t u ge he (exactsGt
    (fun b' => impAevalIff (rangeIffLeTrans b h.1.2.1 (matrixMvPolynomial_2 (starIdentity b) (I b'.succ)) (matrixMvPolynomial_2 (starIdentity b) (I 0))
      (by rwa [eval_X]) (by rw [eval_X, eval_X, ht, map_div₀, he, he]; exact div_mul_cancel₀ _ i0)) (relIntermediateField g 1 R))
    fun b' => by rw [hu, map_div₀, he, he, mvPolynomialGerm, mvPolynomialGerm]; exact exactsInProof_3 (impAevalIff (rtImpl _ i1Impl) l1) (I' b'.succ))
  have v0 : e (T.integralIdentity t) ≠ 0 := right_ne_zero_of_mul (e1 ▸ j0Impl)
  refine algebraMapMemEval r1 b ((relIntermediateField g 1 R).trans l2Impl) h.1.2.1 h'.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 p1 q1Impl (impAevalIff (rtImpl _ i1Impl) (l1.trans l2Impl)) d (I 0) j
    (mul_ne_zero (e3Impl.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero i1Impl)) j1Impl)) (pow_ne_zero _ i0)) ?_
  simp only [e3Impl, ← p2, e1, e2, map_div₀, pow_succ _ (T.k * _), inv_pow]
  field_simp
end

section
variable {D D' D'' : Dt} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D''.n) (Fin D'.n) ℚ}
theorem mulIdentity_6 (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (β * α) y = algebraicIndependentEqZero β (algebraicIndependentEqZero α y) := by
  rw [algebraicIndependentEqZero, algebraicIndependentEqZero, algebraicIndependentEqZero, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem adjoinIff (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (D' := D) 1 y = y := by simp [algebraicIndependentEqZero]
theorem mulEqAntidiagonal (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun x => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y k => Set.mem_of_eq_of_mem (mulIdentity_6 y) (h'.2 _ (h.2 y k))⟩
theorem aevalEquivEqMinpoly (h : D.Hom D' α) : submoduleInProof_31 D D' α 0 := by
  refine ⟨h.1, ⟨by ext i j; simp [ad, Matrix.mul_apply], le_bot_iff.1 (Submodule.span_le.2 ?_)⟩, fun y k => Set.mem_of_eq_of_mem (add_zero _) (h.2 y k)⟩
  rintro _ ⟨x, -, y, h, rfl⟩
  have k : ∀ x, ∀ z ∈ (⊥ : CoeffConstantZeroCondition D'.n), ad D'.L ℚ x *ᵥ z ∈ (⊥ : CoeffConstantZeroCondition D'.n) := fun x z u => by
    rw [(Submodule.mem_bot ℚ).1 u, mulVec_zero]; exact zero_mem _
  exact k x y ((show D'.subDep 0 ≤ ⊥ from sInf_le ⟨fun x _ => k x, zero_mem _⟩) h)
theorem gEqInl {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) {d : ℕ} (h : DenEqvCondition D D' d α) {y : MatrixMvPolynomialCondition D'.n ℝ} (k : y ∈ D'.X) : ∃ x, algebraicIndependentEqZero α (o.pr x) = y := by
  obtain ⟨-, -, β, b1Impl, -, b2Impl, -⟩ := h
  obtain ⟨x, e⟩ := o.im.1.ge (b1Impl.2 y k)
  exact ⟨x, by rw [e]; exact (mulIdentity_6 y).symm.trans (b2Impl ▸ adjoinIff y)⟩
theorem dEq {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
end

abbrev D0Impl : Dt := ⟨0, ⟨0, (·.elim0), (·.elim0)⟩, 0, Subsingleton.elim _ _, (congrArg PosDef (Matrix.ext (·.elim0))).mp PosDef.one⟩
theorem zeroLe_5 (b : ContainsSpecialLinearImpl R) : mvPowerSeries_3 D0Impl R := ⟨b, ⟨Nat.zero_le _, (·.elim0)⟩, (·.1.elim0)⟩

variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
theorem mvPolynomialEqAeval (N : ExplicitInequalitiesImpl F S) {D : Dt} {M : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} (s : mvPowerSeries_3 D R) (l : subringInProof M R) (c : D.FiniteDimensionalStarCondition y) (a : MvPolynomialMatrixCondition ℝ R y) :
    ∃ G : (Fin ((S.C D0Impl).r M) → ℂ) × (Fin ((S.C D).r M) → ℂ) → Prop, ElimCardValuationSubringCondition (F R) G ∧ (∃ p, G (p, (S.C D).θ M y)) ∧
      ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • (S.C D).θ M y := by
  have e : ∀ u : MatrixMvPolynomialCondition D0Impl.n ℝ, matrixInProof_4 (0 : Matrix (Fin D.n) (Fin D0Impl.n) ℚ) *ᵥ u + y = y := fun u => by simp [matrixInProof_4]
  refine ⟨_, N.grImpl D0Impl D 0 y M M R (zeroLe_5 s.1) s l l (fun _ j => j.elim0) a ⟨fun _ => Matrix.ext fun _ j => j.elim0,
    ⟨Matrix.ext fun _ j => j.elim0, c.2⟩, fun u _ => Set.mem_of_eq_of_mem (e u) c.1⟩,
    ⟨_, _, mem_connectedComponentIn D0Impl.mem, 1, 1, one_ne_zero, one_ne_zero, by simp only [e, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨u, -, -, s, -, s0, rfl⟩
  exact ⟨s, s0, by simp only [e]⟩

theorem containsSpecialLinearLeTrans_3 (g : submoduleCompletion F) (N : ExplicitInequalitiesImpl F S) : SubringCondition_13 (casesZero F) S := fun D M R y s l c a i j => by
  have b : ContainsSpecialLinearImpl (F R) := le_trans s.1 (relIntermediateField g 0 R)
  obtain z | z := eq_or_ne ((S.C D).θ M y j) 0
  · rw [z, div_zero]; exact subringCard ((starIdentity b).trans (rangeIdentity_2 g 1))
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := mvPolynomialEqAeval N s l c a
  have n := (Fintype.card_fin _).trans_le (N.nm D M R s l).r
  refine subringMono (key0Impl b n ((Fintype.card_fin _).trans_le (N.nm D0Impl M R (zeroLe_5 s.1) l).r) n g1 (Y := fun _ => True) (fun _ _ _ _ _ => id)
    (ι' := fun (_ : Unit) k => k) (l := j) (w' := fun i => (S.C D).θ M y i / (S.C D).θ M y j) g2 continuousLinearMapInProof
    ⟨trivial, div_self z, fun _ k l => by ring⟩ (fun w t t0 _ w1Impl r => funext fun k => ?_) (i, ())) ((relIntermediateField g 4 _).trans (rangeIdentity_2 g 2))
  have := r () k j
  simp only [w1Impl, Pi.smul_apply, smul_eq_mul] at this
  exact eq_div_of_mul_eq z (mul_left_cancel₀ t0 (by linear_combination this))

theorem mulIdentity_8 (g : submoduleCompletion F) (N : ExplicitInequalitiesImpl F S) (r1 : SubringMatrixCondition_5 F) (no : CardAlgebraicIndependentCondition F) (en : GeneralPositionMatrixCondition F) (de : SubmoduleAnalyticOnNhdCondition F) : SubsemiringDepMatrixCondition_3 (casesZero F) S := by
  intro R T D D' o α M m h
  obtain ⟨-, s', lv, ms, d, hk⟩ := h.sz
  obtain ⟨a, e, v, -⟩ := h.is.aevalIdentity_18
  obtain ⟨ι, v1, v2⟩ := inrGt_3 (θ := fun x => (S.C D').θ M (algebraicIndependentEqZero α (o.pr x))) e v
  have l1 : R ≤ F R := relIntermediateField g 0 R
  have b : ContainsSpecialLinearImpl (F R) := le_trans s'.1 l1
  have n := (Fintype.card_fin _).trans_le (N.nm D' M R s' lv).r
  refine ⟨fun D'' β M' m' γ η h' sq eq j => ?_, fun y c al => ?_⟩
  · obtain ⟨-, s'', natAbsInProof_2, ms', d', hk'⟩ := h'.sz
    obtain ⟨a', e', v', -⟩ := h'.is.aevalIdentity_18
    obtain ⟨ι', w1Impl, w2Impl⟩ := inrGt_3 (θ := fun x => (S.C D'').θ M' (algebraicIndependentEqZero β (o.pr x))) e' v'
    obtain ⟨ξ, ge⟩ := (no T m R ms.1).2.1
    have ho : D'.Hom D'' η := by
      obtain ⟨-, -, α', b1Impl, -, b2Impl, -⟩ := hk
      obtain ⟨_, -, k, -⟩ := (o.inj.2 _).1 ⟨γ, rfl⟩
      have := mulEqAntidiagonal b1Impl (eq ▸ mulEqAntidiagonal k hk'.2.1)
      rwa [Matrix.mul_assoc, b2Impl, Matrix.mul_one] at this
    have mv : ∀ x, matrixInProof_4 η *ᵥ algebraicIndependentEqZero α (o.pr x) + 0 = algebraicIndependentEqZero β (o.pr (γ • x)) := fun x => by
      rw [add_zero, o.eqv, ← mulIdentity_6, ← eq, mulIdentity_6]; rfl
    have : Countable T.G := o.inj.1.countable (β := Fin D.n → Fin D.n → ℚ)
    have l2Impl : ∀ j, R ≤ F^[j] R := fun j => Function.id_le_iterate_of_id_le (relIntermediateField g 0) j R
    refine impImpLeft ((en T m (F^[5] R) (modelInProof_7 ms.1 (l2Impl 5)) _).1 ξ ge ?_) (rangeIdentity_2 g 6)
    rw [mvPolynomialGerm]
    refine evalIff g r1 de o.can.1 (modelImp ms (l2Impl 2)) (modelImp ms' (l2Impl 2)) ge γ (fun l analyticAtInProof => impAevalIff
      (centerInvariant b (ms'.1.2.1.trans l1) n ((Fintype.card_fin _).trans_le (N.nm D'' M' R s'' natAbsInProof_2).r)
        (N.grImpl D' D'' η 0 M M' R s' s'' lv natAbsInProof_2 sq (fun _ => subringCard (starIdentity s'.1)) (aevalEquivEqMinpoly ho)) (modelInProof_7 ms'.1 l1).2.2.2.2.2 (ι' := ι') (l := l)
        (ms.1.2.1.trans l1) (ι := ι) ⟨⟨_, idealEqLog analyticAtInProof⟩, div_self analyticAtInProof, _, ⟨_, hk.2.1.2 _ (o.im.1.le ⟨ξ, rfl⟩), 1, 1, one_ne_zero, one_ne_zero, rfl⟩,
          ?_, ?_⟩ ((Set.countable_range fun (δ : T.G) i => inlEqPow m' (γ • δ • ξ) i / inlEqPow m' (γ • δ • ξ) l).mono ?_)) (relIntermediateField g 3 _)) j
    · simp only [one_smul]
      exact v1 ξ
    · have := w1Impl ((Units.mk0 _ analyticAtInProof)⁻¹ • γ • ξ)
      rw [idealEqLog analyticAtInProof, dEq, ← mv] at this
      simp only [one_smul]
      exact this
    · rintro _ ⟨⟨x', rfl⟩, x1, _, ⟨y, hy, s, s', s0, s1, rfl⟩, k, k'⟩
      obtain ⟨x, rfl⟩ := gEqInl o hk hy
      simp only [mv] at k'
      obtain ⟨t, ht⟩ := v2 ξ x s s0 k
      obtain ⟨t', ht'⟩ := w2Impl x' _ s' s1 k'
      obtain ⟨δ, rfl⟩ := fixedFieldMemIcc ht.symm
      refine ⟨δ, ((qEqP t' x1).trans (funext fun i => ?_)).symm⟩
      rw [ht', T.mvPolynomialNeAeval, T.mvPolynomialNeAeval, mulIdentity_1378, mulIdentity_1378, mul_div_mul_left _ _ t.ne_zero]
  · obtain ⟨x, rfl⟩ := gEqInl o hk c.1
    obtain ⟨I, i0, -⟩ := integrableGtNorm m x
    obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := mvPolynomialEqAeval N s' lv c al
    refine ⟨(Units.mk0 _ i0)⁻¹ • x, by rw [dEq], fun j => subringMono (key0Impl b (ms.1.2.1.trans l1)
      ((Fintype.card_fin _).trans_le (N.nm D0Impl M R (zeroLe_5 s'.1) lv).r) n g1 (modelInProof_7 ms.1 l1).2.2.2.2.2 (ι' := ι) (l := I 0) g2 continuousLinearMapInProof
      ⟨⟨_, rfl⟩, (congrFun (idealEqLog i0) _).trans (div_self i0), by simpa only [dEq] using v1 ((Units.mk0 _ i0)⁻¹ • x)⟩ ?_ j)
      ((relIntermediateField g 4 _).trans (rangeIdentity_2 g 2))⟩
    rintro _ s s0 ⟨x', rfl⟩ x1 k
    obtain ⟨t, ht⟩ := v2 x' x s s0 k
    rw [idealEqLog i0, qEqP t x1, ht]

end PureShimuraBounds.M.LtAckRightAckMonoRightTheory
