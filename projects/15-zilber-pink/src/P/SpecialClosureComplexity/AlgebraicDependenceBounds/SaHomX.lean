import P.SpecialClosureComplexity.AlgebraicDependenceBounds.IsCoveringMapOnBall

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.F
open MvPolynomial W W.LtPowSelfAddOneLeExpTheory A V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

variable {κ Λ : Type} [Fintype κ] {e : ℕ} {ω v : κ → ℂ} {j : Fin e → κ} {B B' : ℝ} {Q Q' : ℕ} {f g : MvPolynomial κ subringInProof_16}
theorem isAlgebraicIff : subringInProof_16 ≤ AlgebraicNumbersImpl.toSubring := fun _ h => mem_algebraicClosure_iff.2 (IsIntegral.tower_top h).isAlgebraic
theorem prodIdentity_3 (h : ez ω f = 0) (m : v ∈ IsOpenIsConnectedCondition ω) : ez v f = 0 := by
  have a : ∀ v : κ → ℂ, aeval v (map (show subringInProof_16 →+* AlgebraicNumbersImpl from Subring.inclusion isAlgebraicIff) f) = ez v f := fun v => by
    rw [aeval_def, eval₂_map]; rfl
  exact (a v).symm.trans (aevalEqZero_18.1 m _ ((a ω).trans h))
theorem evalIdentity_62 {R : Type} [CommRing R] (φ : MvPolynomial κ subringInProof_16 →+* R) (P : Polynomial (MvPolynomial (Fin e) subringInProof_16)) (o : κ) :
    φ (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (eval₂Hom (φ.comp C) fun i => φ (X (j i))) (φ (X o)) :=
  (Polynomial.hom_eval₂ _ _ _ _).trans (congrArg (P.eval₂ · _) (ringHom_ext (by simp) (by simp)))
theorem evalIdentity_38 (P : Polynomial (MvPolynomial (Fin e) subringInProof_16)) (o : κ) :
    ez v (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (ez (v ∘ j)) (v o) := by
  rw [evalIdentity_62, eval₂Hom_comp_C]; simp only [eval₂Hom_X']; rfl
abbrev adjoinEqA : MvPolynomial κ subringInProof_16 →+* MvPolynomial κ ℂ := map subringInProof_16.subtype
theorem evalIdentity_207 : eval v (adjoinEqA f) = ez v f := eval_map _ _ _
theorem gEqInl (hi : AlgebraicIndependent AlgebraicNumbersImpl (ω ∘ j)) (h : ∀ o, AdjoinRangeCondition B Q (ω o) (ω ∘ j)) : ∀ x, ∃ v ∈ IsOpenIsConnectedCondition ω, v ∘ j = x := xIdentity_70 hi fun o =>
  let ⟨P, a, b, _⟩ := h o
  ⟨_, a.map adjoinEqA, fun v m => (Polynomial.eval₂_map _ _ _).trans ((congrArg (P.eval₂ · _) (RingHom.ext fun _ => evalIdentity_207)).trans
    ((evalIdentity_38 P o).symm.trans (prodIdentity_3 ((evalIdentity_38 P o).trans b) m)))⟩

theorem TotalDegreeCondition.mono (h : TotalDegreeCondition B Q f) (a : B ≤ B') (b : Q ≤ Q') : TotalDegreeCondition B' Q' f := ⟨h.1.trans b, fun σ v => (h.2 σ v).trans (by
  gcongr; exact le_add_of_nonneg_right (norm_nonneg _))⟩
theorem TotalDegreeCondition.mul (h : TotalDegreeCondition B Q f) (h' : TotalDegreeCondition B' Q' g) : TotalDegreeCondition (B + B') (Q + Q') (f * g) := ⟨(totalDegree_mul _ _).trans (add_le_add h.1 h'.1),
  fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem TotalDegreeCondition.inlMemInr {s : Finset Λ} {f : Λ → MvPolynomial κ subringInProof_16} (h : ∀ i, TotalDegreeCondition B Q (f i)) : TotalDegreeCondition (s.card * B) (s.card * Q) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s n ih => simpa only [Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm] using TotalDegreeCondition.mul (h a) ih
instance : Algebra.IsIntegral ℤ subringInProof_16 := ⟨fun x => (isIntegral_algHom_iff subringInProof_16.subtype.toIntAlgHom Subtype.val_injective).1 x.2⟩
theorem hzvImpl (h : ∀ o, AdjoinRangeCondition B Q (ω o) (ω ∘ j)) (constantZeroImpl : 0 ≤ B) (m : v ∈ IsOpenIsConnectedCondition ω) {n : Fin e → ℕ} {G : ℕ} (l : ∀ i, n i ≤ G)
    (a : v ∘ j = fun i => (n i : ℂ)) (s : TotalDegreeCondition B' Q' f) : PowLePowRightOneLeTwoCondition (B' + Q' * (B + Q * G + 1)) (ez v f) := by
  have z : ∀ {τ : Type} [Fintype τ] (u : τ → subringInProof_16), ez (fun i => (u i : ℂ)) = subringInProof_16.subtype.comp (eval u) := fun u =>
    ringHom_ext (by simp) fun i => (eval₂Hom_X' _ _ i).trans (congrArg subringInProof_16.subtype (eval_X i)).symm
  have y : ∀ {τ : Type} [Fintype τ] (σ : ℂ ≃+* ℂ) (u : τ → ℂ), σ.toRingHom.comp (ez u) = mvPolynomialSubring σ (σ ∘ u) := fun σ u => comp_eval₂Hom _ _ _
  choose P p1 p2 p3Impl using h
  replace p2 := fun o => (evalIdentity_38 (P o) o).symm.trans (prodIdentity_3 ((evalIdentity_38 (P o) o).trans (p2 o)) m)
  rw [a] at p2
  have i : ∀ o, v o ∈ subringInProof_16 := fun o => isIntegral_trans (A := subringInProof_16) _ ⟨_, (p1 o).map (eval fun i => (n i : subringInProof_16)),
    (Polynomial.eval₂_map _ _ _).trans ((congrArg (Polynomial.eval₂ · _ _) (z _).symm).trans (p2 o))⟩
  refine ⟨(DFunLike.congr_fun (z fun o => ⟨_, i o⟩) f).symm ▸ (eval _ f).2, fun σ => (congrArg norm (DFunLike.congr_fun (y σ v) f)).trans_le
    ((s.2 σ _).trans ?_)⟩
  have : ‖σ ∘ v‖ ≤ Real.exp (B + Q * G) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => (p3Impl o σ _ _ (by
    rw [← y]; exact (Polynomial.hom_eval₂ _ _ σ.toRingHom _).symm.trans (by rw [p2, map_zero]))).trans (by
      rw [Real.exp_add, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp G, (pi_norm_le_iff_of_nonneg (x := σ ∘ fun i => (n i : ℂ)) G.cast_nonneg).2 fun i => by simpa using l i])
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add _ 1]
  gcongr
  nlinarith [Real.add_one_le_exp 1, Real.one_le_exp (show 0 ≤ B + Q * G by positivity)]

abbrev finsuppStrictBound : Option κ → ℕ := fun o => o.elim 1 fun _ => 0
abbrev succPos (v : κ → ℂ) : Option κ → ℂ := fun o => o.elim 1 v
def valGt (k : ℕ) (f : MvPolynomial κ subringInProof_16) : MvPolynomial (Option κ) ℂ := X none ^ k * eval₂Hom (C.comp subringInProof_16.subtype) (X ∘ some) f
theorem isWeightedHomogeneousValGt (k : ℕ) (f : MvPolynomial κ subringInProof_16) : IsWeightedHomogeneous finsuppStrictBound (valGt k f) k := by
  have : IsWeightedHomogeneous finsuppStrictBound (eval₂Hom (C.comp subringInProof_16.subtype) (X ∘ some) f) 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact isWeightedHomogeneous_C _ _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p o a => rw [map_mul, eval₂Hom_X']; exact a.mul (isWeightedHomogeneous_X ℂ finsuppStrictBound (some o))
  simpa [valGt] using ((isWeightedHomogeneous_X ℂ finsuppStrictBound none).pow k).mul this
theorem valGtEqPow (χ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] ℂ) (k : ℕ) (f : MvPolynomial κ subringInProof_16) :
    χ (valGt k f) = χ (X none) ^ k * ez (fun o => χ (X (some o))) f := by
  rw [valGt, map_mul, map_pow]
  exact congrArg _ (DFunLike.congr_fun (ringHom_ext (f := χ.toRingHom.comp _) (by simp) (by simp)) f)
theorem evalIdentity_420 (k : ℕ) (f : MvPolynomial κ subringInProof_16) : eval (succPos v) (valGt k f) = ez v f := by simpa using valGtEqPow (aeval (succPos v)) k f
theorem valuationRelativeInequalityAt {k : ℕ} : polynomialMvPolynomial_6 (IsOpenIsConnectedCondition ω) finsuppStrictBound succPos (valGt k f) = 0 ↔ ez ω f = 0 := by
  simp only [evalIff_11 (isWeightedHomogeneousValGt k f), evalIdentity_420]
  exact ⟨fun h => h _ (qMemIdealDep ω), fun h _ => prodIdentity_3 h⟩
theorem totalDegreeLeQ [Fintype Λ] {τ : Type} (M : τ → Λ → ℤ) {b : Λ → MvPolynomial κ ℂ} (h : ∀ i, (b i).totalDegree ≤ Q) (t : τ) :
    (natDegreeEqQ M b t).totalDegree ≤ Q := totalDegree_finsetSum_le fun i _ => zsmul_eq_mul (b i) _ ▸ (totalDegree_smul_le _ _).trans (h i)
theorem totalDegreeLeQ_2 (h : f.totalDegree ≤ Q) : (adjoinEqA f).totalDegree ≤ Q := (Finset.sup_mono (support_map_subset _ _)).trans h

abbrev Φ (ω : κ → ℂ) := polynomialMvPolynomial_6 (IsOpenIsConnectedCondition ω) finsuppStrictBound succPos
theorem inrBound {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {φ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] 𝔄} (z : ∀ {k f}, φ (valGt k f) = 0 ↔ ez ω f = 0)
    (hd : ∀ o, AdjoinRangeCondition B Q (ω o) (ω ∘ j)) {b : Option Λ → MvPolynomial κ subringInProof_16} (b0Impl : ez ω (b none) ≠ 0)
    (hx : ∀ i, ∃ l l', ez ω (b l') ≠ 0 ∧ ez ω ((b l' - b l) * X (j i) - b l') = 0) (T : Subalgebra ℂ 𝔄) (c : LtPowSelfAddOneLeExpTheory.submoduleResidueField T)
    (t : ∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) (r : ∀ i, φ (valGt 1 (b i)) ∈ T) (o : Option κ) : φ (X o) ∈ T := by
  obtain ⟨ψ, l, c', x'⟩ : ∃ ψ : MvPolynomial κ subringInProof_16 →+* 𝔄, (∀ k f, φ (valGt k f) = φ (X none) ^ k * ψ f) ∧
      (∀ a, ψ (C a) = algebraMap ℂ 𝔄 a) ∧ ∀ o, ψ (X o) = φ (X (some o)) := ⟨φ.toRingHom.comp (eval₂Hom (C.comp subringInProof_16.subtype) (X ∘ some)),
    fun k f => by rw [valGt, map_mul, map_pow]; rfl, fun a => (congrArg φ (eval₂Hom_C _ _ a)).trans (φ.commutes _),
    fun o => congrArg φ (eval₂Hom_X' _ _ o)⟩
  have x : ∀ i, ψ (X (j i)) ∈ T := fun i => by
    obtain ⟨l₁, l₂, n, q⟩ := hx i
    replace q : (φ (valGt 1 (b l₂)) - φ (valGt 1 (b l₁))) * ψ (X (j i)) = φ (valGt 1 (b l₂)) := by
      have := (z (k := 1)).2 q
      simp only [l, map_sub, map_mul] at this ⊢
      linear_combination this
    exact t _ _ (sub_mem (r _) (r _)) (left_ne_zero_of_mul (q.trans_ne (mt z.1 n))) (by rw [q]; exact r _)
  have y : ∀ o, ψ (X o) ∈ T := fun o => c _ (by
    obtain ⟨P, p1, p2, -⟩ := hd o
    refine ⟨_, p1.map (eval₂Hom ((algebraMap ℂ T).comp subringInProof_16.subtype) fun i => ⟨_, x i⟩), ?_⟩
    have := (z (k := 0)).2 ((evalIdentity_38 P o).trans p2)
    rw [l, pow_zero, one_mul, evalIdentity_62, show ψ.comp C = (algebraMap ℂ _).comp subringInProof_16.subtype from RingHom.ext c'] at this
    rw [Polynomial.eval₂_map, comp_eval₂Hom]
    exact this)
  have w : ∀ f, ψ f ∈ T := fun f => f.induction_on (motive := (ψ · ∈ T)) (fun a => by rw [c']; exact T.algebraMap_mem _)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun _ o a => by rw [map_mul]; exact mul_mem a (y o)
  cases o with
  | none =>
    have := r none
    rw [l, pow_one, mul_comm] at this
    exact t _ _ (w _) (right_ne_zero_of_mul ((l 1 _).symm.trans_ne (mt z.1 b0Impl))) this
  | some o => exact x' o ▸ y o
variable (ω) in
def EvalBallCondition (a p h : MvPolynomial κ subringInProof_16) (b : Option Λ → MvPolynomial κ subringInProof_16) (k k' : ℕ) : Prop := ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ IsOpenIsConnectedCondition ω,
  ez v (b none) ≠ 0 → ez v p ≠ 0 → ∀ ρ : ℝ, (∀ l, ‖ez v (b l) / ez v (b none)‖ ≤ ρ) →
    ‖ez v a / ez v (b none) ^ k‖ ^ N * ‖ez v p‖ ≤ K * ρ ^ (k * N + k') * ‖ez v h‖
variable {a p h : MvPolynomial κ subringInProof_16} {b : Option Λ → MvPolynomial κ subringInProof_16} {Δ k k' : ℕ}
theorem matrixEqFinitePlace (H : EvalBallCondition ω a p h b k k') (N₀ : ℕ) : ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : subringPadicAlgCl (IsOpenIsConnectedCondition ω) finsuppStrictBound succPos →ₐ[ℂ] ℂ,
    χ (Φ ω (valGt (k' + 1) (b none ^ k' * (b none * p)))) ≠ 0 → (∀ i, ‖χ (Φ ω (valGt 1 (b i)))‖ ≤ R) →
      ‖χ (Φ ω (valGt k a))‖ ^ N * ‖χ (Φ ω (valGt (k' + 1) (b none ^ k' * (b none * p))))‖ ≤ K * ‖χ (Φ ω (valGt 0 h))‖ := by
  obtain ⟨N, n, K, K0, H⟩ := H N₀
  refine ⟨N, n, fun R => ⟨K * |R| ^ (k * N + k' + 1), by positivity, fun χ => ?_⟩⟩
  have l : ∀ k f, χ (Φ ω (valGt k f)) = _ := valGtEqPow (χ.comp (Φ ω))
  have m : (fun o => (χ.comp (Φ ω)) (X (some o))) ∈ IsOpenIsConnectedCondition ω := fun P q => by
    have := congrArg χ ((evalIff_5 (P := rename some P)).2 (by
      rintro _ ⟨v, m, l, rfl⟩
      simpa [eval_rename, Function.comp_def] using valuationBound_4.1 q v m))
    rwa [map_zero, ← AlgHom.comp_apply, aeval_unique (χ.comp _), aeval_rename] at this
  simp only [l]
  replace H := H _ m
  generalize (fun o => (χ.comp (Φ ω)) (X (some o))) = v at H ⊢
  generalize (χ.comp (Φ ω)) (X none) = u
  simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff k'.succ_ne_zero, pow_one, pow_zero, one_mul, norm_mul, norm_pow]
  rintro ⟨u0, -, n0, p0⟩ r
  have u1 := norm_pos_iff.2 u0
  have n1 := norm_pos_iff.2 n0
  have := H n0 p0 (|R| / (‖u‖ * ‖ez v (b none)‖)) fun l => by
    rw [norm_div, ← mul_div_mul_left _ _ u1.ne']
    gcongr
    exact (r l).trans (le_abs_self R)
  rw [norm_div, norm_pow] at this
  calc _ = (‖ez v a‖ / ‖ez v (b none)‖ ^ k) ^ N * ‖ez v p‖ * (‖u‖ * ‖ez v (b none)‖) ^ (k * N + k') * (‖u‖ * ‖ez v (b none)‖) := by
        simp only [div_pow, mul_pow, pow_add, pow_mul]; field_simp
    _ ≤ K * (|R| / (‖u‖ * ‖ez v (b none)‖)) ^ (k * N + k') * ‖ez v h‖ * (‖u‖ * ‖ez v (b none)‖) ^ (k * N + k') * |R| := by
        gcongr; exact (r none).trans (le_abs_self R)
    _ = _ := by rw [div_pow, pow_succ]; field_simp
theorem algebraicIndependentValGt (h : ∀ x, ∃ v ∈ IsOpenIsConnectedCondition ω, v ∘ j = x) : AlgebraicIndependent ℂ fun t => Φ ω (valGt 1 ((Fin.cons 1 (X ∘ j) : Fin (e + 1) → _) t)) :=
  (aEqZero_3 fun _ => isWeightedHomogeneousValGt 1 _).2 fun J P q r => (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) fun y => by
    by_cases y0Impl : y 0 = 0
    · simp [y0Impl]
    obtain ⟨v, m, c⟩ := h fun i => y i.succ / y 0
    rw [map_mul, evalEqZero_36 q r fun P t => t y ⟨v, m, y 0, funext (Fin.cases (by simp [evalIdentity_420]) fun i => by
      simp [evalIdentity_420, show v (j i) = _ from congrFun c i, mul_div_cancel₀ _ y0Impl])⟩, mul_zero, map_zero])).resolve_left (X_ne_zero 0)
theorem cardGt_5 [Fintype Λ] (hi : AlgebraicIndependent AlgebraicNumbersImpl (ω ∘ j)) (hd : ∀ o, AdjoinRangeCondition B Q (ω o) (ω ∘ j))
    (dg : TotalDegreeTopCondition (IsOpenIsConnectedCondition ω) 1 (fun v i => ez v (b i)) e Δ) (b0Impl : ez ω (b none) ≠ 0) (p0 : ez ω p ≠ 0)
    (hx : ∀ i, ∃ l l', ez ω (b l') ≠ 0 ∧ ez ω ((b l' - b l) * X (j i) - b l') = 0) (H : EvalBallCondition ω a p h b k k') :
    ∃ M : Fin (e + 1) → Option Λ → ℤ, (∀ t, ∑ i, |M t i| ≤ (2 * (((e + 1) * (Δ * (e + 1) ^ e * 1) : ℕ) + 1)) ^ Fintype.card (Option Λ)) ∧
      AlgebraicIndependentIntermediate (IsOpenIsConnectedCondition ω) (fun v => natDegreeEqQ M fun i => ez v (b i)) ∧ Int (IsOpenIsConnectedCondition ω) Set.univ k (ez · a) fun v => natDegreeEqQ M fun i => ez v (b i) := by
  have : IsDomain (subringPadicAlgCl (IsOpenIsConnectedCondition ω) finsuppStrictBound succPos) := isDomainInProof (by
    rw [show succPos = fun v (o : Option κ) => eval v (o.elim 1 X) by funext v o; cases o <;> simp]
    exact vanishingIdealEqIdeal ω finsuppStrictBound _) ⟨_, qMemIdealDep ω⟩
  have : Algebra.FiniteType ℂ (subringPadicAlgCl (IsOpenIsConnectedCondition ω) finsuppStrictBound succPos) := .of_surjective _ surjectiveInProof_7
  obtain ⟨M, m1, prodEqMul⟩ := proj (τ := Fin (e + 1)) (fun i => Φ ω (valGt 1 (b i))) ((e + 1) * (Δ * (e + 1) ^ e * 1)) (fun M i => by
    obtain ⟨F, f1, f2, -, f3Impl⟩ := countImpl dg 1 (fun o => o.elim (X i) (natDegreeEqQ M X)) fun o => by
      cases o
      exacts [isWeightedHomogeneous_X ℂ _ i, isWeightedHomogeneous_2 _ M _ (isWeightedHomogeneous_X ℂ _) _]
    rw [show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 by funext o; cases o <;> rfl] at f2
    refine ⟨F, f1, f2, ?_⟩
    simp only [← evalIdentity_420 1] at f3Impl
    replace f3Impl := logHeightFinrank_5.2 ((aevalEqZero_15 _ finsuppStrictBound succPos (fun i => isWeightedHomogeneousValGt 1 (b i)) _).trans f3Impl)
    simpa only [AlgHom.comp_apply, aeval_X, toRingHomIdentity_2] using aevalEqZero_14 ((Φ ω).comp (aeval fun i => valGt 1 (b i))) f3Impl) Finset.univ
  have s := isWeightedHomogeneous_2 finsuppStrictBound M _ fun i => isWeightedHomogeneousValGt 1 (b i)
  obtain ⟨a1, G, a2, a3, a4Impl⟩ := algebraicIndependentEqZero_2 _ _ (algebraicIndependentValGt (gEqInl hi hd)) _ (fun T c t i => prodEqMul T c t i (Finset.mem_univ i)) 
    (fun T c t r => gen T (inrBound valuationRelativeInequalityAt hd b0Impl hx T c t r)) _ _ _
    (mt valuationRelativeInequalityAt.1 (by simp only [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ b0Impl) (mul_ne_zero b0Impl p0))) (matrixEqFinitePlace H)
  refine ⟨M, m1, ?_, (existsEndSubring a2 rfl a3).int fun v m => ?_⟩
  · have := (aEqZero_3 s).1 ((funext (toRingHomIdentity_2 (Φ ω) M fun i => valGt 1 (b i))).symm ▸ a1)
    simp only [toRingHomIdentity_2, evalIdentity_420] at this
    exact this
  have : coneImpl (IsOpenIsConnectedCondition ω) finsuppStrictBound succPos (aeval (fun o : Option _ => o.elim (valGt k a) (natDegreeEqQ M fun i => valGt 1 (b i))) G) = 0 := logHeightFinrank_5.1
    ((DFunLike.congr_fun (comp_aeval _ (Φ ω)) G).trans ((congrArg (aeval · G) (funext fun o => by
      cases o; exacts [rfl, toRingHomIdentity_2 _ _ _ _])).trans a4Impl))
  rw [aevalEqZero_15 (w' := valuationSubringInProof_3 k) _ _ _ fun o => by cases o; exacts [isWeightedHomogeneousValGt k a, s _]] at this
  refine Eq.trans (congrArg (eval · _) ?_) ((coneEqEval _ _ _ G ⟨v, m⟩ _).symm.trans (congrArg (Polynomial.coeff · _) (congrFun this _)))
  funext o; cases o <;> simp only [Option.elim, toRingHomIdentity_2, evalIdentity_420]

section
variable {R : Type} [CommSemiring R] (e r c : ℕ) (Y : R)
def matrixIdentity_10 : R := Y ^ r * (Y * r * Y + 1) ^ e
def b1Impl : R := Y * (2 * ((e + 1) * (matrixIdentity_10 e r Y * (e + 1) ^ e * 1) + 1))
def grImpl : R := (e + 1) * (matrixIdentity_10 e r Y * (e + 1) ^ e * (matrixIdentity_10 e r Y + Y + 2) ^ c)
def valuationLePow : R := (matrixIdentity_10 e r Y + Y + (e + 1) + (b1Impl e r Y + (Y + Y * (Y + Y * grImpl e r c Y + 1))) + 2) ^ c + Y * b1Impl e r Y
end
theorem sMemEval (e : ℕ) : ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Y k k' : ℕ)
    (a p h : MvPolynomial κ subringInProof_16) (b : Option Λ → MvPolynomial κ subringInProof_16), Fintype.card (Option Λ) ≤ Y → 0 < k → k ≤ Y →
    AlgebraicIndependent AlgebraicNumbersImpl (ω ∘ j) → (∀ o, SubmoduleMatrixCondition Y (ω ∘ j) (ω o)) → (∀ o, AdjoinRangeCondition Y Y (ω o) (ω ∘ j)) → TotalDegreeCondition Y Y a → (∀ o, TotalDegreeCondition Y Y (b o)) →
    ez ω (b none) ≠ 0 → ez ω p ≠ 0 → (∀ i, ∃ l l', ez ω (b l') ≠ 0 ∧ ez ω ((b l' - b l) * X (j i) - b l') = 0) → EvalBallCondition ω a p h b k k' →
    ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition (valuationLePow e (Fintype.card κ) c Y : ℕ) d ∧ Le (valuationLePow e (Fintype.card κ) c Y : ℕ) k (d * ez ω a) fun o => ez ω (b o) := by
  refine (rel e).imp fun c rel κ Λ _ _ ω j Y k k' a p h b l mvPolynomialInProof kY hi hr hd mulBoundInProof constantCoeffEqAdd b0Impl p0 hx H => ?_
  obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap⟩ := cardGt_5 (Δ := matrixIdentity_10 e (Fintype.card κ) Y) hi hd (by
    simpa only [evalIdentity_207, matrixIdentity_10, Nat.cast_id] using ringHomEqSupport _ ω hr (wt := 1) (p := fun o => adjoinEqA (b o)) fun o => totalDegreeLeQ_2 ((constantCoeffEqAdd o).1.trans (mul_one Y).ge)) b0Impl p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (b1Impl e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [b1Impl]
    simp only [Nat.cast_id]
    generalize (e + 1) * (matrixIdentity_10 e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (adjoinEqA a) (natDegreeEqQ M fun i => adjoinEqA (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (ez v a) (natDegreeEqQ M fun i => ez v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, toRingHomIdentity_2, evalIdentity_207]
  have aevalLeMul : ∀ o, (q o).totalDegree ≤ Y * valuationSubringInProof_3 k o := fun o => by
    cases o
    exacts [totalDegreeLeQ_2 (mulBoundInProof.1.trans (Nat.le_mul_of_pos_right Y mvPolynomialInProof)), totalDegreeLeQ M (fun i => totalDegreeLeQ_2 ((constantCoeffEqAdd i).1.trans (mul_one Y).ge)) _]
  have i1Impl := vanishingIdealEqIdeal ω (valuationSubringInProof_3 k) q
  have i2Impl := ringHomEqSupport _ ω hr aevalLeMul
  rw [hq] at i1Impl i2Impl
  obtain ⟨d, d0, d1, mulLePow⟩ := rel _ _ (IsOpenIsConnectedCondition ω) (ez · a) (fun v => natDegreeEqQ M fun i => ez v (b i)) k (matrixIdentity_10 e (Fintype.card κ) Y)
    ((b1Impl e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (grImpl e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨i1Impl, i2Impl, {v ∈ IsOpenIsConnectedCondition ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ grImpl e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, n2Impl⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [ConsInjectiveIffLinearIndependentTheory.mono (hzvImpl hd Y.cast_nonneg m n1 n2Impl mulBoundInProof) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval _ _ _ (fun i _ => hzvImpl hd Y.cast_nonneg m n1 n2Impl (constantCoeffEqAdd i)) (hM _)]⟩, fun J comapSubtype P hP z => by
        simp only [← congrFun hq, ← evalIdentity_19] at z ⊢
        exact subringEqOne (gEqInl hi hd) (mvPolynomialInProof.trans_le kY) hr (aevalLeTotalDegree_3 aevalLeMul hP) fun v m n n1 n2Impl => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (comapSubtype.trans (by gcongr)))), n2Impl⟩⟩ ⟨id, prodEqMul⟩ maxLeMaxRightMap
  obtain ⟨d2, d3⟩ := valueNonposIsIntegral mulLePow (qMemIdealDep ω)
  clear mulLePow rel i2Impl m1
  rw [valuationLePow]
  generalize b1Impl e (Fintype.card κ) Y = B1Impl at *
  generalize grImpl e (Fintype.card κ) c Y = G at *
  generalize matrixIdentity_10 e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, ConsInjectiveIffLinearIndependentTheory.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [natDegreeEqQ, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ natDegreeEqQ M fun i => ez ω (b i)‖ ≤ Real.exp B1Impl * ‖φ ∘ fun i => ez ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, toRingHomIdentity_2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => ez ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp B1Impl.cast_nonneg
theorem transitionMapImpl [Fintype Λ] {β d : Option Λ → ℂ} {α t : ℂ} {k : ℕ} (t0 : t ≠ 0) (b : β none = 1) (h : ∀ o, PowLePowRightOneLeTwoCondition B (d o))
    (l : ∀ o, Le B (k + 1) (d o * (t ^ (k + 1) * (α * β o))) fun o => t * β o) : Le (Fintype.card (Option Λ) * B) k ((∏ o, d o) * α) β := by
  classical
  have z := fun o => ConsInjectiveIffLinearIndependentTheory.inlMemInr (Finset.univ.erase o) d _ fun i _ => h i
  refine ⟨fun O ρ r => ?_, fun φ => ?_⟩
  · obtain ⟨o, m⟩ := Finite.exists_max fun o => O.valuation (β o)
    have n : β o ≠ 0 := fun q => by simpa [q, b] using m none
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (A := O) (z o).1)
    convert mul_mem (mul_mem y.2 (pow_mem (r o) k)) ((l o).1 O (t * β o)⁻¹ fun i => (O.valuation_le_one_iff _).1 (by
      rw [inv_mul_eq_div, mul_div_mul_left _ _ t0, map_div₀]; exact div_le_one_of_le₀ (m i) zero_le')) using 1
    rw [← Finset.mul_prod_erase _ d (Finset.mem_univ o), show y.1 = _ from e]
    simp only [mul_pow, inv_pow, pow_succ]; field_simp
  obtain ⟨o, m⟩ := Finite.exists_max fun o => ‖φ (β o)‖
  have n : 0 < ‖φ t‖ ^ (k + 1) * ‖φ (β o)‖ := mul_pos (pow_pos (by simpa) _) (one_pos.trans_le (by simpa [b] using m none))
  have a := (l o).2 φ
  rw [show (φ ∘ fun o => t * β o) = φ t • φ ∘ β from funext fun o => map_mul φ _ _, norm_smul] at a
  rw [show ‖φ ∘ β‖ = ‖φ (β o)‖ from le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 m) (norm_le_pi_norm (φ ∘ β) o)] at a ⊢
  rw [← Finset.prod_erase_mul _ d (Finset.mem_univ o), mul_assoc, map_mul, norm_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ o), Real.exp_add, mul_assoc]
  refine mul_le_mul ((z o).2 φ) (le_of_mul_le_mul_left ?_ n) (norm_nonneg _) (by positivity)
  convert a using 1
  · simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
  · ring
theorem Le.mono [Fintype Λ] {β : Λ → ℂ} {α : ℂ} {k : ℕ} (h : Le B k α β) (l : B ≤ B') : Le B' k α β := ⟨h.1, fun φ => (h.2 φ).trans (by gcongr)⟩
theorem mvPolynomialEqEval : CharZeroIsAlgClosedCondition_8 := fun e n => by
  classical
  obtain ⟨c, core⟩ := sMemEval e
  obtain ⟨c', hc⟩ := valuationIdentity_2 (fun r => show valuationSubringInProof fun x => x * valuationLePow e r c (x * (x * x + x * x)) by
    simp only [valuationLePow, grImpl, b1Impl, matrixIdentity_10]
    with_reducible_and_instances repeat' first | exact valuationSubringInProof.idImpl | exact valuationSubringInProof.const _ | apply valuationSubringInProof.add | apply valuationSubringInProof.mul | apply valuationSubringInProof.pow) n
  refine ⟨2 * c', fun κ Λ _ _ ω j Q k k' B a a' p h b b' ln hLogBound_58 hExistsSingleMembership _ constantZeroImpl hi hr mulBoundInProof sa' a0 p0 constantCoeffEqAdd hx H => ?_⟩
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le constantZeroImpl, Q.cast_nonneg (α := ℝ)]⟩
  have naturalInProof_2 : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ subringInProof_16 := fun o => o.elim a' b'
  let E (f : MvPolynomial κ subringInProof_16) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ subringInProof_16 := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => ez v (b l) / ez v (b' l)
  have toNNRealInProof : ∀ f o, TotalDegreeCondition B Q f → TotalDegreeCondition (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => TotalDegreeCondition.mono (TotalDegreeCondition.inlMemInr (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (constantCoeffEqAdd _).2.1]) (by push_cast; gcongr; exact naturalInProof_2) (by gcongr; exacts [naturalInProof_2, by omega])
  have derivationInProof_137 : ∀ o, TotalDegreeCondition B Q (ν o) := fun o => by cases o; exacts [sa', (constantCoeffEqAdd _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have cardInProof_2 : ∀ v f o, ez v (m o) ≠ 0 → ez v (E f o) = ez v (E a' none) * (ez v f / ez v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, ez v (E a' none * E a' none) ≠ 0 ↔ ∀ o, ez v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have evalIdentity : ∀ v, (∀ o, ez v (m o) ≠ 0) → ∀ o, ez v (E (ν o) o * E a' none) = ez v (E a' none * E a' none) * β v o ∧
      ez v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = ez v (E a' none * E a' none) ^ (k + 1) * (ez v a / ez v a' * β v o) :=
    fun v q o => by
      have : ez v (ν o) / ez v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, cardInProof_2 v (ν o) o (q o), cardInProof_2 v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, ez ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (constantCoeffEqAdd _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have analyticAtInProof : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (naturalInProof_2.trans analyticAtInProof) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, addBound, zMod_4⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(addBound m).1.trans (by omega), (addBound m).2⟩, zMod_4⟩)
    (fun o => let ⟨P, p1, p2, p3Impl⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (p3Impl σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 analyticAtInProof), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (TotalDegreeCondition.mono (TotalDegreeCondition.mul (TotalDegreeCondition.mul (toNNRealInProof _ _ mulBoundInProof) (toNNRealInProof _ _ (derivationInProof_137 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using TotalDegreeCondition.inlMemInr (s := .range k) fun _ => TotalDegreeCondition.mul (toNNRealInProof _ none sa') (toNNRealInProof _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => TotalDegreeCondition.mono (TotalDegreeCondition.mul (toNNRealInProof _ _ (derivationInProof_137 o)) (toNNRealInProof _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', q1Impl, q2Impl⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (evalIdentity ω mω _).1, (evalIdentity ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero q1Impl (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ q2Impl⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : ez v (E a' none * E a' none) ≠ 0 := q
      have q1Impl := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (evalIdentity v q1Impl l).1 ▸ r l
      have := H v mv (q1Impl none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨q1Impl (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(evalIdentity v q1Impl o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(evalIdentity ω mω _).1, (evalIdentity ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (valuationLePow e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 naturalInProof_2) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [valuationLePow, grImpl, b1Impl, matrixIdentity_10])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.inlMemInr _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (transitionMapImpl ((nz ω).2 mω) rfl d1 d2) this⟩

end PureShimura.AlgebraicCoordinates.H.F
