import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.MemNonZeroDivisorsIffLeftTrivSqZeroExt
import P.TranscendenceValuations.DescentWindows.AevalRenameCardEqFintypeCard
import P.TranscendenceValuations.DescentWindows.RatFuncExistsConst
set_option autoImplicit false

namespace SmallPointsDescent.M.P
end SmallPointsDescent.M.P
namespace SmallPointsDescentNumberField.M.P
open SmallPointsDescent SmallPointsDescent.M.P
variable [matrixInProof_40]
open MvPolynomial IntermediateField ValuationHeightToolkit UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm EffectiveElimination.B.Z SmallPointsDescentNumberField.M.K
open EffectiveElimination.C (vEqZero)
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower
variable {K L F R A τ τ' : Type} [Field K] [Field L] [Field F] [CommRing R] [CommRing A] {N d g : ℕ}

def inrGtEqMatrix (u : matrixInProof_7 (N + 1) d → R) : subringInProof_4 N R := ∑ μ : matrixInProof_7 (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (finiteDimensionalAdjoin μ).tail (u μ)
theorem matrixIdentityMatrixEq_4 (u : matrixInProof_7 (N + 1) d → K) : detIsHomogeneous (vEqZero u) = inrGtEqMatrix u := matrixIdentity_397 u
theorem mvPolynomialIdentity_318 (φ : R →+* A) (u : matrixInProof_7 (N + 1) d → R) : MvPolynomial.map φ (inrGtEqMatrix u) = inrGtEqMatrix (φ ∘ u) := by
  simp only [inrGtEqMatrix, map_sum, map_monomial, Function.comp]
theorem coeffIdentity_142 (u : matrixInProof_7 (N + 1) d → R) {μ : matrixInProof_7 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d) : (inrGtEqMatrix u).coeff (finiteDimensionalAdjoin μ).tail = u μ :=
  monomialIdentity_5 _ (fun μ : matrixInProof_7 (N + 1) d => (finiteDimensionalAdjoin μ).tail) u injOnIdentity (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
theorem aevalEqEval_13 [Algebra R A] (u : matrixInProof_7 (N + 1) d → R) (w : Fin (N + 1) → A) : aeval w (inrGtEqMatrix u) = eval w (inrGtEqMatrix (algebraMap R A ∘ u)) := by
  rw [← mvPolynomialIdentity_318, eval_map, aeval_def]
def up (a : matrixInProof_7 (N + 1) d → τ) (b : Fin (N + 1) → τ) : MvPolynomial τ ℤ :=
  ∑ μ : matrixInProof_7 (N + 1) d with ∑ i, (μ i : ℕ) = d, X (a μ) * ∏ i, X (b i) ^ (μ i.succ : ℕ)
theorem aevalEqEval_14 (v : τ → A) (a : matrixInProof_7 (N + 1) d → τ) (b : Fin (N + 1) → τ) : aeval v (up a b) = eval (v ∘ b) (inrGtEqMatrix (v ∘ a)) := by
  simp only [up, inrGtEqMatrix, map_sum, eval_monomial, map_mul, map_prod, map_pow, aeval_X]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem boundedDegree_13 (a : matrixInProof_7 (N + 1) d → τ) (b : Fin (N + 1) → τ) (h : N ≤ g) (h' : d ≤ g) : Bounded (T 5 g) (up a b) := by
  refine boundedDegree_10 ((fromBlocksIdentity τ _ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => boundedDegree_11 (mvPolynomialBound_3 _) ((fromBlocksIdentity τ _ d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i _ =>
    boundedDegree_10 ((fromBlocksIdentity τ τ 1 0 _ 0).2.2.2.2.2.2.2.1 (mvPolynomialBound_3 (b i)) _) ((mul_one _).trans_le (μ i.succ).is_le)).2).1 ?_
  have x : ∀ {j a}, a ≤ g → Le j (T 0 g) a := fun l => .subInProof_2 (l.trans (xBound_2 0 g))
  refine cMFieldProperties 4 0 (.add (.add .ackBound (.mul (.lamInProof_2 (Finset.card_fin _).le (.add (x h) .ackBound)) (x h'))) (.lamInProof_2 ((Finset.card_filter_le _ _).trans_eq ?_)
    (.pow (b := N + 2) (.add (x h') (b := 1) .ackBound) (.add (x h) .ackBound))))
  simp
theorem isHomogeneousEqEval {v : τ → L} {v' : τ → F} (h : Specialises v v') {x : τ' → L} {x' : τ' → F} (q : ∀ i, ∃ p q : MvPolynomial τ ℤ,
    aeval v' q ≠ 0 ∧ aeval v q * x i = aeval v p ∧ aeval v' q * x' i = aeval v' p) : Specialises x x' := fun f e => by
  obtain ⟨p, q, n, a, b⟩ : ∃ p q : MvPolynomial τ ℤ, aeval v' q ≠ 0 ∧ aeval v q * aeval x f = aeval v p ∧ aeval v' q * aeval x' f = aeval v' p := by
    clear e
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add f f' a b =>
      obtain ⟨p, q, n, a1, a2⟩ := a
      obtain ⟨p', q', n', b1Impl, b2Impl⟩ := b
      exact ⟨p * q' + p' * q, q * q', by simp [n, n'], by simp only [map_add, map_mul, ← a1, ← b1Impl]; ring,
        by simp only [map_add, map_mul, ← a2, ← b2Impl]; ring⟩
    | mul_X f i a =>
      obtain ⟨p', q', n', b1Impl, b2Impl⟩ := q i
      obtain ⟨p, q, n, a1, a2⟩ := a
      exact ⟨p * p', q * q', by simp [n, n'], by simp only [map_mul, aeval_X, ← a1, ← b1Impl]; ring, by simp only [map_mul, aeval_X, ← a2, ← b2Impl]; ring⟩
  rw [e, mul_zero] at a
  exact (mul_eq_zero.1 (b.trans (h p a.symm))).resolve_left n
theorem ringHomEqCoeff (ψ : MvPolynomial τ ℤ →+* A) (x : τ' → A) (f : MvPolynomial (τ' ⊕ τ) ℤ) :
    eval₂ ψ x (sumAlgEquiv ℤ τ' τ f) = aeval (Sum.elim x fun t => ψ (X t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← coe_eval₂Hom]
  | add p q a b => rw [map_add, eval₂_add, a, b, map_add]
  | mul_X p i a => rw [map_mul, eval₂_mul, a, map_mul]; rcases i with i | i <;> simp
theorem specialisesElim [Algebra K L] {v : τ → K} {v' : τ → F} (h : Specialises v v') (u : matrixInProof_7 (N + 1) d → τ) {μ : matrixInProof_7 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (o : v (u μ) = 1) {w : Fin (N + 1) → L} {w' : Fin (N + 1) → F} (G : ∀ P : subringInProof_4 N K, aeval w P = 0 → inrGtEqMatrix (v ∘ u) ∣ P)
    (z : eval w' (inrGtEqMatrix (v' ∘ u)) = 0) : Specialises (Sum.elim w (algebraMap K L ∘ v)) (Sum.elim w' v') := fun f q => by
  let ε : MvPolynomial τ ℤ →+* K := (aeval v : _ →ₐ[ℤ] K).toRingHom
  let π := Ideal.Quotient.mk (RingHom.ker ε)
  let φ : _ →+* F := Ideal.Quotient.lift (RingHom.ker ε) (aeval v' : _ →ₐ[ℤ] F).toRingHom h
  have a : ∀ t, ε.kerLift (π (X t)) = v t := fun t => aeval_X v t
  have b : ∀ t, φ (π (X t)) = v' t := fun t => aeval_X v' t
  obtain ⟨Q, c⟩ := letIToAlgebra_2 _ K ε.kerLift N (inrGtEqMatrix fun m => π (X (u m))) (MvPolynomial.map π (sumAlgEquiv ℤ _ _ f)) _ ε.kerLift_injective
    ((coeffIdentity_142 _ e).trans (ε.kerLift_injective (by rw [a, o, map_one]))) (by
      rw [mvPolynomialIdentity_318, show ε.kerLift ∘ (fun m => π (X (u m))) = v ∘ u from funext fun m => a _]
      refine G _ ?_
      rw [aeval_def, eval₂_map, eval₂_map, ringHomEqCoeff, ← q]
      exact congrArg (fun t => aeval (Sum.elim w t) f) (funext fun t => congrArg (algebraMap K L) (a t)))
  have := congrArg (eval₂ φ w') c
  rw [eval₂_map, ringHomEqCoeff, eval₂_mul, ← eval_map, mvPolynomialIdentity_318, show φ ∘ (fun m => π (X (u m))) = v' ∘ u from funext fun m => b _, z, zero_mul] at this
  exact (congrArg (fun t => aeval (Sum.elim w' t) f) (funext b)).symm.trans this
theorem existsElimAlgebraicIndependent (a b : τ') (f : τ → τ') : ∃ Y : Option (Option τ) → τ', Y none = a ∧ Y (some none) = b ∧ ∀ l, Y (some (some l)) = f l :=
  ⟨fun o => o.elim a fun o => o.elim b f, rfl, rfl, fun _ => rfl⟩
variable [Algebra K L]
theorem algebraicIndependentAlgebraic_3 {c : τ → L} (i : AlgebraicIndependent K c) (s : Set τ) {f : τ' → τ} (j : f.Injective) (h : ∀ a, f a ∉ s) :
    AlgebraicIndependent (algebraicClosure (adjoin K (c '' s)) L) (c ∘ f) :=
  (IntermediateField.algebraicIndependent_adjoin_iff.2 ((i.adjoin_of_disjoint (s := s) (t := sᶜ) disjoint_compl_right).comp
    (fun a => ⟨f a, h a⟩) fun _ _ e => j (congrArg Subtype.val e))).algebraicClosure
theorem pNeNatDegree [IsAlgClosed L] {y : Fin N → L} (i : AlgebraicIndependent K y) (u : matrixInProof_7 (N + 1) d → K) {μ : matrixInProof_7 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (p : (μ 1 : ℕ) ≠ 0) (o : u μ = 1) : ∃ θ, aeval (Fin.cons θ y : Fin (N + 1) → L) (inrGtEqMatrix u) = 0 := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (aeval y : _ →ₐ[K] L).toRingHom i (finSuccEquiv K N (inrGtEqMatrix u)) fun z => by
    have := finSuccEquiv_coeff_coeff (finiteDimensionalAdjoin μ).tail.tail (inrGtEqMatrix u) ((finiteDimensionalAdjoin μ).tail 0)
    rw [Finsupp.cons_tail, coeffIdentity_142 _ e, o, Polynomial.coeff_eq_zero_of_degree_lt (z ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero p))] at this
    exact zero_ne_one this
  exact ⟨θ, (finSuccEquivEqAeval _ _).symm.trans h⟩
theorem trdegEqCardinal (K ι : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (y : ι → L), IsTranscendenceBasis K y :=
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial ι K)) (nonZeroDivisors (MvPolynomial ι K))
  ⟨AlgebraicClosure (FractionRing (MvPolynomial ι K)), _, inferInstance, _, _,
    ((IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp (A := FractionRing (MvPolynomial ι K))).algebraMap_comp⟩
variable [CharZero L]
theorem isAlgebraicInProof_8 [Finite τ] {y : τ → L} (i : AlgebraicIndependent ℚ y) {x : L} (h : AlgOfSize g y x) (m : ∀ t, ∃ a, algebraMap K L a = y t) :
    IsAlgebraic K x := by
  choose a m using m
  obtain rfl : y = algebraMap K L ∘ a := (funext m).symm
  obtain ⟨H, n, -, e⟩ := h
  refine ⟨(optionEquivLeft ℤ τ H).map (aeval a : _ →ₐ[ℤ] K).toRingHom, fun z => lead i n ?_, ?_⟩
  · rw [← polynomialIdentity_3, map_eq_zero]
    exact (Polynomial.coeff_map _ _).symm.trans (by rw [z]; rfl)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e, ← optionEquivLeftEqAeval_5]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext (polynomialIdentity_3 _ a))
def submoduleInProof_59 (q N : ℕ) : Fin (N + 1) → Option (Fin q ⊕ Fin N) := Fin.cons none fun p => some (.inr p)
theorem mvPolynomialEqZero {s q : ℕ} {c : Option (Fin q ⊕ Fin N) → L} {b : Fin s → L} (i : AlgebraicIndependent ℚ c)
    (a : ∀ l, AlgOfSize g (c ∘ fun t => some (.inl t)) (b l)) (u : matrixInProof_7 (N + 1) d → Fin s) {μ : matrixInProof_7 (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (z : eval (c ∘ submoduleInProof_59 q N) (inrGtEqMatrix (b ∘ u)) = 0) : b (u μ) = 0 := by
  have m : ∀ l, b l ∈ algebraicClosure (adjoin ℚ (c '' Set.range fun t => some (.inl t))) L := fun l => mem_algebraicClosure_iff.2
    (isAlgebraicInProof_8 (i.comp _ fun _ _ e => by simpa using e) (a l) fun t => ⟨⟨_, subset_adjoin _ _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩, rfl⟩)
  have := algebraicIndependent_iff.1 (algebraicIndependentAlgebraic_3 i (Set.range fun t => some (.inl t)) (f := submoduleInProof_59 q N) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ e => by
    simpa using e⟩) (Fin.cases (by simp [submoduleInProof_59]) (by simp [submoduleInProof_59]))) (inrGtEqMatrix fun m' => ⟨b (u m'), m _⟩) ((aevalEqEval_13 _ _).trans z)
  have o := coeffIdentity_142 (fun m' => (⟨b (u m'), m _⟩ : algebraicClosure _ L)) e
  rw [this] at o
  simpa using congrArg Subtype.val o.symm
theorem logHeightLeFinrank_2 {s q : ℕ} {β : Fin s → L} {S : Fin q → Fin s} (f : B.FamImpl g (β ∘ S) β) (u : matrixInProof_7 (N + 1) d → Fin s) {μ : matrixInProof_7 (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (o : β (u μ) = 1) {w : Fin (N + 1) → L} (z : eval w (inrGtEqMatrix (β ∘ u)) = 0) (h : N ≤ g) (h' : d ≤ g) :
    AlgOfSize (T 11 g) (Sum.elim (β ∘ S) fun p : Fin N => w p.succ) (w 0) := by
  refine exceptionalInProof_2 ?_ (cMFieldProperties 5 5 (C.monoLeSucc (a := T 5 g) (.add (j := 0) (.subInProof_2 le_rfl) .ackBound)))
  choose H H0 CoeffWeightedHomogeneousComponent expSym_6 using f.2.2
  have c := f.2.1
  have t := xBound_2 5 g
  have t' : 65536 ≤ T 5 g := containsSpecialLinear 5 g
  have ub := boundedDegree_13 (τ := Option (Fin q ⊕ Fin N) ⊕ Fin s) (.inr ∘ u) (.inl ∘ submoduleInProof_59 q N) h h'
  generalize T 5 g = G at t t' ub
  let ρ : Fin s → Option (Fin q) → Option (Fin q ⊕ Fin N) ⊕ Fin s := fun l o => o.elim (.inr l) fun t => .inl (some (.inl t))
  have k : ∀ (A : Type) [Field A] (c : Option (Fin q ⊕ Fin N) → A) (b : Fin s → A) l, aeval (Sum.elim c b) (rename (ρ l) (H l)) =
      aeval (fun o : Option (Fin q) => o.elim (b l) (c ∘ fun t => some (.inl t))) (H l) :=
    fun _ _ _ _ l => (aeval_rename _ _ _).trans (congrArg (aeval · (H l)) (funext (by rintro (_ | _) <;> rfl)))
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y : Option (Option (Fin s)) → MvPolynomial (Option (Fin q ⊕ Fin N) ⊕ Fin s) ℤ, Y none = X (.inr (u μ)) - 1 ∧
      Y (some none) = up (.inr ∘ u) (.inl ∘ submoduleInProof_59 q N) ∧ ∀ l, Y (some (some l)) = rename (ρ l) (H l) :=
    existsElimAlgebraicIndependent _ _ _
  obtain ⟨m, m0, submoduleInProof_8, toSubmoduleInProof_2⟩ := B.rel _ _ _ G G Y (by omega) (by
      rintro (_ | _ | l)
      exacts [y1Impl ▸ boundedDegree_10 (boundedDegree_17 (mvPolynomialBound_3 _) b1Impl) (by omega), y2 ▸ ub, hRLeY l ▸ boundedDegree_10 (boundedDegreeRename_3 (CoeffWeightedHomogeneousComponent l) _) t]) (by
      rintro Ω _ _ c ⟨b, r⟩ i
      have := mvPolynomialEqZero i (fun l => ⟨H l, H0 l, CoeffWeightedHomogeneousComponent l, by rw [← k, ← hRLeY]; exact r _⟩) u e ((aevalEqEval_14 (Sum.elim c b) (.inr ∘ u) (.inl ∘ submoduleInProof_59 q N)).symm.trans (y2 ▸ r _))
      simpa [y1Impl, this] using r none)
  refine ⟨m, m0, submoduleInProof_8, toSubmoduleInProof_2 L _ ⟨β, ?_⟩⟩
  rintro (_ | _ | l)
  · simp [y1Impl, o]
  · rw [y2, aevalEqEval_14]
    exact Eq.trans (congrArg (eval · _) (funext (Fin.cases rfl fun _ => rfl))) z
  · rw [hRLeY, k]; exact expSym_6 l

end
end SmallPointsDescentNumberField.M.P
