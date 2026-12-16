import P.SiegelModularVarieties.TangentSpaceHeights.Hom
import P.SiegelModularVarieties.TangentSpaceHeights.LogHeightEventuallyLeNhds

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Height
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition (decreasingByInProof decreasingByNonneg decreasingByBound logIdentity_2)
variable {ι σ γ ν F : Type} [Fintype ι] [Fintype σ] [Field F] {X Y Z : ℕ} {z : ι → F} {I : σ → ι}
  {P : ι → MvPolynomial (Option σ) ℤ}

omit [Fintype ι] [Fintype σ] in
theorem HasDerivAtCondition.mono (h : HasDerivAtCondition X Z z I P) (l : X ≤ Y) : HasDerivAtCondition Y Z z I P := ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
omit [Fintype ι] in
theorem HasDerivAtCondition.map {K : Type} [Field K] (h : HasDerivAtCondition X Z z I P) (φ : F →+* K) : HasDerivAtCondition X Z (φ ∘ z) I P :=
  ⟨fun f s e => h.ind f s ((map_eq_zero φ).1 ((aevalIdentity_96 (v := 0) φ f).1.trans e)), h.sz,
    fun j => (aevalIdentity_96 (v := 0) φ _).1.symm.trans ((map_eq_zero φ).2 (h.root j)),
    fun j e => h.sep j ((map_eq_zero φ).1 ((aevalIdentity_96 (v := 0) φ _).1.trans e)), h.free⟩
theorem aevalIdentity_753 (δ : Derivation ℤ F F) (f : MvPolynomial ι ℤ) : δ (aeval z f) = natDegreeBound z (fun l => δ (z l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [polynomialIdentity_13]; simp
  | add p q hp hq => rw [map_add, map_add, matrixNegRight, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, mulEqEval, hp, aeval_X, polynomialEqZero]; rfl
theorem sumIdentity_426 (sep : ∀ j, aeval (z ∘ elimIdentity_3 I j) (pderiv none (P j)) ≠ 0) {v : ι → F}
    (h : ∀ j, natDegreeBound z v (rename (elimIdentity_3 I j) (P j)) = 0) (j : ι) : v j = ∑ s, v (I s) * fderivEqZero z I P s j := by
  simp only [fderivEqZero, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
  exact eq_div_of_mul_eq (sep j) (eq_neg_of_add_eq_zero_left ((renameEqAeval_2 v I j _).symm.trans (h j)))
omit [Fintype ι] [Fintype σ] in
theorem singleApplyEqCommEq [DecidableEq σ] (h : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)) (s t : σ) :
    fderivEqZero z I P s (I t) = if s = t then 1 else 0 := by
  by_cases e : s = t <;> simp [fderivEqZero, h, e, Pi.single_apply, eq_comm]

theorem isAlgClosedAlgebraicClosure_2 : SubfieldSubringCondition := by
  intro ι σ F _ _ _ _ Y Z z I P h hY m hZImpl
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, _, inferInstance, ⟨algebraMap _ _⟩⟩
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  obtain ⟨L, _, _, _, ζ, hT, a, b⟩ := aevalEqZero_8 (h.map φ) hY m hZImpl
  have e : ∀ f : MvPolynomial ι ℤ, aeval (φ ∘ z) f = 0 ↔ aeval z f = 0 := fun f => by
    rw [← (aevalIdentity_96 (v := 0) φ f).1, map_eq_zero]
  simp only [e] at a b
  have sep : ∀ j, aeval (ζ ∘ elimIdentity_3 I j) (pderiv none (P j)) ≠ 0 := fun j e => h.sep j (by
    rw [← aeval_rename] at e ⊢; exact a _ e)
  have key : ∀ v : ι → L, (∀ j, v j = ∑ s, v (I s) * fderivEqZero ζ I P s j) → ∀ f, aeval ζ f = 0 → natDegreeBound ζ v f = 0 := fun v hvImpl f e => by
    obtain ⟨δ, hδ⟩ := submoduleInProof_66.existsDerivation_5 _ L _ hT (v ∘ I)
    have : v = fun l => δ (ζ l) := funext fun j => by
      have := sumIdentity_426 sep (v := fun l => δ (ζ l)) (fun i => by
        rw [← aevalIdentity_753, b _ (submoduleRename (h.sz i) _) (by rw [aeval_rename, h.root]), map_zero]) j
      simp only [Function.comp_apply] at hδ
      simp only [hδ] at this
      rw [hvImpl j, this]
    rw [this, ← aevalIdentity_753, e, map_zero]
  refine ⟨{f | aeval ζ f = 0}, a, b, fun 𝒟 hMinpolyIdentity_4 f e => (aevalIdentity_210 _ _).trans
    (key _ (sumIdentity_426 sep fun j => (aevalIdentity_210 _ _).symm.trans (hMinpolyIdentity_4 j)) f e), fun s f e => ?_⟩
  have ev : ∀ (K : Type) [Field K] (y : ι → K), (∀ j, aeval (y ∘ elimIdentity_3 I j) (pderiv none (P j)) ≠ 0) →
      aeval y (natDegreeBound MvPolynomial.X (fun l => -rename (elimIdentity_3 I l) (pderiv (some s) (P l)) *
        ∏ i ∈ Finset.univ.erase l, rename (elimIdentity_3 I i) (pderiv none (P i))) f) =
      (∏ j, aeval (y ∘ elimIdentity_3 I j) (pderiv none (P j))) * natDegreeBound y (fderivEqZero y I P s) f := fun K _ y hy => by
    rw [aevalIdentity_210, natDegreeBound, natDegreeBound, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hy l
    simp only [map_mul, map_neg, map_prod, aeval_rename, fderivEqZero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    field_simp
  exact ⟨_, (ev L ζ sep).trans (mul_eq_zero_of_right _ (key _ (fun j => by simp [singleApplyEqCommEq h.free]) f e)), ev⟩

variable [CharZero F]

theorem HasDerivAtCondition.submoduleMembership_160 (h : HasDerivAtCondition Y Z z I P) (hY : ContainsSpecialLinearImpl Y) (m : Fintype.card ι ≤ Y) (hZImpl : iteratedTower 20 Y ≤ Z) (s : σ) :
    fderivEqZero z I P s ∈ submoduleInProof_186 Y z := fun f sf e => by
  obtain ⟨q, a, b, -, c⟩ := isAlgClosedAlgebraicClosure_2 _ _ _ _ _ _ _ _ h hY m hZImpl
  obtain ⟨f', h1, h2⟩ := c s f (b f sf e)
  exact (mul_eq_zero.1 ((h2 F z h.sep).symm.trans (a f' h1))).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => h.sep j)

theorem mvPolynomialInProof_2.valuationConditionIff [Fintype γ] (h : mvPolynomialInProof_2 X Y z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι) (I : Fin n → γ) (P : _) (Q : _),
    HasDerivAtCondition (iteratedTower 4 X) (iteratedTower 40 Y) z (Sum.elim J (c ∘ I)) P ∧ HasDerivAtCondition (iteratedTower 4 X) (iteratedTower 40 Y) (z ∘ c) I Q ∧
      ∀ a, ∃ v ∈ submoduleInProof_186 Y z, v ∘ Sum.elim J (c ∘ I) = a := by
  have l : X ≤ Y := (SiegelOptimalBounds.xBound 4 X).trans h.le
  obtain ⟨ρ, n, J, I, P, Q, a, b⟩ := ThetaHeightBounds.valuationConditionIff h.adjoinLeSubmodule (le_trans (by norm_num) h.factorialBound) (l.trans (SiegelOptimalBounds.xBound 40 Y)) c
  have e : X + X * X ≤ iteratedTower 4 X := (show Le 4 X (X + X * X) by with_reducible_and_instances repeat' first | exact .subInProof_2 le_rfl | exact .subInProof_2 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)) h.factorialBound
  refine ⟨ρ, n, J, I, P, Q, a.mono e, b.mono e, fun w => ⟨∑ s, w s • fderivEqZero z _ P s, Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ ((a.mono (e.trans h.le)).submoduleMembership_160 (h.factorialBound.mono l) (h.card.trans l)
      (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by norm_num) Y) s), funext fun t => ?_⟩⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, singleApplyEqCommEq a.free]
  simp

theorem mvPolynomialInProof_2.lift [Fintype γ] (h : mvPolynomialInProof_2 X Y z) (e : γ → ι) {w : γ → F} (hw : w ∈ submoduleInProof_186 (iteratedTower 4 X) (z ∘ e)) :
    ∃ v ∈ submoduleInProof_186 Y z, v ∘ e = w := by
  obtain ⟨ρ, n, J, I, P, Q, -, b, c⟩ := h.valuationConditionIff e
  obtain ⟨v, h1, h2⟩ := c (Sum.elim 0 (w ∘ I))
  exact ⟨v, h1, sub_eq_zero.1 (b.toPIdentity (sub_mem (submoduleMembership_36 (submoduleBound_17 h.le h1) e) hw)
    (funext fun s => sub_eq_zero.2 (congrFun h2 (.inr s))))⟩

theorem mvPolynomialInProof_2.elimMemSubmodule {Φ : Type} [Fintype γ] [Fintype ν] [Fintype Φ] {κ : γ → F} {x w : ν → F} {y : Φ → F}
    (h : mvPolynomialInProof_2 X Y (Sum.elim κ (Sum.elim x y))) (hw : w ∈ submoduleInProof_86 (iteratedTower 4 X) κ x) : ∃ φ, Sum.elim w φ ∈ submoduleInProof_86 Y κ (Sum.elim x y) := by
  obtain ⟨v, h1, h2⟩ := h.lift (Sum.map id .inl) (w := Sum.elim 0 w) (by rw [Sum.elim_comp_map]; exact hw)
  refine ⟨v ∘ .inr ∘ .inr, submoduleMembership_22.2 ?_⟩
  convert h1 using 1
  exact funext (Sum.rec (fun i => (congrFun h2 (.inl i)).symm) (Sum.rec (fun i => (congrFun h2 (.inr i)).symm) fun _ => rfl))

section
variable {k : snocLast} [NumberField k]
theorem finrankStrictBound_2 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem ht0Impl (x : ι → k) : 0 ≤ ht x := (logIdentity_2 x).symm ▸ Finset.sum_nonneg fun i _ => decreasingByNonneg _
theorem logIdentitySumMapLe (x : ι → k) {e : σ → ι} (h : Function.Injective e) : ht (x ∘ e) ≤ ht x := by
  rw [logIdentity_2, logIdentity_2]
  exact (Finset.sum_map Finset.univ ⟨e, h⟩ fun i => decreasingByInProof (x i)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => decreasingByNonneg _)
theorem elimEqAdd_6 (x : ι → k) (y : σ → k) : ht (Sum.elim x y) = ht x + ht y := by
  simp only [logIdentity_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem decreasingByLeCard {α : Type} (s : Finset α) (x : α → k) : decreasingByInProof (∑ a ∈ s, x a) ≤ s.card + ∑ a ∈ s, decreasingByInProof (x a) := by
  have := logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at this
  simp only [decreasingByInProof, ← Finset.sum_div]
  rw [div_le_iff₀ finrankStrictBound_2, add_mul, div_mul_cancel₀ _ finrankStrictBound_2.ne', mul_comm]
  exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) finrankStrictBound_2.le) _)
theorem mulLeftMulAssoc (x y : k) : decreasingByInProof (x * y) ≤ decreasingByInProof x + decreasingByInProof y :=
  (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrankStrictBound_2.le).trans_eq (add_div _ _ _)
theorem decreasingByLeB (n : ℤ) : decreasingByInProof (n : k) ≤ |(n : ℝ)| := by
  have : ∀ n : ℕ, decreasingByInProof (n : k) ≤ n := fun n => by simpa [decreasingByInProof] using decreasingByLeCard (Finset.range n) fun _ => (1 : k)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa [decreasingByInProof, logHeight₁_neg] using this n
theorem decreasingByLeCard_2 (t : σ → k) {f : MvPolynomial σ ℤ} (h : subringInProof_5 X f) :
    decreasingByInProof (aeval t f) ≤ ((X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) : ℕ) * (ht t + 1) := by
  obtain ⟨h1, h2⟩ := subgroupInProof_6.valuationEqOne_3 _ _ _ _ h
  have t0 := ht0Impl t
  rw [f.as_sum, map_sum]
  refine (decreasingByLeCard _ _).trans ((add_le_add_right (Finset.sum_le_card_nsmul _ _ (2 ^ X + X * ht t) fun μ hμ => ?_) _).trans ?_)
  · rw [aevalEqAlgebraMap_8, eq_intCast]
    refine (mulLeftMulAssoc _ _).trans (add_le_add ((decreasingByLeB _).trans (h2 μ)) ((OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition.decreasingByLeSum _).trans ?_))
    rw [logIdentity_2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [decreasingByInProof, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((monomial_le_degreeOf i hμ).trans
      (degreeOf_le_totalDegree f i)).trans h1)) (decreasingByNonneg _)
  · rw [nsmul_eq_mul, ← mul_one_add, Nat.cast_mul, mul_assoc]
    refine mul_le_mul (Nat.cast_le.2 (cardBound_8 h1)) ?_ (by positivity) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 ^ X * ht t + X := by positivity
    push_cast; nlinarith

theorem HasDerivAtCondition.ht {z : ι → k} (h : HasDerivAtCondition X Z z I P) (hX : ContainsSpecialLinearImpl X) (m : Fintype.card ι ≤ X) (m' : Fintype.card σ ≤ X) :
    ht z ≤ iteratedTower 12 X * (OptimalSubvarieties.ThetaGaloisOrbits.ht (z ∘ I) + 1) := by
  have t0 := ht0Impl (z ∘ I)
  obtain ⟨K, hK⟩ : ∃ K, K = (X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) := ⟨_, rfl⟩
  have b : Fintype.card ι * (X + X * (2 * K)) ≤ iteratedTower 12 X := (show Le 12 X _ by rw [hK]; with_reducible_and_instances repeat' first | exact .subInProof_2 le_rfl | exact .subInProof_2 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .mvPolynomialOfNat (by omega)) hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [logIdentity_2, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have c : ∀ i, decreasingByInProof (((U (P j)).map (mvPolynomialInProof_8 (z ∘ I))).coeff i) ≤ K * (OptimalSubvarieties.ThetaGaloisOrbits.ht (z ∘ I) + 1) := fun i => by
    rw [Polynomial.coeff_map, hK]; exact decreasingByLeCard_2 _ (submoduleCoeff (h.sz j) i)
  have r := (Polynomial.eval_map _ _).trans ((aevalEqEval_15 (z ∘ elimIdentity_3 I j) _).symm.trans (h.root j))
  have s := h.sep j
  rw [aevalEqEval_15, pderivEqPolynomial_2, ← Polynomial.eval_map, ← Polynomial.derivative_map] at s
  have d := (Polynomial.natDegree_map_le (f := mvPolynomialInProof_8 (z ∘ I))).trans (natDegreeLeD (h.sz j))
  change ((U (P j)).map (mvPolynomialInProof_8 (z ∘ I))).eval (z j) = 0 at r
  change (Polynomial.derivative ((U (P j)).map (mvPolynomialInProof_8 (z ∘ I)))).eval (z j) ≠ 0 at s
  generalize (U (P j)).map (mvPolynomialInProof_8 (z ∘ I)) = q at c r s d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := q.natDegree) fun e => s (by
    rw [Polynomial.derivative_of_natDegree_zero e, Polynomial.eval_zero])
  rw [Nat.succ_eq_add_one] at hn
  have analyticAtInProof : q.coeff (n + 1) ≠ 0 := hn ▸ Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at r
  have := div_le_div_of_nonneg_right (OptimalSubvarieties.ThetaGaloisOrbits.K.logHeightLeLog_2 (x := z j) (n := n) (c := fun i => (q.coeff (n + 1))⁻¹ * q.coeff i) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left r, mul_neg, inv_mul_cancel_left₀ analyticAtInProof, neg_add_cancel])) (finrankStrictBound_2 (k := k)).le
  rw [add_div, mul_div_cancel_right₀ _ finrankStrictBound_2.ne', Finset.sum_div] at this
  have e := Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ _ fun i _ => (mulLeftMulAssoc (q.coeff (n + 1))⁻¹ (q.coeff i)).trans
    (add_le_add ((congrArg (· / _) (logHeight₁_inv _)).trans_le (c (n + 1))) (c i))
  rw [Finset.card_range, nsmul_eq_mul] at e
  have n1 : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.2 (hn ▸ d)
  have a1 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ K * (OptimalSubvarieties.ThetaGaloisOrbits.ht (z ∘ I) + 1) by positivity)
  have a2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)))
  have a3 : 0 ≤ X * OptimalSubvarieties.ThetaGaloisOrbits.ht (z ∘ I) := by positivity
  refine (this.trans (add_le_add_right e _)).trans ?_
  push_cast at n1 a1 ⊢
  linarith

theorem mvPolynomialInProof_2.ht [Fintype γ] {z : ι → k} (h : mvPolynomialInProof_2 X Y z) (c : γ → ι) (h0 : ∀ v ∈ submoduleInProof_186 Y z, v ∘ c = 0 → v = 0) :
    ht z ≤ iteratedTower 16 X * (OptimalSubvarieties.ThetaGaloisOrbits.ht (z ∘ c) + 1) := by
  obtain ⟨ρ, n, J, I, P, Q, a, b, e⟩ := h.valuationConditionIff c
  have one : 1 ≤ iteratedTower 40 Y := le_trans (by norm_num) (((h.factorialBound.mapDomainEqDegree 4).mono h.le).mapDomainEqDegree 40)
  have m := h.card.trans (SiegelOptimalBounds.xBound 4 X)
  have := a.ht (h.factorialBound.mapDomainEqDegree 4) m ((Fintype.card_le_of_injective _ (injectiveInProof_55 a.ind one)).trans m)
  obtain ⟨v, h1, h2⟩ := e (Sum.elim 1 0)
  rw [h0 v h1 (b.toPIdentity (submoduleMembership_36 (submoduleBound_17 h.le h1) c) (funext fun s => congrFun h2 (.inr s)))] at h2
  have em : IsEmpty (Fin ρ) := ⟨fun i => zero_ne_one (congrFun h2 (.inl i))⟩
  rw [SiegelOptimalBounds.addIdentity_19, Sum.comp_elim, elimEqAdd_6, logIdentity_2 (z ∘ J), Finset.sum_of_isEmpty, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_left (logIdentitySumMapLe (z ∘ c) (injectiveInProof_55 b.ind one)) 1) (Nat.cast_nonneg _))
end

end MixedSiegelBounds.ThetaHeightBounds
