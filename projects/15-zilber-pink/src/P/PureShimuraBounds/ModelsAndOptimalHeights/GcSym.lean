import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraVarieties.PolydiscPointCounting.Monotone
import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.MvPolynomialContainsSpecialLinear
open PureShimura PureShimuraBounds.K MvPolynomial PureShimura.AutomorphicForms.P PureShimura.AlgebraicCoordinates.K Function
open NeIffEvalMvPolynomialTheory (addSubgroupLam)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
section
variable {κ μ : Type} [Fintype μ] {N j d : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem smulSmulMulPow (h : polynomialMvPolynomial_6 Φ j x u) {s : ℂ} (s0 : s ≠ 0) : polynomialMvPolynomial_6 Φ j (s • x) (s ^ j • u) := fun t t0 => by
  rw [smul_smul, smul_smul, ← mul_pow]; exact h _ (mul_ne_zero t0 s0)
theorem oneNeZeroInjective (h : polynomialMvPolynomial_6 Φ j x u) : PrImpl Φ x u := by simpa using h 1 one_ne_zero
theorem injectiveInProof_258 (h : Injective u) {s : ℂ} (s0 : s ≠ 0) : Injective (s • u) := (smul_right_injective _ s0).comp h
variable [Fintype κ] [DecidableEq κ] [DecidableEq μ]
def idealInProof_3 (p : (subringInProof_17 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ)) : Prop := PrImpl (valuationLtOne_3 p.1) p.2.1 p.2.2
def mvPolynomialDistBound (Y : (κ → ℂ) → Prop) (j N : ℕ) (c : subringInProof_17 (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ x, Y x → ∃ u : Fin N → μ → ℂ, (∀ q q', u q = u q' → q = q') ∧ ∀ s : ℂ, s ≠ 0 → idealInProof_3 (c, s • x, s ^ j • u)
def subalgebraInProof_29 (Y : (κ → ℂ) → Prop) (j N : ℕ) (p : (subringInProof_17 (κ ⊕ Option μ) d → ℂ) × (subringInProof_17 (κ ⊕ Option μ) d → ℂ)) : Prop :=
  ∃ c : subringInProof_17 (κ ⊕ Option (μ ⊕ μ)) d → ℂ, mvPolynomialDistBound Y j N c ∧ ∀ x, Y x → ∀ w : Fin N → μ ⊕ μ → ℂ, idealInProof_3 (c, x, w) →
    idealInProof_3 (p.1, x, fun q a => w q (.inl a)) ∧ idealInProof_3 (p.2, x, fun q a => w q (.inr a))
variable (s : Sc) [FInProof intermediateFieldInProof_2 s] [mulIdentity s (Fintype.card κ) 2] [mulIdentity s d 2] [mulIdentity s N 2]
theorem mvPolynomialIdeal_8 [mulIdentity s (Fintype.card μ) 3] : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 40) (idealInProof_3 (κ := κ) (μ := μ) (N := N) (d := d)) := by
  have k : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 40) fun p : (subringInProof_17 (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ) => ∀ T : Option μ → ℂ,
      eval (Sum.elim p.2.1 T) (valuationLtOne_3 p.1) = ∏ q, (T none - ∑ a, T (some a) * p.2.2 q a) := aMembership_2 s 40
  intro _ p _ p' e h t₀ t
  exact k () p () p' e (fun T => (congrArg (fun z => eval (Sum.elim p.2.1 z) (valuationLtOne_3 p.1)) (funext fun o => by cases o <;> rfl)).trans
    (h (T none) fun a => T (some a))) fun o => o.elim t₀ t
variable {Y : (κ → ℂ) → Prop} (h : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 0) Y) [mulIdentity s j 2]
include h
theorem mvPolynomialInProof_537 [mulIdentity s (Fintype.card μ) 3] : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 50) (mvPolynomialDistBound (μ := μ) (d := d) Y j N) := by
  have := (logDet.subringLinearMap (s := s) h).comp
  have := (logDet.subringLinearMap (s := s) (mvPolynomialIdeal_8 (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold mvPolynomialDistBound
  exact aMembership_2 s 50
theorem mvPolynomialInProof_642 [n : mulIdentity s (Fintype.card μ) 2] : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 60) (subalgebraInProof_29 (μ := μ) (d := d) Y j N) := by
  have := (logDet.subringLinearMap (s := s) h).comp
  have := (logDet.subringLinearMap (s := s) (mvPolynomialInProof_537 (μ := μ ⊕ μ) (N := N) (j := j) (d := d) s h)).comp
  have := (logDet.subringLinearMap (s := s) (mvPolynomialIdeal_8 (κ := κ) (μ := μ ⊕ μ) (N := N) (d := d) s)).comp
  have : mulIdentity s (Fintype.card μ) 3 := ⟨n.le.trans s.up⟩
  have := (logDet.subringLinearMap (s := s) (mvPolynomialIdeal_8 (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold subalgebraInProof_29
  exact aMembership_2 s 60
end
variable {D : Dt} {M k N b : ℕ} {μ : Type} {u : MatrixMvPolynomialCondition D.n ℝ → Fin N → μ → ℂ} {γ : memPts D.n} (cn : AutomorphicForms.BasisAevalIdentityCondition)
include cn
theorem iffForallCongrExistsCongr (g : γ ∈ D.subMembership M) (i : Injective (u D.y₀)) {q a : Fin N} (h : SubgroupEquivSubmoduleCondition D k u γ q a) (q' : Fin N) : SubgroupEquivSubmoduleCondition D k u γ q q' ↔ a = q' :=
  ⟨fun e => i (smul_right_injective _ (pow_ne_zero k (valuationSubringValuation cn (canonicalHeightsMulNonneg g) mvPolynomialEqSum).1) ((h _ mvPolynomialEqSum).symm.trans (e _ mvPolynomialEqSum))), fun e => e ▸ h⟩
theorem existsEquivPerm_9 (ge : SubMembershipSubgroupCondition D M b) (h : ∀ γ ∈ D.subMembership M, subringMvPolynomial b γ → ∃ e : Equiv.Perm (Fin N), ∀ q, SubgroupEquivSubmoduleCondition D k u γ q (e q)) (g : γ ∈ D.subMembership M) :
    ∃ e : Equiv.Perm (Fin N), ∀ q, SubgroupEquivSubmoduleCondition D k u γ q (e q) :=
  (Subgroup.closure_induction'' (p := fun γ _ => γ ∈ D.subMembership M ∧ ∃ e : Equiv.Perm (Fin N), ∀ q, SubgroupEquivSubmoduleCondition D k u γ q (e q))
    (fun x m => ⟨m.1, h x m.1 m.2⟩) (fun x m => ⟨inv_mem m.1, h _ (inv_mem m.1) fun i j => (m.2 i j).symm⟩)
    ⟨one_mem _, .refl _, fun q y m => by rw [arithmeticActionEqEval, show AutomorphicForms.adjoinEqA D 1 = 1 from L.idealIdentityEqOne, castGtEqOne cn m, one_pow, one_smul]; rfl⟩
    (fun x z _ _ ⟨a, e, p⟩ ⟨a', e', p'⟩ => ⟨mul_mem a a', e.trans e', fun q y m => by
      rw [arithmeticActionIdentity, p q _ (arithmeticActionMembership (canonicalHeightsMulNonneg a') m), p' _ y m, smul_smul, ← mul_pow, mulIdentity_14, (valuationSubringValuation cn (canonicalHeightsMulNonneg a') m).2.1]; rfl⟩) (ge.1 g)).2

omit cn
theorem cardDistinct (valueEqZero_11 : FinrankSubmoduleCondition) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (factorialBoundIdentity : ContainsSpecialLinearImpl b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (supportEqUpdate : ElimCardValuationSubringCondition b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → subringInProof_17 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, mvPolynomialDistBound Y j N (a i)) →
      ∃ i l, i ≠ l ∧ subalgebraInProof_29 Y j N (a i, a l)) {a : subringInProof_17 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : mvPolynomialDistBound Y j N a) :
    ∃ a', mvPolynomialDistBound Y j N a' ∧ matrixInProof_9 (A 20 b) (valuationLtOne_3 a') ∧ (subalgebraInProof_29 Y j N (a, a') ∨ subalgebraInProof_29 Y j N (a', a)) := by
  have e0 : (cardGt factorialBoundIdentity).mvPolynomialInProof_3 0 = b := rfl
  have nn : ∀ a i, a ≤ b → mulIdentity (cardGt factorialBoundIdentity) a i := fun a i h => ⟨(h.trans e0.ge).trans (cardGt factorialBoundIdentity).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : mulIdentity (cardGt factorialBoundIdentity) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨subgroupEquivEval _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : mulIdentity (cardGt factorialBoundIdentity) c 9 := ⟨t1.trans (subgroupEquivEval _ _ _)⟩
  have l1 : Fintype.card (subringInProof_17 (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := containsSpecialLinearIntermediate factorialBoundIdentity _
  have l2Impl : N.factorial ^ c ≤ A 1 b := containsSpecialLinearIntermediate factorialBoundIdentity _
  have expLeNorm : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := containsSpecialLinearIntermediate factorialBoundIdentity _
  have d0 : ElimCardValuationSubringCondition ((cardGt factorialBoundIdentity).mvPolynomialInProof_3 0) Y := P.eqvAddSubmonoid supportEqUpdate e0.ge
  have d2 := P.eqvAddSubmonoid (mvPolynomialInProof_642 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (cardGt factorialBoundIdentity) d0) (cardGtMvPolynomial factorialBoundIdentity 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.eqvAddSubmonoid (mvPolynomialInProof_537 (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (cardGt factorialBoundIdentity) d0) (cardGtMvPolynomial factorialBoundIdentity 50)
  obtain ⟨a', p, q, e⟩ := valueEqZero_11 _ (A 1 b) _ (mvPolynomialDistBound Y j N) (subalgebraInProof_29 Y j N) (factorialBoundIdentity.trans (P.rBound_3 1 b)) l1 l2Impl d1 d2 h a g
  exact ⟨a', p, matrixInProof_211 (fun i => AckLeAckLtAckRightTheory.subringMono (q (i, ())) ((CanonicalModels.addIdentity_20 9 1 b).trans_le (CanonicalModels.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b))) (expLeNorm.trans (CanonicalModels.monotoneIterateOfIdLeLtAckRightLe_2 (by omega) b)), e⟩
variable {r j d m : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {ν : Type} [Fintype ν] [DecidableEq ν] (W : mvPolynomialInProof_2.submoduleInProof_3 D M θ k)
theorem y1Impl {y} (hy : y ∈ D.X) : θ y ∈ addSubgroupLam D.X θ := ⟨y, hy, 1, one_ne_zero, (one_smul _ _).symm⟩
include W
theorem aevalEqCoeff (sym : SubmoduleMvPolynomialCondition_2) {v : _ → Fin N → ν → ℂ} (s : submoduleInProof_7 D M (k * j) v) (i : ∀ y ∈ D.X, Injective (v y)) :
    ∃ c : subringInProof_17 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ, mvPolynomialDistBound (· ∈ addSubgroupLam D.X θ) j N c ∧ ∀ y ∈ D.X, polynomialMvPolynomial_6 (valuationLtOne_3 c) j (θ y) (v y) := by
  obtain ⟨Φ, d, h⟩ := sym D M k _ _ θ j N v W s
  obtain ⟨c, rfl⟩ : ∃ c : subringInProof_17 _ (N * (j + 1)) → ℂ, valuationLtOne_3 c = Φ := ⟨_, subringEqP d⟩
  refine ⟨c, ?_, h⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩
  exact ⟨_, fun _ _ e => injectiveInProof_258 (i y hy) (pow_ne_zero j t0) e, fun s s0 => smulSmulMulPow (h y hy) t0 s s0⟩
variable (ballEval : PolynomialMvPowerSeriesCondition) (n0 : ∀ y ∈ D.X, θ y ≠ 0)
include ballEval n0
theorem b0Impl {c : subringInProof_17 (Fin r ⊕ Option ν) d → ℂ} (h : mvPolynomialDistBound (· ∈ addSubgroupLam D.X θ) j N c) :
    ∃ v : _ → Fin N → ν → ℂ, submoduleInProof_7 D M (k * j) v ∧ (∀ y ∈ D.X, Injective (v y)) ∧ subringMvPolynomial_3 (valuationLtOne_3 c) D v θ j :=
  ballEval D M k _ _ θ j N (valuationLtOne_3 c) (fun i => mul_one k ▸ (W.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩) fun y hy =>
    ⟨n0 y hy, (h _ (y1Impl hy)).imp fun _ a => ⟨fun _ _ => a.1 _ _, a.2⟩⟩
variable (pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, PrImpl Φ x u → Injective u →
  ∀ u', PrImpl Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e)
include cn pm
theorem logPos_2 (sym : SubmoduleMvPolynomialCondition_2) (ge : SubMembershipSubgroupCondition D M b) {T : Finset (memPts D.n)} (t2 : ∀ g, g ∈ T ↔ subringMvPolynomial b g)
    (a : Fin (N.factorial ^ T.card + 1) → subringInProof_17 (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ) (ha : ∀ i, mvPolynomialDistBound (· ∈ addSubgroupLam D.X θ) j N (a i)) :
    ∃ i l, i ≠ l ∧ subalgebraInProof_29 (· ∈ addSubgroupLam D.X θ) j N (a i, a l) := by
  choose v v1 v2 v3 using fun i => b0Impl W ballEval n0 (ha i)
  choose! e he using fun i => (v1 i).2
  obtain ⟨i, i', ne, q⟩ : ∃ i i', i ≠ i' ∧ (fun γ : T => e i γ) = fun γ : T => e i' γ := by
    classical exact Fintype.exists_ne_map_eq_of_card_lt _ (by simp [Fintype.card_perm])
  have idealInProof_6 : ∀ y ∈ D.X, Injective fun q => Sum.elim (v i y q) (v i' y q) := fun y hy _ _ h => v2 i y hy (funext fun a => congrFun h (.inl a))
  obtain ⟨c, g, p⟩ := aevalEqCoeff W sym (v := fun y q => Sum.elim (v i y q) (v i' y q)) ⟨fun q => Sum.rec ((v1 i).1 q) ((v1 i').1 q), fun γ =>
    existsEquivPerm_9 cn ge fun γ g s => ⟨e i γ, fun t y hy => by
      have := he i' γ g t y hy
      rw [← show e i γ = e i' γ from congrFun q ⟨γ, (t2 γ).2 s⟩] at this
      exact funext (Sum.rec (congrFun (he i γ g t y hy)) (congrFun this))⟩⟩ idealInProof_6
  refine ⟨i, i', ne, c, g, ?_⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩ w h
  have z := pow_ne_zero j t0
  obtain ⟨f, rfl⟩ := (pm (p y hy t t0) (injectiveInProof_258 (idealInProof_6 y hy) z) w).1 h
  exact ⟨(pm ((v3 i).1 y hy t t0) (injectiveInProof_258 (v2 i y hy) z) _).2 ⟨f, rfl⟩, (pm ((v3 i').1 y hy t t0) (injectiveInProof_258 (v2 i' y hy) z) _).2 ⟨f, rfl⟩⟩
theorem fin (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) {u : _ → Fin N → Fin m → ℂ} {Γ o} (comapIffValuation : submonoidEnd_2 D M (k * j) u Γ o) {Φ₀ Φ} (p₀ : ∀ y ∈ D.X, polynomialMvPolynomial_6 Φ₀ j (θ y) (u y))
    (gc : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ PrImpl Φ (θ y) v) (g g' : Fin m → ν) {c : subringInProof_17 (Fin r ⊕ Option ν) d → ℂ}
    (gc' : mvPolynomialDistBound (· ∈ addSubgroupLam D.X θ) j N c) (h : ∀ x ∈ addSubgroupLam D.X θ, ∀ w : Fin N → ν → ℂ, PrImpl (valuationLtOne_3 c) x w →
      PrImpl Φ₀ x (fun q => w q ∘ g) ∧ PrImpl Φ x fun q => w q ∘ g') : ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', submonoidEnd_2 D M (k * j) u' Γ o' ∧ subringMvPolynomial_3 Φ D u' θ j := by
  obtain ⟨sh, inj, le, st, tr⟩ := comapIffValuation
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, ch⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  obtain ⟨w, ⟨w1Impl, w2Impl⟩, -, submoduleExpSym, C, submoduleInProof_20⟩ := b0Impl W ballEval n0 gc'
  obtain ⟨y₀, m₀, matrixVandermondeEq⟩ := ch.matrixVandermondeEq (fun (p : Fin N × Fin N × Fin m) y => w y p.1 (g p.2.2) - u y p.2.1 p.2.2) fun p =>
    (submoduleInProof_44 D).sub_mem (w1Impl _ _).1 (sh.1 _ _).1
  obtain ⟨f, hf⟩ := (pm (oneNeZeroInjective (p₀ y₀ m₀)) (inj y₀ m₀) _).1 (h _ (y1Impl m₀) _ (oneNeZeroInjective (submoduleExpSym y₀ m₀))).1
  replace hf : ∀ y ∈ D.X, ∀ q, u y (f q) = w y q ∘ g := fun y hy q => funext fun a =>
    (sub_eq_zero.1 (matrixVandermondeEq (q, f q, a) (sub_eq_zero.2 (congrFun (congrFun hf q) a)) y hy)).symm
  have i' : ∀ y ∈ D.X, Injective fun q => w y q ∘ g' := fun y hy => by
    obtain ⟨v, a1, a2⟩ := gc y hy
    obtain ⟨f', a3⟩ := (pm a2 a1 _).1 (h _ (y1Impl hy) _ (oneNeZeroInjective (submoduleExpSym y hy))).2
    rw [a3]
    exact a1.comp f'.injective
  have mv : ∀ {γ q q'}, SubgroupEquivSubmoduleCondition D (k * j) w γ q q' → SubgroupEquivSubmoduleCondition D (k * j) (fun y q => w y q ∘ g') γ q q' := fun p y hy => congrArg (· ∘ g') (p y hy)
  have key : ∀ γ ∈ D.subMembership M, ∀ q q', SubgroupEquivSubmoduleCondition D (k * j) u γ (f q) (f q') ↔ SubgroupEquivSubmoduleCondition D (k * j) (fun y q => w y q ∘ g') γ q q' := fun γ a q q' => by
    obtain ⟨e, p⟩ := w2Impl γ a
    have t : SubgroupEquivSubmoduleCondition D (k * j) u γ (f q) (f (e q)) := fun y hy => by rw [hf y hy, hf _ (arithmeticActionMembership (canonicalHeightsMulNonneg a) hy), p q y hy]; rfl
    exact (iffForallCongrExistsCongr cn a (inj _ mvPolynomialEqSum) t _).trans (f.injective.eq_iff.trans (iffForallCongrExistsCongr cn a (i' _ mvPolynomialEqSum) (mv (p q)) _).symm)
  obtain ⟨o, rfl⟩ := f.surjective o
  refine ⟨fun y q => w y q ∘ g', o, ⟨⟨fun q a => w1Impl q _, fun γ a => (w2Impl γ a).imp fun _ p q => mv (p q)⟩, i', le,
    fun γ a => (st γ a).trans (key γ a _ _), fun q => (tr (f q)).imp fun γ p => ⟨p.1, (key γ p.1 _ _).1 p.2⟩⟩,
    fun y hy t t0 => (h _ ⟨y, hy, t, t0, rfl⟩ _ (submoduleExpSym y hy t t0)).2, C, fun y hy => le_trans ?_ (submoduleInProof_20 y hy)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => (pi_norm_comp_le _ _).trans (norm_le_pi_norm _ q)
attribute [local irreducible] valuationLtOne_3 A
theorem expLeS (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) {u : _ → Fin N → Fin m → ℂ} {Γ o} (comapIffValuation : submonoidEnd_2 D M (k * j) u Γ o) {c₀ c : subringInProof_17 (Fin r ⊕ Option (Fin m)) d → ℂ}
    (p₀ : ∀ y ∈ D.X, polynomialMvPolynomial_6 (valuationLtOne_3 c₀) j (θ y) (u y)) (gc : mvPolynomialDistBound (· ∈ addSubgroupLam D.X θ) j N c)
    (e : subalgebraInProof_29 (· ∈ addSubgroupLam D.X θ) j N (c₀, c) ∨ subalgebraInProof_29 (· ∈ addSubgroupLam D.X θ) j N (c, c₀)) :
    ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', submonoidEnd_2 D M (k * j) u' Γ o' ∧ subringMvPolynomial_3 (valuationLtOne_3 c) D u' θ j := by
  have g : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ PrImpl (valuationLtOne_3 c) (θ y) v := fun y hy => by
    obtain ⟨v, a, a'⟩ := gc _ (y1Impl hy)
    exact ⟨v, fun _ _ => a _ _, oneNeZeroInjective (j := j) fun s s0 => a' s s0⟩
  obtain ⟨c', a, h⟩ | ⟨c', a, h⟩ := e
  · exact fin cn W ballEval n0 @pm colIdentity comapIffValuation p₀ g Sum.inl Sum.inr (c := c') a fun x i w p => ⟨(h x i w p).1, (h x i w p).2⟩
  · exact fin cn W ballEval n0 @pm colIdentity comapIffValuation p₀ g Sum.inr Sum.inl (c := c') a fun x i w p => ⟨(h x i w p).2, (h x i w p).1⟩
theorem existsMvPolynomialMatrix (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (sym : SubmoduleMvPolynomialCondition_2) (valueEqZero_11 : FinrankSubmoduleCondition) {u : _ → Fin N → Fin m → ℂ} {Γ o} (factorialBoundIdentity : ContainsSpecialLinearImpl b) (l : D.n + r + j + N + m ≤ b)
    (ge : SubMembershipSubgroupCondition D M b) (supportEqUpdate : ElimCardValuationSubringCondition b (· ∈ addSubgroupLam D.X θ)) (comapIffValuation : submonoidEnd_2 D M (k * j) u Γ o) : ∃ (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ)
      (u' : _ → Fin N → Fin m → ℂ), ∃ o', matrixInProof_9 (A 20 b) Φ ∧ submonoidEnd_2 D M (k * j) u' Γ o' ∧ subringMvPolynomial_3 Φ D u' θ j := by
  obtain ⟨c₀, g₀, p₀⟩ := aevalEqCoeff W sym comapIffValuation.1 comapIffValuation.2.1
  obtain ⟨T, t1, t2⟩ := AppendBijTheory.cardIff D.n b
  have subringInProof_22 := logPos_2 (j := j) (ν := Fin m) cn W ballEval n0 @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := cardDistinct (Y := (· ∈ addSubgroupLam D.X θ)) valueEqZero_11 factorialBoundIdentity l t1 supportEqUpdate subringInProof_22 g₀
  obtain ⟨u', o', h⟩ := expLeS cn W ballEval n0 @pm colIdentity comapIffValuation p₀ gc e
  exact ⟨valuationLtOne_3 c, u', o', al, h⟩
omit W n0 pm
theorem castInProof_11 (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (sym : SubmoduleMvPolynomialCondition_2) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (valueEqZero_11 : FinrankSubmoduleCondition) : SubmoduleAevalConditionCondition := by
  intro D M k r θ _ _ _ B W j N m u Γ o b
  exact existsMvPolynomialMatrix cn W ballEval B.model.ne (fun h i => ((aevalEqPolynomial _ _ _ _ _ _ h).2.1 i).2) colIdentity sym valueEqZero_11

end PureShimuraBounds.SepSmulRightInjectiveTheory.MvPolynomialContainsSpecialLinear
