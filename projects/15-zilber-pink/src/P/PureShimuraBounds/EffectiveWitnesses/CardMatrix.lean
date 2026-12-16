import P.PureShimuraBounds.EffectiveWitnesses.SubringConditionMvPolynomial
import P.PureShimuraBounds.EffectiveWitnesses.IteratedExponentialBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition
open Matrix MvPowerSeries PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.MvPowerSeriesSliceCondition
open W (PowLePowRightOneLeTwoCondition)
open W.ConsInjectiveIffLinearIndependentTheory (mono aevalIff ackMembership mul mulEqSubmonoid inlMemInr natDegreeNeEval hzkImpl comapEqValuation)
open PureShimuraBounds (A ContainsSpecialLinearImpl)
open PureShimuraBounds.EffectiveWitnesses (sumEqZero_11 mulLeAdd_39 monotoneInProof_52 ackBound sq2Impl hAuxBnd lIdentity)

section
variable (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β]
def isRegularInProof : ℕ := Fintype.card ρ + (Fintype.card ρ * (Fintype.card (ρ × β) + Fintype.card ρ) + Fintype.card (ρ × α))
def cardMatrix : ℕ := Fintype.card (Option α) * (isRegularInProof ρ (Option α) β + Fintype.card (Option α))
theorem isRegularIff : ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, TrdegGeneralTypeCondition B (M i j)) → (∀ i j, TrdegGeneralTypeCondition B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, PowLePowRightOneLeTwoCondition (isRegularInProof ρ α β * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  rw [isRegularInProof]
  set r := Fintype.card ρ with hr
  intro B M M' B1Impl h h'
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', hslInProof, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := hzkImpl β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, hslInProof, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, PowLePowRightOneLeTwoCondition (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v hvImpl => by
    induction hvImpl using Submodule.span_induction with
    | mem v hvImpl => exact h v hvImpl
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => aevalIff⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, hvImpl, e⟩ := row i
    have := natDegreeNeEval (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (hvImpl.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have tendstoGtAtTop : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left B1Impl tendstoGtAtTop, mul_le_mul_of_nonneg_left B1Impl (mul_nonneg tendstoGtAtTop tendstoGtAtTop)]
  · obtain ⟨v, hvImpl, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, hvImpl.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine mvPolynomialAeval_74 (sp S _ (fun v hvImpl => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, hvImpl, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact mvPolynomialInProof_1022.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)
theorem iffMatrixCardMatrix : ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, TrdegGeneralTypeCondition B (M i j)) → (∀ i j, TrdegGeneralTypeCondition B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, TrdegGeneralTypeCondition (cardMatrix ρ α β * B) (x i) := by
  have h := isRegularIff ρ (Option α) β
  rw [cardMatrix]
  generalize isRegularInProof ρ (Option α) β = K at h ⊢
  set r := Fintype.card (Option α)
  intro B M M' x B1Impl a b c i
  obtain ⟨L, l1, l2Impl⟩ := h B M M' B1Impl a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := comapEqValuation (j := none) (hzkImpl _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((l2Impl _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine hsCard ⟨_, v0, v2 none, (c v).1 ((l2Impl v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have tendstoGtAtTop : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left B1Impl (mul_nonneg tendstoGtAtTop tendstoGtAtTop)]
variable {ρ α β}
theorem isRegularLePow {t : ℕ} (a : Fintype.card ρ ≤ t) (b : Fintype.card α ≤ t) (c : Fintype.card β ≤ t) : isRegularInProof ρ α β ≤ (t + 1) ^ 3 := by
  have := Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul a c) a)
  have := Nat.mul_le_mul a b
  simp only [isRegularInProof, Fintype.card_prod]
  nlinarith
end
theorem cardBound_125 (s : submoduleInProof_7) {d R : ℕ} (b : ContainsSpecialLinearImpl R) (n : s.s.N ≤ R) (l : d ≤ R) :
    isRegularInProof (SubmoduleSpanCondition_3 s d) (Fin s.s.N) (Fin d × matrixInProof_16 d) ≤ A 1 R ∧ cardMatrix (SubmoduleSpanCondition_3 s d ⊕ SubmoduleSpanCondition_3 s d) (Fin s.s.N) (Fin d × matrixInProof_16 d) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, -, addBound⟩ := hAuxBnd b
  have c1 : Fintype.card (matrixInProof_16 d) ≤ 2 ^ R ^ 3 := (Fintype.card_le_of_injective (fun ν i => (⟨ν.1 i, (Finsupp.le_degree i _).trans_lt ν.2⟩ : Fin 3))
    fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans (by simpa using sq2Impl b (by omega) (by omega))
  have n1 := (ackBound b le_rfl (show 10 ≤ R ^ 3 by have := lIdentity b; omega)).trans ((Nat.le_mul_of_pos_left _ four_pos).trans addBound)
  clear addBound
  generalize 2 ^ R ^ 3 = u at *
  have c2 : Fintype.card (SubmoduleSpanCondition_3 s d) ≤ u * u := (Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le (by omega))) c1)
  have c3Impl : Fintype.card (Fin d × matrixInProof_16 d) ≤ 2 * (u * u) := (Fintype.card_prod _ _).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le (show d ≤ u by omega)) c1).trans (by omega))
  have ofNatCond : Fintype.card (Option (Fin s.s.N)) ≤ 2 * (u * u) := by rw [Fintype.card_option, Fintype.card_fin]; nlinarith
  have ofNatCond_2 := isRegularLePow ((Fintype.card_sum (α := SubmoduleSpanCondition_3 s d) (β := SubmoduleSpanCondition_3 s d)).trans_le (by omega)) ofNatCond c3Impl
  replace n1 := ((Nat.pow_le_pow_left (show 2 * (u * u) + 1 ≤ (2 * u + 3) ^ 2 by nlinarith) 5).trans_eq (pow_mul _ _ _).symm).trans n1
  replace c2 := c2.trans (Nat.le_mul_of_pos_left _ two_pos)
  generalize 2 * (u * u) = t at *
  exact ⟨((isRegularLePow c2 (by rw [Fintype.card_option] at ofNatCond; omega) c3Impl).trans (Nat.pow_le_pow_right t.succ_pos (by omega))).trans n1,
    ((Nat.mul_le_mul ofNatCond (Nat.add_le_add ofNatCond_2 ofNatCond)).trans (by ring_nf; omega)).trans n1⟩
theorem matrixHK : PureShimuraBounds.EffectiveWitnesses.SubmoduleContainsSpecialLinear_6 := fun s R b smImpl hs => by
  have hc := fun d => sumEqZero_11 s d R b smImpl
  have hK := fun d => isRegularIff (SubmoduleSpanCondition_3 s d) (Fin s.s.N) (Fin d × matrixInProof_16 d)
  have hK' := fun d => iffMatrixCardMatrix (SubmoduleSpanCondition_3 s d ⊕ SubmoduleSpanCondition_3 s d) (Fin s.s.N) (Fin d × matrixInProof_16 d)
  refine ⟨A 3 R, monotoneInProof_52 R (by omega), fun X Λ q W Z logLeSubmodule hq hW hZImpl h0 inj f hW' => ?_⟩
  have n1 := cardBound_125 s b smImpl.1 (d := matrixIdentity_10 s Λ) (((Finite.card_subtype_le _).trans (Nat.card_fin _).le).trans smImpl.1)
  have n2Impl : 2 * A 1 R ≤ A 3 R := (mulLeAdd_39 1 R).trans (monotoneInProof_52 R (by omega))
  have injectiveNeSubmatrix : 1 ≤ X := by linarith
  have valuationLePow : ∀ k : ℕ, A 1 R + k ≤ A 3 R → k * X ^ A 1 R ≤ X ^ A 3 R := fun k h => by
    linarith [finrankEqSubmodule logLeSubmodule k (A 1 R), pow_le_pow_right₀ injectiveNeSubmatrix h]
  have t1 := fun a c => submoduleIff_61 (a := a) (c := c) hq hW (submoduleCondition_28 hZImpl) f
  have t2 := fun b => matrixMembership_21 (b := b) rfl hZImpl inj fun i => (h0 i).2
  obtain ⟨w1Impl, w2Impl⟩ := hc _ X W logLeSubmodule hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, l2Impl⟩ := hK _ _ _ _ (one_le_pow₀ injectiveNeSubmatrix) w1Impl w2Impl
    refine ⟨L, fun i j => oneNeZeroMono (mono (l1 i j) (valuationLePow _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← l2Impl, ← submoduleIff_43, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (existsSubmoduleEvalIdentity c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨z1Impl, z2Impl⟩ := hc _ X Z logLeSubmodule hZ'
  have q0 : TrdegGeneralTypeCondition (X ^ A 1 R) 0 := oneNeZeroMono aevalIff (by positivity)
  refine hsCard (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ injectiveNeSubmatrix) ?_ ?_ (fun u => ?_) i) (valuationLePow _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [w1Impl _ _, q0, q0, z1Impl _ _]
  · rintro (r | r) a
    exacts [w2Impl _ _, z2Impl _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← submoduleIff_43]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => evalEqZero_6 rfl hZImpl inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (existsSubmoduleEvalIdentity c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition
