module
public import P.ResidueConePoints.CoordinateUpdates.ConeRange
public import P.ResidueConePoints.CoordinateUpdates.Submodule
public import P.ResidueConePoints.CoordinateUpdates.OnePointLeInsert
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.ResidueConePoints.CoordinateUpdates.ConeBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

set_option maxHeartbeats 800000 in
open Classical in
theorem indepLeCone (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hMatrixBound : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) (s : Option ℤ) (hs : onePointZMod_18 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (hZImpl : IsUniformLocal Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (hIABound : i ∉ A) (hMvPolynomialLeMax : j ∉ A) (infinitePlaceInProof : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : eventProbability (fun ω => submoduleZMod_31 E i j s ω ≠ infinitePlaceInProof (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, eventProbability (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ matrixInProof_20) :
    ∃ (E'' : I → MixedSampleSpace → ZMod (p ^ n)) (L L' : MixedSampleSpace → ZMod (p ^ n)) (Δ : Type) (Z' : MixedSampleSpace → Δ),
      (IsUniformLocal fun ω α => E'' α ω) ∧ MatrixCondition_2 (E'' i) (E'' j) (onePointZMod_18 p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (submoduleInProof_685 : MixedSampleSpace → Δ'), Indep (E'' α) submoduleInProof_685 ∧ IsDeterminedBy (pairVariables L Z') (pairVariables (E'' α) submoduleInProof_685) ∧
        IsDeterminedBy (pairVariables (E'' α) submoduleInProof_685) (pairVariables L Z')) ∧
      radius (Cone.subfieldInvFun N (onePoint_5 (coneSubmoduleZMod S n b E i j))) ^ 2 ≤
        radius (Cone.subfieldInvFun N (onePoint_5 (coneSubmoduleZMod S n b E'' i j))) ^ 2 +
          10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * binEntropyBound (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      radius (Cone.subfieldInvFun (insert (onePointZMod_18 p s) N) (Function.update (onePoint_5 (coneSubmoduleZMod S n b E'' i j))
              (onePointZMod_18 p s) (t • entropyFiltration W (pairVariables L Z')))) ^ 2 -
              10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * binEntropyBound (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        radius (Cone.subfieldInvFun (insert (onePointZMod_18 p s) N) (Function.update (onePoint_5 (coneSubmoduleZMod S n b E i j))
          (onePointZMod_18 p s) (t • entropyFiltration W Z))) ^ 2 := by
  classical
  have hT0Impl : 0 ≤ T := by linarith
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := le_trans t.2 ht
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ n), c = s.elim 0 fun s => (s : ZMod (p ^ n)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I, ℓ = s.elim j fun _ => i := ⟨_, rfl⟩
  obtain ⟨hMap_8, hDecIdentity⟩ : ∃ hMap_8 : I, hMap_8 = s.elim i fun _ => j := ⟨_, rfl⟩
  have hComapSubmoduleEqPolynomial := ENatCastValTheory.elimEqSubmoduleZMod hij E s
  have hfr := fun G : I → MixedSampleSpace → ZMod (p ^ n) => ENatCastValTheory.matrixConditionGtElim (p := p) hij G s
  have hcs := ENatCastValTheory.elimIdentity_31 (i := i) (j := j) s
  have hNeInProof := ENatCastValTheory.elimDistinct_3 hij s
  rw [← hc, ← hℓ] at hComapSubmoduleEqPolynomial
  rw [← hc] at hfr
  rw [← hℓ, ← hDecIdentity] at hcs hNeInProof
  simp only [← hℓ, ← hDecIdentity] at hfr
  set F : I → MixedSampleSpace → ZMod (p ^ n) := submoduleZMod_3 E i j c with hF
  have hFu : IsUniformLocal fun ω α => F α ω := zModToFunGt hij hE c
  have hExpEqExpLeExp_3 : ℓ ∉ A := by rcases hcs.1 with h | h <;> rw [h] <;> assumption
  have hEInProof_9 : hMap_8 ∉ A := by rcases hcs.2 with h | h <;> rw [h] <;> assumption
  have analyticAtInProof_74 : ∀ α ∈ A, F α = E α := fun α hα => by
    rw [hF]; funext ω; simp [submoduleZMod_3, Function.update_of_ne (fun h : α = i => hIABound (h ▸ hα))]
  set B : Finset I := insert ℓ A with hB
  have hMemInsertSelfIdentity_2 : ℓ ∈ B := Finset.mem_insert_self _ _
  have hByIdentity_241 : hMap_8 ∉ B := by
    rw [hB, Finset.mem_insert, not_or]; exact ⟨hNeInProof, hEInProof_9⟩
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem hExpEqExpLeExp_3
  have hasCompactSupportInProof_5 : A.card < Fintype.card I := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hIABound (h ▸ Finset.mem_univ i)⟩)
  have hCardIdentity_48 : ((A.card : ℝ) + 1) ≤ Fintype.card I := by exact_mod_cast hasCompactSupportInProof_5
  set x : ℝ := ((A.card : ℝ) + 1) * τ with hx
  have hx0 : 0 ≤ x := by positivity
  set E' : MixedSampleSpace → ({β // β ∈ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hEImpl
  set ValuationSubringOverCondition : MixedSampleSpace → ({β // β ∉ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRs
  have hP : IsUniformLocal (pairVariables E' ValuationSubringOverCondition) :=
    ExportDependsOnTheory.submoduleIndep hFu (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n))
  obtain ⟨hInfinitePlaceIdentity, hIndepIff_45, hIndepIff_37⟩ := indepIff.1 hP
  set κ' : Θ → ({β // β ∈ B} → ZMod (p ^ n)) := fun z β => if β.1 = ℓ then infinitePlaceInProof z else κ β.1 z with hκ'
  have hτ' : eventProbability (fun ω => E' ω ≠ κ' (Z ω)) ≤ x := by
    have himp : ∀ ω, ¬(F ℓ ω ≠ infinitePlaceInProof (Z ω)) → ¬(∃ α ∈ A, E α ω ≠ κ α (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2
      funext β
      by_cases hβ : β.1 = ℓ
      · simp only [hEImpl, hκ', if_pos hβ, hβ, h1]
      · have hSubringMembership_2 : β.1 ∈ A := (Finset.mem_insert.1 β.2).resolve_left hβ
        simp only [hEImpl, hκ', if_neg hβ, analyticAtInProof_74 _ hSubringMembership_2, h2 _ hSubringMembership_2]
    refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 himp).trans ?_
    · have h2 := ENatCastValTheory.sumBound_4 A fun α ω => E α ω ≠ κ α (Z ω)
      have h3 : ∑ α ∈ A, eventProbability (fun ω => E α ω ≠ κ α (Z ω)) ≤ A.card * τ := by
        simpa using Finset.sum_le_sum hA
      rw [hComapSubmoduleEqPolynomial]
      rw [hx]; linarith
  have hLocIdentity_37 : Loc (pairVariables (fun ω α => E α ω) Z) := Loc.evalEqZero hE.1 hZImpl.1
  obtain ⟨R, aevalInProof_82, hCastSuccIdentity_2⟩ := isRatLeSqrt ({β // β ∈ B} → ZMod (p ^ n)) hLocIdentity_37
  have argumentInProof_18 : Indep Z R := Indep.mono hCastSuccIdentity_2.symm (ExportDependsOnTheory.submoduleInjective_2 _ _) (ExportDependsOnTheory.submoduleInjectiveSubmodule R)
  obtain ⟨U, Z'', hCardEqCardLeUniv_2, hf1, hf2, hpU⟩ := eBound hZImpl aevalInProof_82 argumentInProof_18 κ' hInfinitePlaceIdentity hτ'
  obtain ⟨hUuImpl, hIndepIff_33, hIndepIff_25⟩ := indepIff.1 hCardEqCardLeUniv_2
  have hMulEqE : eventProbability (fun ω => U ω ≠ E' ω) ≤ 2 * x := by
    have himp : ∀ ω, ¬(U ω ≠ κ' (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) → ¬(U ω ≠ E' ω) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2; rw [h1, h2]
    exact (AbsSubLeExpectEqSumDivCardTheory.addBound_5 himp).trans (by linarith)
  obtain ⟨hEInProof_22, hEInProof_21, hEInProof_23, hEInProof_24⟩ :=
    AbsSubLeExpectEqSumDivCardTheory.indepDistinct (L := U) (L' := E') (V := ValuationSubringOverCondition) (E := ValuationSubringOverCondition) hUuImpl.1 hIndepIff_45.1 hIndepIff_45 hIndepIff_37.symm
  rw [ExportDependsOnTheory.valueEqZero_26 (A := fun ω => ValuationSubringOverCondition ω ≠ ValuationSubringOverCondition ω) fun ω h => h rfl, zero_add] at hEInProof_24
  set G : I → MixedSampleSpace → ZMod (p ^ n) := fun α ω => if h : α ∈ B then U ω ⟨α, h⟩ else hEInProof_22 ω ⟨α, h⟩ with hG
  have hIdealIdentityNotMem : IsUniformLocal fun ω α => G α ω :=
    ExportDependsOnTheory.submoduleIndep (indepIff.2 ⟨hUuImpl, hEInProof_21, hEInProof_23.symm⟩)
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n)).symm
  have errInProof_15 : eventProbability (fun ω => ∃ α, G α ω ≠ F α ω) ≤ 6 * x := by
    have himp : ∀ ω, ¬(U ω ≠ E' ω) → ¬(hEInProof_22 ω ≠ ValuationSubringOverCondition ω) → ¬(∃ α, G α ω ≠ F α ω) := by
      intro ω h1 h2 h3
      push_neg at h1 h2
      obtain ⟨α, hα⟩ := h3
      apply hα
      by_cases h : α ∈ B
      · simp only [hG, dif_pos h, h1, hEImpl]
      · simp only [hG, dif_neg h, h2, hRs]
    exact (AbsSubLeExpectEqSumDivCardTheory.addBound_5 himp).trans (by linarith)
  set E'' : I → MixedSampleSpace → ZMod (p ^ n) := submoduleZMod_3 G i j (-c) with hE''
  have hEIdentity_3 : IsUniformLocal fun ω α => E'' α ω := zModToFunGt hij hIdealIdentityNotMem (-c)
  have hptImpl : ∀ ω, (∀ α, G α ω = F α ω) → ∀ α, E'' α ω = E α ω := by
    intro ω h α
    rw [hE'', ENatCastValTheory.updateOfNeEq_2 h i j (-c) α, hF, ENatCastValTheory.updateOfNeEq E hij c α ω]
  have hclImpl : ∀ (s' : ZMod (p ^ n)) α, eventProbability (fun ω => submoduleZMod_3 E i j s' α ω ≠ submoduleZMod_3 E'' i j s' α ω) ≤
      8 * Fintype.card I * τ := by
    intro s' α
    refine (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h => ?_).trans (errInProof_15.trans ?_)
    · by_contra hc'
      push_neg at hc'
      exact h (ENatCastValTheory.updateOfNeEq_2 (fun β => (hptImpl ω hc' β).symm) i j s' α)
    · rw [hx]; nlinarith
  have hcl' : ∀ (s' : ZMod (p ^ n)) α, eventProbability (fun ω => submoduleZMod_3 E'' i j s' α ω ≠ submoduleZMod_3 E i j s' α ω) ≤
      8 * Fintype.card I * τ := fun s' α => by simpa [ne_comm] using hclImpl s' α
  have branchInProof_26 : ∀ β (h : β ∈ B), G β = fun ω => U ω ⟨β, h⟩ := fun β h => by
    funext ω; simp only [hG, dif_pos h]
  have hEEqMemInsertOfMem : ∀ α (hα : α ∈ A), E'' α = fun ω => U ω ⟨α, Finset.mem_insert_of_mem hα⟩ := fun α hα => by
    rw [← branchInProof_26 α, hE'']; funext ω
    simp [submoduleZMod_3, Function.update_of_ne (fun h : α = i => hIABound (h ▸ hα))]
  set Z' := ECoeToNNRealTheory.submoduleInProof_245 U Z'' ⟨ℓ, hMemInsertSelfIdentity_2⟩ with hZ'
  have hOneBound_39 := ECoeToNNRealTheory.submoduleGt_30 U Z'' (⟨ℓ, hMemInsertSelfIdentity_2⟩ : {β // β ∈ B})
  refine ⟨E'', G ℓ, G hMap_8, _, Z', hEIdentity_3, hfr G, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [branchInProof_26 ℓ hMemInsertSelfIdentity_2]; exact ECoeToNNRealTheory.indepGtSubmodule hCardEqCardLeUniv_2 _
  · have hHouseEqBy_2 := ECoeToNNRealTheory.submoduleGt_30 U Z'' (⟨α, Finset.mem_insert_of_mem hα⟩ : {β // β ∈ B})
    refine ⟨_, ECoeToNNRealTheory.submoduleInProof_245 U Z'' ⟨α, Finset.mem_insert_of_mem hα⟩, ?_, ?_, ?_⟩
    · rw [hEEqMemInsertOfMem α hα]; exact ECoeToNNRealTheory.indepGtSubmodule hCardEqCardLeUniv_2 _
    · rw [branchInProof_26 ℓ hMemInsertSelfIdentity_2, hEEqMemInsertOfMem α hα]; exact ECoeToNNRealTheory.zInProof_2 hOneBound_39.1 hHouseEqBy_2.2
    · rw [branchInProof_26 ℓ hMemInsertSelfIdentity_2, hEEqMemInsertOfMem α hα]; exact ECoeToNNRealTheory.zInProof_2 hHouseEqBy_2.1 hOneBound_39.2
  ·
    have h1 := ENatCastValTheory.coneBound_4 S b hij hT hn hcard hb hMatrixBound_2 hMatrixNonneg_2 hτ hCardLeG E E'' hE hEIdentity_3 hclImpl N OnePoint.infty 0
      (by rw [show radius (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : I → MixedSampleSpace → ZMod (p ^ n),
        Function.update (onePoint_5 (coneSubmoduleZMod S n b E₀ i j)) OnePoint.infty 0 = onePoint_5 (coneSubmoduleZMod S n b E₀ i j) :=
      fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1] at h1
    set φ := binEntropyBound (8 * Fintype.card I * τ) (3 * T ^ 2) with hDerivativeIdentity_4
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have hB : 0 ≤ matrixInProof_20 ^ 2 := sq_nonneg _
    have hT2Impl : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have s1 : matrixInProof_20 ^ 2 * T ^ 2 * φ ≤ matrixInProof_20 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2Impl hB) hφ
    have s3Impl : (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg hT0Impl 4)) hφ)
    have hY : 0 ≤ matrixInProof_20 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ)) := by
      ring
    have e3Impl : 10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (matrixInProof_20 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [e3Impl]
    linarith
  ·
    have hBcard : (Fintype.card {β // β ∈ B} : ℝ) ≤ T := by
      rw [Fintype.card_coe, hBc]; push_cast; linarith
    have hn0Impl : 0 ≤ (n : ℝ) * Real.log p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
    have hLogLeS_2 : Real.log (Fintype.card ({β // β ∈ B} → ZMod (p ^ n))) ≤ T ^ 2 := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have : (Fintype.card {β // β ∈ B} : ℝ) * (n * Real.log p) ≤ T * T :=
        mul_le_mul hBcard hn hn0Impl hT0Impl
      nlinarith
    have computableInProof_142 : H R ≤ T ^ 2 := (logBound_3 aevalInProof_82.1).trans hLogLeS_2
    have hPowEqBy_255 : H (pairVariables Z R) ≤ 3 * T ^ 2 := by
      have h1 := logBound_3 (Loc.evalEqZero hZImpl.1 aevalInProof_82.1)
      have : Nonempty Θ := ⟨Z (Classical.arbitrary MixedSampleSpace)⟩
      have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
      have injectivePos_2 : (0 : ℝ) < Fintype.card ({β // β ∈ B} → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' injectivePos_2.ne'] at h1
      have h2 : Real.log (Fintype.card Θ) ≤ 2 * T := by
        calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log hpos hΘ
          _ = 2 * T := Real.log_exp _
      nlinarith
    have hu : radius (t • entropyFiltration W (pairVariables Z R)) ≤ 2 * matrixInProof_20 * T := by
      rw [valuationIdentity_3]
      have hF : radius (entropyFiltration W (pairVariables Z R)) ≤ 2 * T := by
        have h1 := radius_sq_entropyFiltration_eq_entropy (W := W) (Loc.evalEqZero hZImpl.1 aevalInProof_82.1)
        have h0 : 0 ≤ radius (entropyFiltration W (pairVariables Z R)) := dist_nonneg
        nlinarith
      have h0 : 0 ≤ radius (entropyFiltration W (pairVariables Z R)) := dist_nonneg
      have ht0Impl : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hfix : ∀ v ∈ N, IsFixedByStabilizer (pairVariables (fun ω α => E α ω) Z) (onePoint_5 (coneSubmoduleZMod S n b E i j) v) := by
      intro v hvImpl
      induction v using OnePoint.rec with
      | infty => exact absurd hvImpl hOnePointNotMemN
      | coe v0 =>
        show IsFixedByStabilizer _ (coneSubmoduleZMod S n b E i j (v0.val : ℤ))
        have hu := zModToFunGt hij hE (((v0.val : ℤ) : ZMod (p ^ n)))
        refine ECoeToNNRealTheory.submoduleMatrix_79 ?_ (Cone.submoduleMatrix_15 S hb hu)
        intro ω ω' h
        have h1 := congrArg Prod.fst h
        funext α
        exact ENatCastValTheory.updateOfNeEq_2 (fun β => congrFun h1 β) i j _ α
    have h3 := ECoeToNNRealTheory.coneIdentity_15 hs (onePoint_5 (coneSubmoduleZMod S n b E i j)) hZImpl.1 aevalInProof_82 hCastSuccIdentity_2.symm argumentInProof_18 hfix
      (ExportDependsOnTheory.submoduleInjective_2 _ _) t
    have logHeightInProof_10 : entropyFiltration W (pairVariables (G ℓ) Z') = entropyFiltration W (pairVariables Z R) := by
      rw [branchInProof_26 ℓ hMemInsertSelfIdentity_2]
      exact leAntisymmSetoidBoundEq (ECoeToNNRealTheory.zInProof_2 hOneBound_39.1 hf1) (ECoeToNNRealTheory.zInProof_2 hf2 hOneBound_39.2)
    rw [logHeightInProof_10]
    have h2 := ENatCastValTheory.coneBound_4 S b hij hT hn hcard hb hMatrixBound_2 hMatrixNonneg_2 hτ hCardLeG E'' E hEIdentity_3 hE hcl' (insert (onePointZMod_18 p s) N)
      (onePointZMod_18 p s) _ hu
    rw [Finset.card_insert_of_notMem hs] at h2
    set φ := binEntropyBound (8 * Fintype.card I * τ) (3 * T ^ 2) with hDerivativeIdentity_4
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have h4 : (t : ℝ) ^ 2 * H R ≤ matrixInProof_20 ^ 2 * T ^ 2 := by
      have ht0Impl : (0 : ℝ) ≤ t := t.2
      have : (t : ℝ) ^ 2 ≤ matrixInProof_20 ^ 2 := pow_le_pow_left₀ ht0Impl ht 2
      calc (t : ℝ) ^ 2 * H R ≤ t ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left computableInProof_142 (sq_nonneg _)
        _ ≤ matrixInProof_20 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hk0Impl : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    have hT2Impl : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * φ + matrixInProof_20 ^ 2 * T ^ 2 ≤
        10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ matrixInProof_20 ^ 2 := sq_nonneg _
      have hkkImpl : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 hk0Impl) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have e5 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA' : 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : matrixInProof_20 ^ 2 * T ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hT2Impl hB
      have s1 : matrixInProof_20 ^ 2 * T ^ 2 * φ ≤ matrixInProof_20 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right hkkImpl hA'
      have s3Impl : (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg hT0Impl 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * φ + matrixInProof_20 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ)) + matrixInProof_20 ^ 2 * T ^ 2 := by ring
      have e3Impl : 10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (matrixInProof_20 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ)) := by ring
      have e4 : 2 * (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ matrixInProof_20 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg hT0Impl 4)
      rw [e2, e3Impl]
      rw [e4] at s2
      linarith
    push_cast at h2
    linarith

end ZeroFreeHalfPlane.Field
