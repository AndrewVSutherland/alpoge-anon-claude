module

public import P.ResidueConePoints.CoordinateUpdates.ConeIdentity
public import P.ResidueConePoints.CoordinateUpdates.EBound
public import P.ResidueConePoints.CoordinateUpdates.ZModGtIndep
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.ECoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [W.IsDense] in
theorem submoduleMatrix_79 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z Z') {y : W.M.F} (hy : IsFixedByStabilizer Z y) :
    IsFixedByStabilizer Z' y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem zInProof_2 {Γ Δ Θ : Type} {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {C : MixedSampleSpace → Θ} (h : IsDeterminedBy A B)
    (h' : IsDeterminedBy B C) : IsDeterminedBy A C :=
  fun ω ω' hω => h ω ω' (h' ω ω' hω)

def submoduleInProof_245 {G Θ : Type} [Zero G] (e : MixedSampleSpace → σ₁ → G) (Z₁ : MixedSampleSpace → Θ) (c : σ₁) : MixedSampleSpace → (σ₁ → G) × Θ :=
  fun ω => ((fun b' => if b' = c then 0 else e ω b'), Z₁ ω)

theorem indepGtSubmodule {G Θ : Type} [Fintype G] [Zero G] [Fintype Θ] {e : MixedSampleSpace → σ₁ → G} {Z₁ : MixedSampleSpace → Θ}
    (h : IsUniformLocal (pairVariables e Z₁)) (c : σ₁) : Indep (fun ω => e ω c) (submoduleInProof_245 e Z₁ c) := by
  classical
  let f : (σ₁ → G) × Θ → G × (({b' // b' ≠ c} → G) × Θ) := fun x => (x.1 c, (fun b => x.1 b, x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨g, θ⟩ ⟨g', θ'⟩ hgg
      simp only [f, Prod.mk.injEq] at hgg
      obtain ⟨h1, h2, h3⟩ := hgg
      refine Prod.ext (funext fun b => ?_) h3
      by_cases hb : b = c
      · subst hb; exact h1
      · exact congrFun h2 ⟨b, hb⟩
    · rintro ⟨a, g, θ⟩
      refine ⟨(fun b => if hb : b = c then a else g ⟨b, hb⟩, θ), ?_⟩
      refine Prod.ext (by simp [f]) (Prod.ext (funext fun b => by simp [f, b.2]) rfl)
  have hu : IsUniformLocal (pairVariables (fun ω => e ω c) (fun ω => ((fun b : {b' // b' ≠ c} => e ω b), Z₁ ω))) :=
    ExportDependsOnTheory.submoduleIndep h (Equiv.ofBijective f hf)
  have hi := (indepIff.1 hu).2.2
  refine Indep.mono hi (ExportDependsOnTheory.submoduleInjectiveSubmodule _) ?_
  intro ω ω' hω
  simp only [Prod.mk.injEq] at hω
  obtain ⟨h1, h2⟩ := hω
  simp only [submoduleInProof_245, Prod.mk.injEq]
  refine ⟨funext fun b' => ?_, h2⟩
  by_cases hb : b' = c
  · simp [hb]
  · simp only [hb, ite_false]; exact congrFun h1 ⟨b', hb⟩

omit [Fintype σ₁] in
theorem submoduleGt_30 {G Θ : Type} [Zero G] (e : MixedSampleSpace → σ₁ → G) (Z₁ : MixedSampleSpace → Θ) (c : σ₁) :
    IsDeterminedBy (pairVariables (fun ω => e ω c) (submoduleInProof_245 e Z₁ c)) (pairVariables e Z₁) ∧
      IsDeterminedBy (pairVariables e Z₁) (pairVariables (fun ω => e ω c) (submoduleInProof_245 e Z₁ c)) := by
  classical
  constructor
  · intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    show (e ω c, submoduleInProof_245 e Z₁ c ω) = (e ω' c, submoduleInProof_245 e Z₁ c ω')
    simp only [submoduleInProof_245, hω.1, hω.2]
  · intro ω ω' hω
    simp only [submoduleInProof_245, Prod.mk.injEq] at hω
    obtain ⟨h1, h2, h3⟩ := hω
    simp only [Prod.mk.injEq, h3, and_true]
    funext b'
    by_cases hb : b' = c
    · subst hb; exact h1
    · have := congrFun h2 b'; simpa [hb] using this

open Classical in
theorem indepLeCone_2 (hW : IooCondition) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card) (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14] (X : MixedSampleSpace → ZMod M) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14)
    (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T) (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (hV : V none = lieLeNorm X)
    (locInl : ∀ a, Loc (V (some (.inl a))) ∧ IsDeterminedBy (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ IsDeterminedBy (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (hE : SubmoduleCondition_2 τ E V) :
    ∃ (E' : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (Δ : Type) (Z : MixedSampleSpace → Δ), (IsUniformLocal fun ω α => E' α ω) ∧
      Indep (E' (some (.inr j))) Z ∧
      (∀ b' : σ₁, b' ≠ j → ∃ (Δ' : Type) (Z' : MixedSampleSpace → Δ'), Indep (E' (some (.inr b'))) Z' ∧
        IsDeterminedBy (pairVariables (E' (some (.inr b'))) Z') (pairVariables (E' (some (.inr j))) Z) ∧
        IsDeterminedBy (pairVariables (E' (some (.inr j))) Z) (pairVariables (E' (some (.inr b'))) Z')) ∧
      radius (Cone.subfieldInvFun N (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j))))) ^ 2 ≤
        radius (Cone.subfieldInvFun N (onePoint_5 (coneSubmoduleZMod S n b E' none (some (.inr j))))) ^ 2 +
          10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ∧
      radius (Cone.subfieldInvFun (insert OnePoint.infty N) (Function.update (onePoint_5 (coneSubmoduleZMod S n b E' none (some (.inr j))))
              OnePoint.infty (hi.toNNReal • entropyFiltration W (pairVariables (E' (some (.inr j))) Z)))) ^ 2 -
              10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) ≤
        radius (Cone.subfieldInvFun (insert OnePoint.infty N) (Function.update (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j))))
          OnePoint.infty (hi.toNNReal • entropyFiltration W T₁))) ^ 2 := by
  classical
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith
  set φ := binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) with hDerivativeIdentity_4
  have hφ : 0 ≤ φ := Real.sqrt_nonneg _
  clear_value φ
  have hInrGt_2 : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (fun ω => (0 : ℤ) * V (some (.inr j)) ω)) ω ≠
      lieLeNorm X ω + (0 : ℤ) * V (some (.inr j)) ω) ≤ τ := by
    rw [ExportDependsOnTheory.valueEqZero_26]
    · exact hτ
    · intro ω
      simp only [ne_eq, zero_mul, add_zero, not_not]
      unfold mvPolynomialPolynomial_2 lieLeNorm
      simp
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, aevalInProof_82, hArithmeticConditionEqBy, hE'', naturalInProof_47, hsh, hf1, hHf1Identity, -, -⟩ :=
    zModGtIndep j X T₀ T₁ hNormLeT V hV locInl hV₁ E hE 0 hInrGt_2
  set e : MixedSampleSpace → σ₁ → ZMod (p ^ n) := fun ω b' => E'' (some (.inr b')) ω with he
  have hC : IsUniformLocal (pairVariables e Z₁) := ExportDependsOnTheory.submoduleHASubmodule (ExportDependsOnTheory.submoduleHASubmodule naturalInProof_47)
  set IsIntegralSubgroupCondition : MixedSampleSpace → (Option (σ₀ ⊕ σ₁) → ZMod (p ^ n)) × ZMod M × carrierInProof_13 × carrierInProof_14 :=
    fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with hMem_26
  have hEInProof_8 : IsUniformLocal R₁ := ExportDependsOnTheory.submoduleHASubmodule (ExportDependsOnTheory.submoduleHASubmodule aevalInProof_82)
  have hByIdentity_246 : IsDeterminedBy R₁ (fun ω => (R₂ ω, R₀ ω, R₁ ω)) := by
    intro ω ω' h; simp only [Prod.mk.injEq] at h; exact h.2.2
  have hByIdentity_166 : IsDeterminedBy T₁ IsIntegralSubgroupCondition := by
    intro ω ω' h; simp only [hMem_26, Prod.mk.injEq] at h; exact h.2.2.2
  have argumentInProof_18 : Indep IsIntegralSubgroupCondition R₁ := Indep.mono hArithmeticConditionEqBy (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hByIdentity_246
  have hTR : Indep T₁ R₁ := Indep.mono hArithmeticConditionEqBy hByIdentity_166 hByIdentity_246
  have hLocIdentity_38 : Loc T₁ := Loc.rootSharpMordellConjecture argumentInProof_18.1 hByIdentity_166
  have hfix : ∀ v ∈ N, IsFixedByStabilizer IsIntegralSubgroupCondition (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j))) v) := by
    intro v hvImpl
    induction v using OnePoint.rec with
    | infty => exact absurd hvImpl hOnePointNotMemN
    | coe v0 =>
      show IsFixedByStabilizer IsIntegralSubgroupCondition (coneSubmoduleZMod S n b E none (some (.inr j)) (v0.val : ℤ))
      have hu := zModToFunGt (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (.inr j)) (by simp) hE.1
        (((v0.val : ℤ) : ZMod (p ^ n)))
      refine submoduleMatrix_79 ?_ (Cone.submoduleMatrix_15 S hb hu)
      intro ω ω' h
      simp only [hMem_26, Prod.mk.injEq] at h
      funext α
      simp only [submoduleZMod_3, Function.update_apply]
      split_ifs with hα
      · show E none ω + _ * E (some (.inr j)) ω = E none ω' + _ * E (some (.inr j)) ω'
        rw [congrFun h.1 none, congrFun h.1 (some (.inr j))]
      · exact congrFun h.1 α
  have logHeightInProof_10 : entropyFiltration W (pairVariables (E'' (some (.inr j))) (submoduleInProof_245 e Z₁ j)) = entropyFiltration W (pairVariables T₁ R₁) :=
    leAntisymmSetoidBoundEq (zInProof_2 (submoduleGt_30 e Z₁ j).1 hf1) (zInProof_2 hHf1Identity (submoduleGt_30 e Z₁ j).2)
  have hn0Impl : 0 ≤ (n : ℝ) * Real.log p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have cardExpIdentity : (Fintype.card σ₁ : ℝ) ≤ T := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective (fun b' => some (Sum.inr b'))
      (fun x y h => by simpa using h)
  have hLogLeS_2 : Real.log (Fintype.card (σ₁ → ZMod (p ^ n))) ≤ T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have : (Fintype.card σ₁ : ℝ) * (n * Real.log p) ≤ T * T :=
      mul_le_mul cardExpIdentity hn hn0Impl (by linarith)
    nlinarith
  have computableInProof_142 : H R₁ ≤ T ^ 2 := (logBound_3 hEInProof_8.1).trans hLogLeS_2
  have hPowEqBy_297 : H (pairVariables T₁ R₁) ≤ 2 * T ^ 2 := by
    have h1 := logBound_3 (Loc.evalEqZero hLocIdentity_38 hEInProof_8.1)
    have : Nonempty carrierInProof_14 := ⟨T₁ (Classical.arbitrary MixedSampleSpace)⟩
    have hpos : (0 : ℝ) < Fintype.card carrierInProof_14 := by exact_mod_cast Fintype.card_pos
    have injectivePos_2 : (0 : ℝ) < Fintype.card (σ₁ → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' injectivePos_2.ne'] at h1
    have h2 : Real.log (Fintype.card carrierInProof_14) ≤ T := by
      calc Real.log (Fintype.card carrierInProof_14) ≤ Real.log (Real.exp T) := Real.log_le_log hpos cardInProof_131
        _ = T := Real.log_exp T
    nlinarith
  have hu : radius (hi.toNNReal • entropyFiltration W (pairVariables T₁ R₁)) ≤ 2 * matrixInProof_20 * T := by
    rw [valuationIdentity_3]
    have hF : radius (entropyFiltration W (pairVariables T₁ R₁)) ≤ 2 * T := by
      have h1 := radius_sq_entropyFiltration_eq_entropy (W := W) (Loc.evalEqZero hLocIdentity_38 hEInProof_8.1)
      have h0 : 0 ≤ radius (entropyFiltration W (pairVariables T₁ R₁)) := dist_nonneg
      nlinarith
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi]
    have h0 : 0 ≤ radius (entropyFiltration W (pairVariables T₁ R₁)) := dist_nonneg
    nlinarith
  have hk0Impl : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hT2Impl : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hEDistinct : ∀ (s : ZMod (p ^ n)) α, eventProbability (fun ω => submoduleZMod_3 E'' none (some (.inr j)) s α ω ≠
      submoduleZMod_3 E none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ := by
    intro s α; simpa [ne_comm] using hsh s α
  refine ⟨E'', _, submoduleInProof_245 e Z₁ j, hE'', indepGtSubmodule hC j,
    fun b' _ => ⟨_, submoduleInProof_245 e Z₁ b', indepGtSubmodule hC b',
      zInProof_2 (submoduleGt_30 e Z₁ b').1 (submoduleGt_30 e Z₁ j).2,
      zInProof_2 (submoduleGt_30 e Z₁ j).1 (submoduleGt_30 e Z₁ b').2⟩, ?_, ?_⟩
  ·
    have h1 := coneBound_3 S j b hT hn hcard hb hMatrixBound_2 hMatrixNonneg_2 hτ hCardLeG E E'' hE.1 hE'' hsh N 0
      (by rw [show radius (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n),
        Function.update (onePoint_5 (coneSubmoduleZMod S n b E₀ none (some (.inr j)))) OnePoint.infty 0 =
          onePoint_5 (coneSubmoduleZMod S n b E₀ none (some (.inr j))) := fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1, ← hDerivativeIdentity_4] at h1
    have hB : 0 ≤ matrixInProof_20 ^ 2 := sq_nonneg _
    have s1 : matrixInProof_20 ^ 2 * T ^ 2 * φ ≤ matrixInProof_20 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2Impl hB) hφ
    have s3Impl : (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
    have hY : 0 ≤ matrixInProof_20 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ)) := by
      ring
    have e3Impl : 10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (matrixInProof_20 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [e3Impl]
    linarith
  ·
    rw [logHeightInProof_10]
    have h2 := coneBound_3 S j b hT hn hcard hb hMatrixBound_2 hMatrixNonneg_2 hτ hCardLeG E'' E hE'' hE.1 hEDistinct (insert OnePoint.infty N)
      _ hu
    rw [← hDerivativeIdentity_4, Finset.card_insert_of_notMem hOnePointNotMemN] at h2
    have h3 := coneIdentity_15 hOnePointNotMemN (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) hLocIdentity_38 hEInProof_8 argumentInProof_18 hTR
      hfix hByIdentity_166 hi.toNNReal
    have hhi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
    rw [hhi] at h3
    have h4 : hi ^ 2 * H R₁ ≤ matrixInProof_20 ^ 2 * T ^ 2 := by
      have : hi ^ 2 ≤ matrixInProof_20 ^ 2 := by nlinarith
      calc hi ^ 2 * H R₁ ≤ hi ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left computableInProof_142 (sq_nonneg _)
        _ ≤ matrixInProof_20 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * φ + matrixInProof_20 ^ 2 * T ^ 2 ≤
        10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ matrixInProof_20 ^ 2 := sq_nonneg _
      have hkkImpl : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 hk0Impl) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have e5 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA : 0 ≤ matrixInProof_20 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : matrixInProof_20 ^ 2 * T ^ 2 ≤ matrixInProof_20 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hT2Impl hB
      have s1 : matrixInProof_20 ^ 2 * T ^ 2 * φ ≤ matrixInProof_20 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right hkkImpl hA
      have s3Impl : (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg (by linarith) 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * φ + matrixInProof_20 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ)) + matrixInProof_20 ^ 2 * T ^ 2 := by ring
      have e3Impl : 10 ^ 3 * matrixInProof_20 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (matrixInProof_20 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 4 * φ)) := by ring
      have e4 : 2 * (N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (matrixInProof_20 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ matrixInProof_20 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg (by linarith) 4)
      rw [e2, e3Impl]
      rw [e4] at s2
      linarith
    push_cast at h2
    linarith

end ZeroFreeHalfPlane.ECoeToNNRealTheory
