module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.DivisorialModels.PairBasis

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials.Dual
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
  Arithmetic.ExplicitHeights Arithmetic.DivisorialModels
open Arithmetic.ExplicitHeights.LiftLangCondition (pairInProof_3 matrixDetEqPair pairGtPow algOfSize)

theorem injectiveInjective_4 (hS : DivisorialModels.PairFilterLogUpdateCommData) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : AlgebraicIndependentAlgOfSize g P T) : IsTranscendenceBasisCondition (g + 1) P T := by
  have hinj : Function.Injective T := fun i j h => hP.2.1.injective (congrArg P.x h)
  have hn : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hinj
  have hM : P.M + 1 ≤ g + 1 := by have := hP.1; omega
  refine ⟨(hS P.K P.n (P.x ∘ T)).1 (g + 1) ⟨hP.2.1, by omega, P.M + 1, hM, P.x,
    fun b => algOfSize (Nat.le_succ g) (hP.2.2.1 b), P.hIntermediateFieldEqTop⟩, by omega, hM⟩

theorem hunitMulEqZeroOfLeft {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (hjacImpl : ∀ u : Fin P.n → P.K, P.matrixDet u = (pairInProof_3 P b).matrixDet u * δ)
    (h : ValuationSubringIsDivisorial P m k f) : ValuationSubringIsDivisorial (pairInProof_3 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have hJImpl := hjacImpl u
  refine ⟨u, fun h0 => hu (by rw [hJImpl]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (pairInProof_3 P b).matrixDet u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (pairInProof_3 P b).matrixDet u ^ m) = f / (P.x c ^ k * P.matrixDet u ^ m) := by
    rw [hJImpl]
    ring
  rw [e]
  exact hmem

theorem jLeFinrank (hS : DivisorialModels.PairFilterLogUpdateCommData) {s : ℕ → ℕ} {N : ℕ → ℕ+} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (errInProof_16 : SpaceBallCondition s N e err) {g m k r : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K}
    (hB : QuotOfSizeMatrixDetCondition g P T m k f) (hF : ∀ i, ValuationSubringIsDivisorial P m k (f i)) (F : Type) [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨
      ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K) (z : PointImpl P.K F), δ ≠ 0 ∧
        IsTranscendenceBasisCondition (g + 1) (pairInProof_3 P b) T ∧ HeightBounds.ArithmeticEffectiveFormCondition (pairInProof_3 P b) T ∧
        QuotOfSizeMatrixDetCondition g (pairInProof_3 P b) T m k (fun i => f i / δ ^ m) ∧
        (∀ i, ValuationSubringIsDivisorial (pairInProof_3 P b) m k (f i / δ ^ m)) ∧ z.val ∘ P.x = y ∧
        IsSmoothIsSaturatedCondition (s g) (N g) (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) (pairInProof_3 P b) T z := by
  obtain ⟨b, δ, hδ, hD, hjacImpl⟩ := matrixDetEqPair P T hB.1
  have hT : IsTranscendenceBasisCondition (g + 1) (pairInProof_3 P b) T := injectiveInjective_4 hS hB.1
  rcases errInProof_16 g (pairInProof_3 P b) T hT hB.1 hD F y hy with hE | ⟨z, hzy, hz⟩
  · exact Or.inl hE
  exact Or.inr ⟨b, δ, z, hδ, hT, hD, pairGtPow hjacImpl hB, fun i => hunitMulEqZeroOfLeft hjacImpl (hF i),
    hzy, hz⟩

end Arithmetic.TowerFactorials.Dual
