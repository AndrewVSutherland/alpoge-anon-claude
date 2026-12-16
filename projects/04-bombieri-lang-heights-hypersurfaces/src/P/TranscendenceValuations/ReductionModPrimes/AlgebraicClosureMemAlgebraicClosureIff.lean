import P.TranscendenceValuations.ReductionModPrimes.ValuationOver
import P.TranscendenceValuations.ReductionModPrimes.AevalEqOne
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP
open IntermediateField ValuationHeightToolkit Submodule
section
variable (k : Type) {K σ : Type} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K] [Algebra.IsAlgebraic ℚ k] [Fintype σ]
  [DecidableEq σ] {z : σ → K}
theorem derivationEqFrame {D : σ → Derivation ℚ K K} (f : ReductionModP.frameInProof z D) : ∃ D' : σ → Derivation k K K, ReductionModP.frameInProof z D' ∧ ∀ h, ReductionModP.arithmeticEqMvPolynomial D' h = ReductionModP.arithmeticEqMvPolynomial D h := by
  choose D' e using fun b => Q.existsDerivation_10 k (D b)
  have := f.fin
  have := Q.finiteDimensionalAdjoin_2 (k₀ := ℚ) k (Set.range z)
  exact ⟨D', ⟨fun a b => (e _ _).trans (f.dual a b), f.ind.extendScalars k, this, inferInstance⟩,
    fun _ => congrArg Matrix.det (Matrix.ext fun _ _ => e _ _)⟩
theorem finIntermediateField {D : σ → Derivation k K K} (f : ReductionModP.frameInProof z D) (h : ∀ a : K, IsAlgebraic ℚ a → ∃ c, algebraMap k K c = a) : subringPadicAlgCl k K :=
  have := f.fin
  { fg := Q.intermediateFieldInProof_77 k (Set.finite_range z), reg := fun a m => IntermediateField.mem_bot.2 (h a (m.restrictScalars ℚ)) }
end
theorem CsImpl.ex {Ω K : Type} [Field Ω] [Field K] [CharZero Ω] [CharZero K] [Algebra Ω K] (h : CsImpl Ω K) (a : K) (m : IsAlgebraic ℚ a) :
    ∃ c : algebraicClosure ℚ Ω, algebraMap _ K c = a := by
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 (h a m)
  exact ⟨⟨b, mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap Ω K).injective).1 m)⟩, rfl⟩
theorem matrixAlgebraMap_6 : CharZeroIsAlgebraicCondition_7 := fun H ν a n e Ω Y R _ _ _ _ _ _ _ _ _ S ratFunc_6 matrixInProof_11 h f L _ _ _ m ι l X s c l' b algebraMapInProof ⟨D₃, f3Impl⟩ s0 h1 h2 h3 => by
  let k := algebraicClosure ℚ Ω
  have : Algebra.IsAlgebraic ℚ k := algebraicClosure.isAlgebraic ℚ Ω
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, pairIdentity⟩, D, f2, j0Impl, j1Impl⟩ := h.fr
  obtain ⟨_, f1, -⟩ := derivationEqFrame k f1
  obtain ⟨_, pairIdentity, -⟩ := derivationEqFrame k pairIdentity
  obtain ⟨_, f2, e2⟩ := derivationEqFrame k f2
  obtain ⟨_, f3Impl, -⟩ := derivationEqFrame k f3Impl
  have := finIntermediateField k f1 fun a m => ⟨⟨a, mem_algebraicClosure_iff.2 m⟩, rfl⟩
  have := finIntermediateField k pairIdentity ratFunc_6.ex
  have := finIntermediateField k f2 matrixInProof_11.ex
  have := finIntermediateField k f3Impl algebraMapInProof.ex
  have t := h.tow.1
  rw [← e2] at j0Impl j1Impl
  obtain ⟨M, p, q⟩ := H k ν a n e Ω Y R S ⟨⟨t, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply Ω Y R x.1⟩, h.two, ⟨⟨_, f1⟩, ⟨_, pairIdentity⟩, _, f2, j0Impl, j1Impl⟩, h.lin.trans (span_le_restrictScalars ℚ k _),
    h.top, h.bas, h.int, h.mNePolynomial⟩ f L m ι l X s c l' b ⟨_, f3Impl⟩ s0 h1 h2 fun O o => h3 O fun c =>
      (IsScalarTower.algebraMap_apply ℚ k R c).symm ▸ o _
  refine ⟨M, p, fun g m O u i D f d => ?_⟩
  obtain ⟨D', f, e⟩ := derivationEqFrame k f
  have o := Q.algebraMapMemO_4 k d.1
  rw [← e]
  exact q g m O u i D' f ⟨o, d.2.1, Q.aevalEqOne_2 k (fun c => (O.valuation_le_one_iff _).2 (o c)) d.2.2⟩
end UniformBoundedness.RelativeReductionModP
