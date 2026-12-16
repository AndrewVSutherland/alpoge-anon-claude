module
public import P.ResidueGeometry.AdaptedBases.ToNNRealHG
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
import P.ResidueGeometry.AdaptedBases.FinsuppEqAdd
import P.ResidueGeometry.AdaptedBases.GamLeMatrix
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

theorem SubfieldSubringMassModulesData.univBound_2 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} (h : SubfieldSubringMassModulesData m κ ζ)
    (g : stableGLModPow p m) :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1))
      (ζ (.span _ {ResidueGeometry.column g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (subringInProof_63 g 0)) (ζ (.span _ {ResidueGeometry.column g 0 + ResidueGeometry.column g 1}))
      (ζ (.span _ {ResidueGeometry.column g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    ∀ s, radius (ζ (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1}) ⊞₂ ζ (subringInProof_63 g s)) ^ 2 =
      (8 * m + 5) * κ :=
  ⟨IncludeFinTwoArrowEquivTheory.submoduleLeAdd_5 g h, IncludeFinTwoArrowEquivTheory.submoduleLeAdd_4 g h, IncludeFinTwoArrowEquivTheory.subringEqAdd g h⟩

variable {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {U : Set ℝ} (hU : IsOpen U)
  (hI : U ⊆ windowRange p)
include hU hI

theorem PrimePowerFiltrationSystem.gamMid {X Y : MixedSampleSpace → ZMod (p ^ (m + 1))} (hE : IsUniformLocal (pairVariables X Y)) (s : ZMod p) :
    let x := S.G (gam U) (m + 1) (m + 1)
    let y := S.G (gam U) (m + 1) m
    let h := submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_7 x y X Y)
    let h' := submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield_6 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = IsCompleteCAT0.mid h h' →
      (8 * m + 5) * weightInner p (gam U) (gam U) ≤ conePairing (BinaryForms.submonoidEnd.ringHomBound ξ (onePointEmbedding p s)) (zMod_38 x y X Y s) := by
  intro x y h h' ξ hξ
  refine IncludeFinTwoArrowEquivTheory.gamLeMatrix_2 hE S s hU hI fun η l hl hw => ?_
  obtain ⟨hA, hB⟩ := IncludeFinTwoArrowEquivTheory.powLeMatrix_12 S hE ((filterIndicatorBase (hw.trans hI)).smul _)
    (filterGam hU.measurableSet hI) (IncludeFinTwoArrowEquivTheory.gamBound hw)
  have hB' : radius (submoduleInProof_34 p (onePointZMod_3 p) (IncludeFinTwoArrowEquivTheory.onePointSubfield S (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) X Y)) ^ 2 ≤
      conePairing (submoduleInProof_34 p (onePointZMod_3 p) (IncludeFinTwoArrowEquivTheory.onePointSubfield S (IncludeFinTwoArrowEquivTheory.tendstoGtElimDistinct η l) X Y)) h' := by
    rw [(IncludeFinTwoArrowEquivTheory.onePointIdentity_17 hE S hl (hw.trans hI)).1]; exact hB
  rcases hξ with e | e | e <;> rw [e]
  exacts [hA, hB', IncludeFinTwoArrowEquivTheory.rLeMatrix_3 hA hB']

omit hU hI in
private theorem PrimePowerFiltrationSystem.lamEqAdd_2 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : VectorModPow p m}
    (ha : SubgroupZModFinrankIdentityCondition a) :
    S.wittVectorLow γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι a) := by
  rw [S.lamEqWittVector (Submodule.fg_span_singleton a), ← addEqSpan, S.wittVectorEqAdd hγ ha le_rfl]

omit hU hI in
private theorem PrimePowerFiltrationSystem.lamEqFinrankIdentity_3 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.wittVectorLow γ lam ι (wittVector_3 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (ResidueGeometry.column g 0)) ⊞₂
        S.G γ (m + 1) j (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) := by
  have hj' : ∀ l, (![m + 1, j] : Fin 2 → ℕ) l ≤ m + 1 := fun l => by fin_cases l <;> simp [hj]
  rw [S.lamEqWittVector (submoduleFgISup g _), S.wittVectorIdentity_6 hγ hj', PrimePowerFiltrationSystem.fderivEqZero_2, spanIdentity_23]
  rfl

omit hU hI in
private theorem PrimePowerFiltrationSystem.lamEqFinrankIdentity_2 {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : stableGLModPow p m)
    (s : ZMod (p ^ (m + 1))) :
    S.wittVectorLow γ lam ι (subringInProof_63 g s) =
      S.G γ (m + 1) (m + 1) (fun ω => isHomogeneousIdentity ι (ResidueGeometry.column g 0) ω + s * isHomogeneousIdentity ι (ResidueGeometry.column g 1) ω) ⊞₂
        S.G γ (m + 1) m (isHomogeneousIdentity ι (ResidueGeometry.column g 1)) ∧
    S.wittVectorLow γ lam ι (.span _ {ResidueGeometry.column g 0 + s • ResidueGeometry.column g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => isHomogeneousIdentity ι (ResidueGeometry.column g 0) ω + s * isHomogeneousIdentity ι (ResidueGeometry.column g 1) ω := by
  obtain ⟨g', h0, h1, he⟩ := addIdentity_117 g s
  have hf : isHomogeneousIdentity ι (ResidueGeometry.column g' 0) =
      fun ω => isHomogeneousIdentity ι (ResidueGeometry.column g 0) ω + s * isHomogeneousIdentity ι (ResidueGeometry.column g 1) ω := by
    rw [h0]; simp only [isHomogeneousIdentity, formEqSym, mulEqMvPolynomial]
  constructor
  · rw [he, S.lamEqFinrankIdentity_3 hγ lam ι g' m.le_succ, hf, h1 1 one_ne_zero]
  · rw [← h0, S.lamEqAdd_2 hγ lam ι (finrankIdentity_4 g' 0), hf]

theorem PrimePowerFiltrationSystem.algebraMapIdentity {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : SubringLamCondition p (gam U) lam) (g : stableGLModPow p m) :
    let ζ := S.wittVectorLow (m := m) (gam U) lam ι
    submoduleInProof_34 p (onePointZMod_3 p)
        (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1}))) =
      submoduleInProof_34 p (onePointZMod_3 p) (onePointZMod_8 (ζ (subringInProof_63 g 0)) (ζ (.span _ {ResidueGeometry.column g 0 + ResidueGeometry.column g 1}))
        (ζ (.span _ {ResidueGeometry.column g 1}))) ∧
    ∀ s : ZMod p,
      frobeniusLimit p (onePointZMod_3 p)
          (onePointZMod_8 (ζ (.span _ {ResidueGeometry.column g 0})) (ζ (subringInProof_63 g 1)) (ζ (.span _ {ResidueGeometry.column g 1})))
          (onePointEmbedding p s) =
        ζ (.span _ {ResidueGeometry.column g 0, ResidueGeometry.column g 1}) ⊞₂ ζ (subringInProof_63 g s.val) := by
  intro ζ
  have hγ := ok.pf
  have core := (S.lamInProof_23 (ι := ι) ok).univBound_2 g
  have eL := (S.lamEqFinrankIdentity_2 hγ lam ι g 1).2
  rw [one_smul] at eL
  simp only [ζ, eL, submoduleIdentity_29, S.lamEqFinrankIdentity_3 hγ lam ι g le_rfl, S.lamEqAdd_2 hγ lam ι (finrankIdentity_4 g _),
    fun s => (S.lamEqFinrankIdentity_2 hγ lam ι g s).1, one_mul, zero_mul, add_zero] at core ⊢
  obtain ⟨hAuxBnd, powBoundInProof_14, nV⟩ := core
  have lc := S.gamMid hU hI (X := isHomogeneousIdentity ι (ResidueGeometry.column g 0)) (Y := isHomogeneousIdentity ι (ResidueGeometry.column g 1))
    (ExportDependsOnTheory.submoduleIndep (matrixZModZModGt (ι := ι) g 2) (finTwoArrowEquiv _))
  simp only [onePointSubfield_7, onePointSubfield_6, zMod_38] at lc
  have fib (s : ZMod p) ξ hξ (hn : radius ξ ^ 2 ≤ _) := IncludeFinTwoArrowEquivTheory.uEqW
    (by rw [BinaryForms.submonoidEnd.matrixIdentityMatrixEq]; exact hn.trans (nV _).ge) ((nV _).trans_le (lc s ξ hξ))
  refine ⟨IncludeFinTwoArrowEquivTheory.xEqY_26 hAuxBnd powBoundInProof_14 ?_, fun s => by rw [← submoduleIdentity_2 p, fib s _ (.inl rfl) hAuxBnd]⟩
  rw [← BinaryForms.submonoidEnd.matrixIdentityMatrixEq _ (onePointEmbedding p ((0 : ZMod p) : OnePoint (ZMod p))),
    fib 0 _ (.inr (.inr rfl)) (IncludeFinTwoArrowEquivTheory.midLeR hAuxBnd powBoundInProof_14)]
  exact (nV _).ge

end ArithmeticProofFramework.PrimePowerModules
