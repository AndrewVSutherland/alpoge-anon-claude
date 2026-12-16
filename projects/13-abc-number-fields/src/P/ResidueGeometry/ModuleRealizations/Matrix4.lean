import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition6

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace ArithmeticAllDegreesFormCondition_10

variable {p : ℕ} [Fact p.Prime]

theorem matrixInProof_136 (σ : Type) [Fintype σ] [DecidableEq σ] : OrthonormalCondition (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : ResidueGeometry.PrimeFieldClosure p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold OrthonormalCondition
  rw [key]
  convert (Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem tNonpos_2 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem matrixMulLeMulOfNonnegLeft {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |conePairing x y - conePairing x' y'| ≤ radius x * ε + (radius y + ε) * ε := by
  have first : |conePairing x y - conePairing x y'| ≤ radius x * ε :=
    (matrixLeDist_2 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (valueNonneg x))
  have hny : radius y' ≤ radius y + ε := by
    have := dist_triangle y' y 0
    simp only [RadialMetricAction.radius] at *
    linarith
  have second : |conePairing x y' - conePairing x' y'| ≤ (radius y + ε) * ε := by
    rw [matrixIdentity x y', matrixIdentity x' y']
    exact (matrixLeDist_2 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((valueNonneg y').trans hny))
  calc |conePairing x y - conePairing x' y'| = |(conePairing x y - conePairing x y') + (conePairing x y' - conePairing x' y')| := by ring_nf
    _ ≤ |conePairing x y - conePairing x y'| + |conePairing x y' - conePairing x' y'| := abs_add_le _ _
    _ ≤ radius x * ε + (radius y + ε) * ε := add_le_add first second

end ArithmeticAllDegreesFormCondition_10

open ArithmeticAllDegreesFormCondition_10 in
theorem hruleZeta : ArithmeticAllDegreesFormCondition_10 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ hex hrule htrImpl A σ _ _ _ _ Z w a b hZImpl hw
  obtain ⟨κ₁, l, hZetaDistinct⟩ := hex.zeta
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrImpl (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (WittVectorSubfieldCarrier p)))
    (fun i => if i then a else b) hZImpl hw fun _ => matrixInProof_136 σ
  have hG := hZetaDistinct.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |conePairing (ξ Z w a) (ξ Z w b) - G| ≤
      (radius (ξ Z w a) + radius (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := valuationAlgebraMap_5 ε hε
    have hIsHomogeneousGe : ∀ c : σ × Fin n → ℝ≥0, CondSuccCondition (isHomogeneousInProof hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (isHomogeneousInProof hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hrule.base E c hE] at h
      exact (hNlt p W.M fun _ => isHomogeneousInProof hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have uniformPointsSucc := hIsHomogeneousGe a (by simpa using hN true)
    have dbImpl := hIsHomogeneousGe b (by simpa using hN false)
    have hip : conePairing (isHomogeneousInProof hΦ (ζ E a)) (isHomogeneousInProof hΦ (ζ E b)) = G := by
      rw [FiniteMassSubmoduleSystem.matrixIdentity_43]; exact hG
    have := matrixMulLeMulOfNonnegLeft (ξ Z w a) (ξ Z w b) _ _ uniformPointsSucc dbImpl
    rw [hip] at this
    nlinarith
  have h0 := tNonpos_2 (add_nonneg (valueNonneg _) (valueNonneg _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace ArithmeticAllDegreesFormCondition_2

variable {p : ℕ} [Fact p.Prime]

theorem xEqY_2 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (h : ∀ ε > 0, CondSuccCondition x y ε) : x = y := by
  have le : ∀ {x y : L2Filtration L}, (∀ ε > 0, CondSuccCondition x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact L2Filtration.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem zModToFunGt_2 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → MixedSampleSpace → ZMod q}
    (hE : IsUniformLocal fun ω α => E α ω) (i : τ ↪ σ) : IsUniformLocal fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem coeffBasisFun {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (WittVectorSubfieldCarrier p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : OrthonormalCondition M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold OrthonormalCondition
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end ArithmeticAllDegreesFormCondition_2

open ArithmeticAllDegreesFormCondition_2 in
theorem ruleZeta : ArithmeticAllDegreesFormCondition_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZImpl hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let submoduleInProof_51 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittVectorSubfieldCarrier p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittVectorSubfieldCarrier p))
    | true => S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have isTranscendenceBasisElim_2 : OrthonormalCondition (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := coeffBasisFun i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have singleEqOne : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], OrthonormalCondition (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)) :=
      fun {ρ} _ _ =>
    coeffBasisFun (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, isOpenMemTarget⟩ := tr Z w L b hZImpl hw fun b => by cases b; exacts [singleEqOne, isTranscendenceBasisElim_2]
  have hEi : IsUniformLocal fun ω k => E (i k) ω := zModToFunGt_2 hE i
  have evalEqZero_3 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : IsUniformLocal fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hEi using 3 with ω k
    exact congrFun (congrFun evalEqZero_3 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (WittVectorSubfieldCarrier p)) a' hE hU singleEqOne
  rw [evalEqZero_3, rule.base _ a' hEi, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine xEqY_2 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := isOpenMemTarget (ε / 2) (half_pos hε)
  have h0 : CondSuccCondition (isHomogeneousInProof hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : CondSuccCondition (isHomogeneousInProof hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace MatrixIsUnitCondition

variable {p : ℕ} [Fact p.Prime]

theorem isUnitWittVector {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittVectorSubfieldCarrier p))
    (hM : IsUnit M.det) : OrthonormalCondition M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem xEqY_2 (hNlt : PrimeSubfieldCondition_2) {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} {x y : M.F}
    (h : ∀ ε > 0, CondSuccCondition x y ε) : x = y := by
  have hx : AtTopCondition_2 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using PrimePowerModules.CondSuccCondition.reflImpl x le_rfl⟩
  have hy : AtTopCondition_2 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hNlt p M (fun _ => x)).2.1 x y hx hy

end MatrixIsUnitCondition

open MatrixIsUnitCondition in
theorem hruleHbase : MatrixIsUnitCondition := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ hrule hT σ _ _ M a hM hbase A _ _ Z w hZImpl hw
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) hZImpl hw
    (fun b => by cases b
                 · exact isUnitWittVector 1 (by simp)
                 · exact isUnitWittVector M hM)
  have statement_eq_proof_type : ξ E M a = ξ E 1 a := (hbase E hE).trans (hrule.base E a hE).symm
  refine xEqY_2 hNlt fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := valuationAlgebraMap_5 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [statement_eq_proof_type] at top
  simpa using (top.symm.trans bot)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (CondSuccCondition subgroupSub MatrixZModCondition)

namespace SubmoduleZModCondition_6

variable {p : ℕ} [Fact p.Prime]

def matrixInProof_426 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p) else 1

theorem matrixEqOne_42 {σ : Type} [DecidableEq σ] (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_426 ∅ t = 1 := by
  simp [matrixInProof_426]

theorem matrixIdentity_432 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    matrixInProof_426 Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : ResidueGeometry.PrimeFieldClosure p) := by
  simp [matrixInProof_426]

theorem matrixIdentity_444 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) : matrixInProof_426 (insert β s) t =
        matrixInProof_90 β (t β) (matrixInProof_426 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [matrixInProof_426, matrixInProof_90, hβ]
    · simp [matrixInProof_426, matrixInProof_90, Matrix.diagonal_apply_ne _ hα]
  · simp [matrixInProof_426, matrixInProof_90, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem matrixInProof_434 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    OrthonormalCondition (matrixInProof_426 s t) := by
  let u : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (matrixInProof_426 s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [matrixInProof_426, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [matrixInProof_426, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold OrthonormalCondition
  rw [e]
  exact (Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ).linearIndependent.units_smul u

theorem yIdentity_6 (lim : PrimeSubfieldCondition_2) {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} (N : MatrixZModCondition M) {y z : M.F}
    (hy : N.DifferentiableOnIccCondition y)
    (s : ℕ → (ResidueGeometry.PrimeFieldClosure p)ˣ) (h : AtTopCondition_2 p (fun D => subgroupSub (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => subgroupSub (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => ArithmeticProofFramework.PrimePowerModules.subgroupSubEqX fun a => MatrixZModCondition.stabInProof (hy a) _
  rw [fix] at h
  have const : AtTopCondition_2 p (fun _ => y) y := ⟨0, .of_forall fun _ => CondSuccCondition.reflImpl y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end SubmoduleZModCondition_6

open SubmoduleZModCondition_6 in
theorem limKey : SubmoduleZModCondition_6 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (matrixInProof_426 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [matrixEqOne_42]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, edgeInProof_6, hdescInProof⟩ := hR.submoduleLeSum E β hE
      have h := hdescInProof (matrixInProof_426 s t) a (t β) (matrixInProof_434 s t)
      beta_reduce at h edgeInProof_6
      rw [ih, ← matrixIdentity_444 hβ] at h
      exact yIdentity_6 lim N (edgeInProof_6 a) _ h
  simpa [matrixIdentity_432] using key Finset.univ

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end

section

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace ArithmeticAllDegreesFormCondition_4

def matrixInProof_266 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem matrixEqOne_27 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (matrixInProof_266 α γ c).det = 1 := by
  have mulLeAdd : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixInProof_266
  rw [mulLeAdd α, mulLeAdd γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem updateRowEqMatrix_2 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixInProof_266 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixInProof_266, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      add_mul]
  · simp [matrixInProof_266, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end ArithmeticAllDegreesFormCondition_4

theorem hruleMatrix_2 : ArithmeticAllDegreesFormCondition_4 := by
  intro hN primeCondition_23 hSB p _ _ W n ζ ξ κ hn hp hex hrule hT hU A σ _ _ _ _ Z w a α γ i χ hNeInProof hZImpl hw hlev
  rw [ArithmeticAllDegreesFormCondition_4.updateRowEqMatrix_2]
  refine primeCondition_23 hN p W n ζ ξ κ hn hp hex hrule hT
      (ArithmeticAllDegreesFormCondition_4.matrixInProof_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * χ)) a ?_ ?_ Z w hZImpl hw
  · rw [ArithmeticAllDegreesFormCondition_4.matrixEqOne_27 hNeInProof]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hrule hT hU E a α γ i χ hNeInProof hE hlev

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl

end

end
