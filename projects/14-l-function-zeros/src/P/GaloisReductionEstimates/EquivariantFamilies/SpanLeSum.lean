module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.NodupConsNodupToListTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem spanLeSum_3 (S : PrimePowerFiltrationSystem D) (hW : ZeroFreeHalfPlane.IooCondition) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (b β)) (hc : ∀ β, ZeroFreeHalfPlane.MeasurableCondition n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ windowRange p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K onePoint_31 : 𝔅 → FinSignTypeAttributeData r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (depInProof_136 : ∀ β i j μ, onePoint_31 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b β j μ) (s : ℤ) :
    radius (boxSum Finset.univ fun β => coneAevalIdentity S n ((3 * a) • onePoint_31 β) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, radius (coneAevalIdentity S n ((3 * a) • onePoint_31 β) (fun ω => Z ω β) s) ^ 2 := by
  have hT : ∀ β, MeasurableConditionCondition n ((3 * a) • onePoint_31 β) := by
    intro β i
    have hcoefImpl : ∀ j μ, b β j μ ≠ 0 →
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal ≤ (r : ℝ≥0) := by
      intro j μ hbj
      obtain ⟨-, h1, h2⟩ := hbs β j μ hbj
      have ha' : (0 : ℝ) < a := ha
      have ht0Impl : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have ht1Impl : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      have hρ : matrixZMod r i ≤ (r : ℝ) / 2 := by
        unfold ArtinLSeries.ProjectiveLineCones.matrixZMod
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hr : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      rw [Real.toNNReal_le_iff_le_coe]
      push_cast
      nlinarith
    refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
    · have hcmImpl := (hc β).1 j
      have hbmImpl := (hb β).1 j
      have hcoImpl : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal := by
        fun_prop
      have : (fun μ => ((3 * a) • onePoint_31 β) i j μ) =
          fun μ => (3 * a) * (c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * matrixZMod r i).toNNReal * b β j μ) := by
        funext μ
        simp only [Pi.smul_apply, smul_eq_mul, depInProof_136]
      show Measurable fun μ => ((3 * a) • onePoint_31 β) i j μ
      rw [this]
      exact measurable_const.mul (hcmImpl.add (hcoImpl.mul hbmImpl))
    · obtain ⟨Bc, hBc⟩ := (hc β).2.1
      refine ⟨(3 * a) * (Bc + (r : ℝ≥0)), fun j μ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, depInProof_136]
      gcongr
      · exact hBc j μ
      · rcases hb01 β j μ with h0 | h1
        · simp [h0]
        · rw [h1, mul_one]
          exact hcoefImpl j μ (by rw [h1]; exact one_ne_zero)
    · simp only [Pi.smul_apply, smul_eq_mul, depInProof_136]
      gcongr
      · exact (hc β).2.2.1 j μ
      · exact (hb β).2.2.1 j μ
    · funext μ
      simp only [Pi.smul_apply, smul_eq_mul, depInProof_136, (hc β).2.2.2 j hj, (hb β).2.2.2 j hj, Pi.zero_apply, mul_zero,
        add_zero]
  have hIhn : ∀ β, IsUniformLocal fun ω => Z ω β := fun β =>
    hZImpl.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : 𝔅 => Fin (r + 1) → ZMod (p ^ n)) β)
      (Function.surjective_eval β))
  set t : 𝔅 → W.M.F := fun β => coneAevalIdentity S n ((3 * a) • onePoint_31 β) (fun ω => Z ω β) s with ht
  have hfix : ∀ β, IsFixedByStabilizer (fun ω => Z ω β) (t β) := fun β => submoduleMatrix_22 S (hT β) (hIhn β) (some s)
  have hMatrixConditionIdentity : ∀ β, IsPolarToInvariants (t β) := fun β => matrixCondition_10 S (hT β) (hIhn β) (some s)
  have key : ∀ l : List 𝔅, l.Nodup →
      radius ((l.map t).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun β => radius (t β) ^ 2).sum ∧
        ∀ a₀, a₀ ∉ l → IsFixedByStabilizer (fun ω (γ : {γ : 𝔅 // γ ≠ a₀}) => Z ω γ) ((l.map t).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp, fun a₀ _ => ?_⟩
      exact ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _
    | cons β l ih =>
      intro hnd
      obtain ⟨hFalseIdentity_2, hl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihn, hfInProof_12⟩ := ih hl
      have hind : Indep (fun ω => Z ω β) fun ω (γ : {γ : 𝔅 // γ ≠ β}) => Z ω γ :=
        IsUniformLocal.indepGt_4 (E := fun β ω => Z ω β) hZImpl (i := Subtype.val) fun γ => γ.2
      have hy := hfInProof_12 β hFalseIdentity_2
      refine ⟨?_, fun a₀ ha₀ => ?_⟩
      · have h := (IndepIsDenseTheory.distIdentity_51 hind (hMatrixConditionIdentity β) (hfix β) hy hy 1 1).1
        simp only [one_smul, NNReal.coe_one, one_mul] at h
        rw [matrixEqPow, matrixEqPow] at h
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        rw [h, ihn]
      · have hNeInProof : β ≠ a₀ := fun h => ha₀ (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.foldr_cons]
        refine InjInjectivePadicValNatData.submoduleMatrixGt ((hfix β).mono fun ω ω' h => ?_) (hfInProof_12 a₀ fun h => ha₀ (List.mem_cons_of_mem _ h))
        exact congrFun h ⟨β, hNeInProof⟩
  refine le_of_eq ?_
  have := (key Finset.univ.toList (Finset.nodup_toList _)).1
  rw [Finset.sum_map_toList] at this
  exact this

end ArtinLSeries.GaloisConjugateShifts.NodupConsNodupToListTheory
