module
public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

variable {p g n n' : ℕ} {ι B S R K J L σ A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K}

namespace BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData

variable (μ : 𝒟.FuncFormFormsOnFunData J L) (y : R →+* A)

private theorem addIdentity_862 (ω ω' : 𝒟.formsImpl) :
    μ.finrankEqLogHeight y (ω + ω') = μ.finrankEqLogHeight y ω + μ.finrankEqLogHeight y ω' := by
  ext l; simp [finrankEqLogHeight]

private theorem powIdentity_85 (t : R) (ω : 𝒟.formsImpl) : μ.finrankEqLogHeight y (t • ω) = y t • μ.finrankEqLogHeight y ω := by
  ext l; simp [finrankEqLogHeight]

private theorem sumIdentity_611 {κ : Type} (s : Finset κ) (ω : κ → 𝒟.formsImpl) :
    μ.finrankEqLogHeight y (∑ i ∈ s, ω i) = ∑ i ∈ s, μ.finrankEqLogHeight y (ω i) := by
  ext l; simp [finrankEqLogHeight]

end BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData

private theorem baseEqForms [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (matrixInProof_959 : PrimeCharPCondition_49) (hT : MatrixCondition_5) {f' : σ → B} {W' : B}
    (F' : PartDerivationExpandOnFunData ℤ f' W') {δ : B → R} {formsInProof_12 : Fin g → 𝒟.formsImpl} {formsInProof_11 : σ → Fin g → 𝒟.formsImpl}
    (hδ : MapAddDepMapMulLeftEqAddData p 𝒟.base 1 δ) (hF' : 𝒟.BasePartCondition p F' δ formsInProof_12 formsInProof_11) {ε : R} {j : B → R}
    {formsInProof_13 : Fin g → 𝒟.formsImpl} (hj : MapAddDepMapMulLeftEqAddData p 𝒟.base ε j) (locInProof_70 : 𝒟.AlgebraMapRedCondition p ε j formsInProof_13) (a : Fin g) :
    ∃ z : 𝒟.specialisesLeLogHeight n, 𝒟.base W' ^ p • formsInProof_13 a =
      ε • formsInProof_12 a + ∑ s, j (f' s) • formsInProof_11 s a + 𝒟.formsInProof z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, hdec⟩ := matrixInProof_959 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.reflImpl 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.partInProof_2 p 𝒟.base δ) (F'.partInProof p 𝒟.base))
    (Option.elim · formsInProof_12 formsInProof_11) ε j formsInProof_13 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) locInProof_70.reflImpl
    (by simp [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl, Fintype.sum_option] using
        hdec R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflIdentity] at hz
  simpa [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

theorem hFSubsingletonOrNontrivial : MatrixConditionCondition_24 := by
  intro matrixInProof_959 hT hML hMI p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ _ 𝒟 μ f f' W W' F F' δ
    frameDim formsInProof_12 ϖ formsInProof_11 y η β γ hr hδ hF hF' hη
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero])
  obtain ⟨hb, nonnegativeLeMax, -, -, hdec⟩ := matrixInProof_959 p B R σ f W F 𝒟.base δ hδ
  have hd := hdec A y 1 η hη
  have hdiag (t : A) (v : Fin g → L → A) :
      μ.matrixInProof_156 y β γ (fun a => t • v a) = t ^ g * μ.matrixInProof_156 y β γ v := by
    simpa [Matrix.diagonal_apply, ite_smul] using
      hML g n n' r ι B S R K J L A 𝒟 μ y β γ v (Matrix.diagonal fun _ => t)
  rw [BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.mvPolynomialEqMatrix, BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.mvPolynomialEqMatrix, pow_mul, pow_mul, ← hdiag,
    ← hdiag]
  refine hMI g n n' r ι B S R K J L A 𝒟 μ y β γ _ _ hr fun a => ?_
  obtain ⟨z₀, hz₀⟩ := baseEqForms matrixInProof_959 hT F' hδ hF' hb hF.1 a
  choose z hz using fun i => baseEqForms matrixInProof_959 hT F' hδ hF' (nonnegativeLeMax i) (hF.2 i) a
  have hv₀ := congrArg (μ.finrankEqLogHeight y) hz₀
  have hvImpl := fun i => congrArg (μ.finrankEqLogHeight y) (hz i)
  simp only [BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.addIdentity_862, BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.powIdentity_85, BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.sumIdentity_611,
    map_pow, zero_smul, zero_add] at hv₀ hvImpl
  have hsum : y (𝒟.base W) ^ p • ∑ s, η (f' s) • μ.finrankEqLogHeight y (formsInProof_11 s a) =
      ∑ s, y (F.partInProof_2 p 𝒟.base δ (f' s)) • μ.finrankEqLogHeight y (formsInProof_11 s a) +
        ∑ i, η (f i) • ∑ s, y (F.partInProof p 𝒟.base i (f' s)) • μ.finrankEqLogHeight y (formsInProof_11 s a) := by
    simp_rw [Finset.smul_sum, smul_smul, hd, one_mul, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  have key : y (𝒟.base W') ^ p • (μ.finrankEqLogHeight y (frameDim a) + ∑ s, η (f s) • μ.finrankEqLogHeight y (ϖ s a)) -
      y (𝒟.base W) ^ p • (μ.finrankEqLogHeight y (formsInProof_12 a) + ∑ s, η (f' s) • μ.finrankEqLogHeight y (formsInProof_11 s a)) =
      μ.finrankEqLogHeight y (𝒟.formsInProof z₀) + ∑ i, η (f i) • μ.finrankEqLogHeight y (𝒟.formsInProof (z i)) := by
    rw [smul_add, smul_add, hsum, Finset.smul_sum, hv₀]
    simp_rw [smul_comm (y (𝒟.base W') ^ p) (η _), hvImpl, smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  exact add_mem (Submodule.subset_span ⟨z₀, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i, rfl⟩))

end Arithmetic.AbelianHeights.PDerivationLifts
