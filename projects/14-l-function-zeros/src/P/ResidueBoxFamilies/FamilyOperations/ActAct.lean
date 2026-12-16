module
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.LogMeasureWeights.WeightFamilyBounds.ExistsSubmodule
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem submoduleMatrix_91 {Θ Λ : Type} {Y : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Λ} (h : IsDeterminedBy Y Z) {u : w.A.M.F}
    (hu : IsFixedByStabilizer Y u) : IsFixedByStabilizer Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem actInProof_19 (act : Γ → Δ → Γ) (ξ : FamImpl w Γ) (y : FamImpl w Δ) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ}
    (h : Le (fun (a : Fin κ → Γ) (d : Fin κ → Δ) k => act (a k) (d k)) (FamImpl.productSubmodules fun _ : Fin κ => ξ)
      (FamImpl.productSubmodules fun _ : Fin κ => y) δ) :
    Le act ξ y (δ / √κ) := by
  classical
  have mvPolynomialInProof : Fin κ := ⟨0, hκ⟩
  have hb : ∀ d, Function.Bijective fun a => act a d := by
    intro d₀
    have hb0Impl := h.1 (fun _ => d₀)
    constructor
    · intro a b hab
      have e : (fun _ : Fin κ => a) = fun _ => b :=
        hb0Impl.1 (funext fun _ => hab)
      exact congrFun e mvPolynomialInProof
    · intro c
      obtain ⟨a, ha⟩ := hb0Impl.2 (fun _ => c)
      exact ⟨a mvPolynomialInProof, congrFun ha mvPolynomialInProof⟩
  refine ⟨hb, fun A X modInProof => ?_⟩
  set act' : Γ × Δ → Γ × Δ := fun p => (act p.1 p.2, p.2) with hBijectiveGtAct
  have hb' : Function.Bijective act' := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ e
      simp only [hBijectiveGtAct, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      exact Prod.ext ((hb d).1 e1) rfl
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp [hBijectiveGtAct, ha]⟩
  have hbal_2 : SubmoduleCondition_3 act' := uniqueApplySymmApply (Equiv.ofBijective act' hb')
  obtain ⟨finiteIndexInProof_14⟩ : Nonempty MixedSampleSpace := inferInstance
  have : Nonempty (Γ × Δ) := ⟨(A finiteIndexInProof_14, X finiteIndexInProof_14)⟩
  obtain ⟨EsImpl, -, submoduleSpanInProof_53⟩ := ZeroFreeHalfPlane.Cone.ModelValuationSubringCondition.existsSubmodule_3 modInProof
  have hU : IsUniformLocal fun ω (k : Fin κ) => EsImpl k ω := submoduleSpanInProof_53 (Fin κ) Fin.valEmbedding
  obtain ⟨hUkImpl, overIndep_2⟩ := (iffCardSubmoduleIndep (E := fun k : Fin κ => EsImpl k)).1 hU
  set f₁ : (MixedSampleSpace → Γ × Δ) → w.A.M.F := fun E => (FamImpl.box ξ y).Y E
  set f₂ : (MixedSampleSpace → Γ × Δ) → w.A.M.F := fun E => (FamImpl.box ξ y).Y (act' ∘ E)
  have hEqvEqFam : Eqv f₁ := (FamImpl.box ξ y).eqv
  have hEqvIdentity_7 : Eqv f₂ := Eqv.comp (FamImpl.box ξ y).eqv hbal_2
  have hconst : ∀ E : MixedSampleSpace → Γ × Δ, IsUniformLocal E →
      dist (f₁ E) (f₂ E) ^ 2 = dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o)) ^ 2 := by
    intro E hE
    rw [integrableOnEqIoi, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow,
      Eqv.lowIdentity hEqvEqFam hEqvEqFam modInProof hE, Eqv.lowIdentity hEqvIdentity_7 hEqvIdentity_7 modInProof hE, Eqv.lowIdentity hEqvEqFam hEqvIdentity_7 modInProof hE]
  have hfst : ∀ k : Fin κ, IsFixedByStabilizer (EsImpl k) (ξ.Y fun o => (EsImpl k o).1) := fun k =>
    submoduleMatrix_91 (fun ω ω' e => by rw [e]) (ξ.fix _ (IsUniformLocal.computableGt (hUkImpl k)))
  have hsnd : ∀ k : Fin κ, IsFixedByStabilizer (EsImpl k) (y.Y fun o => (EsImpl k o).2) := fun k =>
    submoduleMatrix_91 (fun ω ω' e => by rw [e]) (y.fix _ (IsUniformLocal.snd (hUkImpl k)))
  have hact : ∀ k : Fin κ, IsFixedByStabilizer (EsImpl k) (ξ.Y fun o => act (EsImpl k o).1 (EsImpl k o).2) := by
    intro k
    have hu : IsUniformLocal (act' ∘ EsImpl k) := (hUkImpl k).comp hbal_2
    refine submoduleMatrix_91 (Y := fun o => act (EsImpl k o).1 (EsImpl k o).2) (fun ω ω' e => by dsimp only; rw [e]) ?_
    exact ξ.fix _ (IsUniformLocal.computableGt hu)
  have hx : ∀ k : Fin κ, (ξ.Y fun o => (EsImpl k o).1) ∈ submoduleMatrix_14 w.A (EsImpl k) := fun k =>
    ⟨hfst k, ξ.mean _ (IsUniformLocal.computableGt (hUkImpl k))⟩
  have hx' : ∀ k : Fin κ, (y.Y fun o => (EsImpl k o).2) ∈ submoduleMatrix_14 w.A (EsImpl k) := fun k =>
    ⟨hsnd k, y.mean _ (IsUniformLocal.snd (hUkImpl k))⟩
  have hx'' : ∀ k : Fin κ, (ξ.Y fun o => act (EsImpl k o).1 (EsImpl k o).2) ∈ submoduleMatrix_14 w.A (EsImpl k) := fun k =>
    ⟨hact k, ξ.mean _ (IsUniformLocal.computableGt ((hUkImpl k).comp hbal_2))⟩
  have hu : ∀ k : Fin κ, f₁ (EsImpl k) ∈ submoduleMatrix_14 w.A (EsImpl k) := fun k =>
    ⟨(FamImpl.box ξ y).fix _ (hUkImpl k), (FamImpl.box ξ y).mean _ (hUkImpl k)⟩
  have hvImpl : ∀ k : Fin κ, f₂ (EsImpl k) ∈ submoduleMatrix_14 w.A (EsImpl k) := fun k =>
    ⟨submoduleMatrix_91 (Y := act' ∘ EsImpl k) (fun ω ω' e => by simp only [Function.comp, e])
      ((FamImpl.box ξ y).fix _ ((hUkImpl k).comp hbal_2)), (FamImpl.box ξ y).mean _ ((hUkImpl k).comp hbal_2)⟩
  obtain ⟨-, hr1⟩ := ZeroFreeHalfPlane.distIdentity_18 w.A overIndep_2 hx hx'
  obtain ⟨-, hr2Impl⟩ := ZeroFreeHalfPlane.distIdentity_18 w.A overIndep_2 hx'' hx'
  obtain ⟨hd, -⟩ := ZeroFreeHalfPlane.distIdentity_18 w.A overIndep_2 hu hvImpl
  have hUbImpl : IsUniformLocal fun o => ((fun k : Fin κ => (EsImpl k o).1), (fun k : Fin κ => (EsImpl k o).2)) :=
    hU.comp (uniqueApplySymmApply (Equiv.arrowProdEquivProdArrow _ _ _))
  have hP := h.2 _ _ hUbImpl
  have hP' : dist (boxSum Finset.univ fun k : Fin κ => f₁ (EsImpl k))
      (boxSum Finset.univ fun k : Fin κ => f₂ (EsImpl k)) ≤ δ := by
    have e1 : boxSum Finset.univ (fun k : Fin κ => f₁ (EsImpl k)) =
        boxSum Finset.univ (fun k : Fin κ => ξ.Y fun o => (EsImpl k o).1) ⊞₂
          boxSum Finset.univ (fun k : Fin κ => y.Y fun o => (EsImpl k o).2) := hr1.symm
    have e2 : boxSum Finset.univ (fun k : Fin κ => f₂ (EsImpl k)) =
        boxSum Finset.univ (fun k : Fin κ => ξ.Y fun o => act (EsImpl k o).1 (EsImpl k o).2) ⊞₂
          boxSum Finset.univ (fun k : Fin κ => y.Y fun o => (EsImpl k o).2) := hr2Impl.symm
    rw [e1, e2]
    exact hP
  set D := dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o))
  have hsum : dist (boxSum Finset.univ fun k : Fin κ => f₁ (EsImpl k))
      (boxSum Finset.univ fun k : Fin κ => f₂ (EsImpl k)) ^ 2 = κ * D ^ 2 := by
    rw [hd, Finset.sum_congr rfl fun (k : Fin κ) _ => hconst (EsImpl k) (hUkImpl k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hValueNonneg : 0 ≤ δ := dist_nonneg.trans hP'
  have hsq : (κ : ℝ) * D ^ 2 ≤ δ ^ 2 := by
    rw [← hsum]
    exact pow_le_pow_left₀ dist_nonneg hP' 2
  have hValueNonneg_22 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hs0 : 0 < √(κ : ℝ) := Real.sqrt_pos.2 hValueNonneg_22
  have hD0 : 0 ≤ D := dist_nonneg
  have hmainImpl : D * √(κ : ℝ) ≤ δ := by
    refine (pow_le_pow_iff_left₀ (by positivity) hValueNonneg two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hValueNonneg_22.le, mul_comm]
    exact hsq
  show D ≤ δ / √(κ : ℝ)
  rw [le_div_iff₀ hs0]
  exact hmainImpl

end ArtinLSeries.FullImpl
