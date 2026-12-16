import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.ComputableSearch.PropDecidableMore

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 ProjectiveVarieties.E ProjectiveVarieties.E.hFib
namespace NumberFieldLamCondition

def Bd {ι : Type} [Fintype ι] {p q c m : ℕ} (E k : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ) (Ξ : Fin c → Fin p × Fin q → ℂ)
    (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  EffectiveFormImpl.LeadInlCarrier E τ ∧ π ≠ 0 ∧ (∀ I, ValCondition k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ ValCondition k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ ValCondition k y (z l) ∧ EffectiveFormImpl.SubmonoidMatrixSubmoduleIdealData k τ (z l) (v l)) ∧ (∀ h, (∀ u, ValCondition k y (Ξ h u)) ∧ ∀ a b, ValCondition k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ ElimCondition_2 k y τ π z Ξ t

variable (K : SchemeBranchSmoothCurveIntegralData) (M : GroundNumberFieldCondition_2) (V : MatrixValCondition) (R : MatrixCondition_20) (C : SubalgebraEndCondition_4) {Γ : EncArrTopEncData} {ι : Γ.α → Type}
  [∀ a, subalgebraEnd_2 (ι a)] {E b q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (p a) → ℂ}

include K
theorem powBoundInProof {f g : Γ.α → ℂ} (hf : matrixInProof_24 Γ f) (hg : matrixInProof_24 Γ g) : matrixInProof_24 Γ fun a => projectiveVarieties_3 ![f a] (g a) :=
  matrixInProof_199 (matrixGt_31 K (P := fun a => f a = 0) (fun _ => Classical.propDecidable _) (eq K hf (tendstoAtTop K Γ)) (linearIndependentIff K Γ) hg) fun a => by
    by_cases e : f a = 0 <;> simp [projectiveVarieties_3, e]

include M
theorem detNeAlgebraMap {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} (hp : PrimrecPredEncCondition Γ p) (hq : PrimrecPredEncCondition Γ q) (hz : MatrixMvPolynomialCondition Γ z) (powerSeriesCoeff_13 : MatrixMvPolynomialCondition Γ Ξ) :
    (MatrixMvPolynomialCondition Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => projectiveVarieties_3 ![Ξ a (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹)) ∧
      MatrixMvPolynomialCondition Γ fun a (u : Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a)) => (Ξ a (u.elim id id))⁻¹ := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, MatrixMvPolynomialCondition Γ x → MatrixMvPolynomialCondition Γ fun a (u : Fin (p a) × Fin (q a)) => projectiveVarieties_3 ![Ξ a u] (x a u.2) := fun hx => derivationSubmoduleSum K fun _ _ w _ hu =>
    powBoundInProof K (pAImpl K w powerSeriesCoeff_13 hu :) (pAImpl K w hx (derivationMatrixGt K hu).2 :)
  have s2 : MatrixMvPolynomialCondition Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  have s3Impl : MatrixMvPolynomialCondition Γ fun a u => (Ξ a u)⁻¹ := (M.2.1 _ _ _ powerSeriesCoeff_13 powerSeriesCoeff_13).1
  exact ⟨matrixInProof_199 (naturalInProof_43.elimGt K (submoduleZMod_12 K (fractionRingSubring K hp) (fractionRingSubring K hq)) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl),
    matrixInProof_199 (naturalInProof_43.elimGt K (submoduleZMod_12 K (fractionRingSubring K hp) (fractionRingSubring K hq)) s3Impl s3Impl) (by rintro ⟨a, l | l⟩ <;> rfl)⟩

variable [∀ a, Fintype (ι a)]
include V
theorem row {Ξ : ∀ a, Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : filterInProof_5 Γ E b b q c m y τ) (hz : MatrixMvPolynomialCondition Γ z)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2) (powerSeriesCoeff_13 : MatrixMvPolynomialCondition Γ Ξ) (ht : MatrixMvPolynomialCondition Γ fun a (r : Fin (p a) × Fin (p a)) => t a r.1 r.2) :
    MatrixPderivGtNotAndCases Γ fun a => (∀ u, ValCondition (b a) (y a) (Ξ a u)) ∧ ∀ i k, ValCondition (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0 :=
  analyticAtGtPolynomial K (algebraicIndependentElim K (submoduleZMod_12 K (fractionRingSubring K h.p) (fractionRingSubring K h.q)) (Φ := fun a u => ValCondition (b a) (y a) (Ξ a u)) fun _ _ w _ hi => (isHomogeneousEqEval V (h.isPullbackSpec K w) (pAImpl K w powerSeriesCoeff_13 hi :) :))
    (algebraicIndependentElim K (fractionRingSubring K h.p) (Φ := fun a i => ∀ k, ValCondition (b a) (y a) (t a i k) ∧ ∑ j, t a j i * ∑ l, Ξ a (j, l) * (v a l k / z a l) = if k = i then 1 else 0) fun _ σ s i hi =>
      algebraicIndependentElim K (fractionRingSubring K (oneLtValuation K s h.p)) (Φ := fun e k => ValCondition (b (σ e)) (y (σ e)) (t (σ e) (i e) k) ∧
          ∑ j, t (σ e) j (i e) * ∑ l, Ξ (σ e) (j, l) * (v (σ e) l k / z (σ e) l) = if k = i e then 1 else 0) fun _ ρ s' k hk => by
        have s₂ := renameEqCoeff K s s'
        have a := uniformPoints_3 K (fractionRingSubring K (oneLtValuation K s₂ h.p)) (x := fun e j => t (σ (ρ e)) j (i (ρ e)) * ∑ l, Ξ (σ (ρ e)) (j, l) * (v (σ (ρ e)) l (k e) / z (σ (ρ e)) l))
          fun _ θ s₃ j hj => evalGtIdentity K (pAImpl K (renameEqCoeff K s₂ s₃) ht (derivationSubmodule K hj (sumInProof K (renameEqCoeff K s' s₃) hi :)) :)
            (uniformPoints_3 K (fractionRingSubring K (oneLtValuation K (renameEqCoeff K s₂ s₃) h.q)) (x := fun e l => Ξ (σ (ρ (θ e))) (j e, l) * (v (σ (ρ (θ e))) l (k (θ e)) / z (σ (ρ (θ e))) l)) fun _ _ s₄ _ hl =>
              evalGtIdentity K (pAImpl K (renameEqCoeff K (renameEqCoeff K s₂ s₃) s₄) powerSeriesCoeff_13 (derivationSubmodule K (sumInProof K s₄ hj :) hl) :)
                (M.2.1 _ _ _ (pAImpl K (renameEqCoeff K (renameEqCoeff K s₂ s₃) s₄) hvImpl (derivationSubmodule K hl (sumInProof K (renameEqCoeff K s₃ s₄) hk :)) :) (pAImpl K (renameEqCoeff K (renameEqCoeff K s₂ s₃) s₄) hz hl :)).2)
        exact analyticAtGtPolynomial K (isHomogeneousEqEval V (h.isPullbackSpec K s₂) (pAImpl K s₂ ht (derivationSubmodule K (sumInProof K s' hi :) hk) :) :) (eq K a (matrixGt_31 K _ (contDiffAtInProof K hk (sumInProof K s' hi :)) (linearIndependentIff K _) (tendstoAtTop K _))))

variable {Ξ : ∀ a, Fin (c a) → Fin (p a) × Fin (q a) → ℂ} {t : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}
include R C
theorem valuationLePow (h : filterInProof_5 Γ E b b q c m y τ) (hz : MatrixMvPolynomialCondition Γ z) (hvImpl : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (powerSeriesCoeff_13 : MatrixMvPolynomialCondition Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2)
    (ht : MatrixMvPolynomialCondition Γ fun a (r : Fin (c a) × Fin (p a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : MatrixMvPolynomialCondition Γ π) :
    MatrixPderivGtNotAndCases Γ fun a => Bd (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (t a) (π a) := by
  have yp := fractionRingSubring K h.p
  have hMulEqZero_12 := submoduleZMod_12 K yp (fractionRingSubring K h.q)
  have expSymPowerSeries := derivationGt K yp h.m
  have hLogBound_4 := submoduleZMod_12 K (derivationGtGt K yp) expSymPowerSeries
  have pointSubmodule_2 := derivationGtGt_2 K hLogBound_4 hMulEqZero_12
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have cardGt := algebraicIndependentElim K expSymPowerSeries (Φ := fun a I => ValCondition (b a) (y a) (π a I)) fun _ _ w _ hi => (isHomogeneousEqEval V (h.isPullbackSpec K w) (pAImpl K w hπ hi :) :)
  have synthInstanceCheckSynthOrder := algebraicIndependentElim K yp (Φ := fun a i => τ a i ≠ 0 ∧ ValCondition (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    analyticAtGtPolynomial K (algebraMapNeZero K (pAImpl K w h.τ hi :) :) (isHomogeneousEqEval V (h.isPullbackSpec K w) (pAImpl K w h.τ hi :) :)
  have valuationSubringMembership := algebraicIndependentElim K (fractionRingSubring K h.q) (Φ := fun a l => z a l ≠ 0 ∧ ValCondition (b a) (y a) (z a l) ∧ EffectiveFormImpl.SubmonoidMatrixSubmoduleIdealData (b a) (τ a) (z a l) (v a l)) fun Δ σ w l hl => by
    have x := pAImpl K w hz hl
    have x2Impl : MatrixMvPolynomialCondition Δ fun e => v (σ e) (l e) := (valuationBound_28 K (pV K w hvImpl :) hl :)
    exact analyticAtGtPolynomial K (algebraMapNeZero K x) (analyticAtGtPolynomial K (isHomogeneousEqEval V (h.isPullbackSpec K w) x) ((R Δ (fun e => Fin (p (σ e))) (fractionRingSubring K (oneLtValuation K w h.p)) _ _ (oneLtValuation K w h.b) (pV K w h.τ :)).2 _ _ x x2Impl))
  have r : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), Dt Δ j → MatrixMvPolynomialCondition Δ fun e => Ξ (σ e) (j e) := fun _ _ w _ hj => (valuationBound_28 K (pV K w powerSeriesCoeff_13 :) hj :)
  have hLamIdentity_5 := algebraicIndependentElim K (fractionRingSubring K h.c) (Φ := fun a j => (∀ u, ValCondition (b a) (y a) (Ξ a j u)) ∧ ∀ i k, ValCondition (b a) (y a) (t a j i k) ∧
      ∑ r, t a j r i * ∑ l, Ξ a j (r, l) * (v a l k / z a l) = if k = i then 1 else 0) fun Δ σ w j hj =>
    row K M V (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (h.isPullbackSpec K w) (pV K w hz :) (pV K w hvImpl :) (r Δ σ w j hj) (valuationBound_28 K (pV K w ht :) hj :)
  have a : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), Dt Δ j →
      MatrixMvPolynomialCondition Δ fun e => oneLeValuation (τ (σ e)) (π (σ e)) (Ξ (σ e) (j e)) (t (σ e) (j e)) := fun Δ σ w j hj => by
    have a1 : MatrixMvPolynomialCondition Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e)))) => projectiveVarieties (u.1.elim 1 (τ (σ e)) * singleIdentity_2 (π (σ e)) (t (σ e) (j e) ∘ u.2)) :=
      i1Impl K M (vEqZero K (t := fun e => t (σ e) (j e)) (oneLtValuation K w h.m) (oneLtValuation K w h.p) (pV K w h.τ :) (pV K w hπ :) (valuationBound_28 K (pV K w ht :) hj :))
    have a2 : MatrixMvPolynomialCondition Δ fun e u => projectiveVarieties (Ξ (σ e) (j e) u) := i1Impl K M (r Δ σ w j hj)
    have s := naturalInProof_43.elimGt K (pYImpl K w hLogBound_4 :) a1 a2
    exact s
  have hMulLeMulOfNonnegRightIdentity := C Γ (fun _ => Unit) (unitGt K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) b c (fun _ _ => 0)
    (fun a j => oneLeValuation (τ a) (π a) (Ξ a j) (t a j)) (fun _ _ _ => 0) pointSubmodule_2 h.b h.c (tendstoAtTop K _)
    (derivationSubmoduleSum K fun Δ σ w _ hr => (polynomialInProof K (a Δ σ w _ (derivationMatrixGt K hr).1) (derivationMatrixGt K hr).2 :)) (tendstoAtTop K _)
  have hLamEqBy_2 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (p a)) ⊕ Fin (p a) × Fin (q a)) ⊕ (Fin (p a) × Fin (q a) ⊕ Fin (p a) × Fin (q a))) b c y
    (fun a j => Sum.elim (oneLeValuation (τ a) (π a) (Ξ a j) (t a j)) fun u => projectiveVarieties_3 ![Ξ a j (u.elim id id)] (u.elim (fun u => z a u.2) fun u => (z a u.2)⁻¹))
    (fun a j => Sum.elim (fun _ => 0) fun u => (Ξ a j (u.elim id id))⁻¹) (derivationGtGt_2 K pointSubmodule_2 (derivationGtGt_2 K hMulEqZero_12 hMulEqZero_12)) h.b h.c h.y
    (derivationSubmoduleSum K fun Δ σ w _ hr => by
      have j := (derivationMatrixGt K hr).1
      have s := polynomialInProof K (naturalInProof_43.elimGt K (pYImpl K w pointSubmodule_2 :) (a Δ σ w _ j) (detNeAlgebraMap K M (oneLtValuation K w h.p) (oneLtValuation K w h.q) (pV K w hz :) (r Δ σ w _ j)).1) (derivationMatrixGt K hr).2
      exact s)
    (derivationSubmoduleSum K fun Δ σ w _ hr => by
      have z0 : MatrixMvPolynomialCondition Δ fun e (_ : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (p (σ e))) ⊕ Fin (p (σ e)) × Fin (q (σ e))) => (0 : ℂ) := tendstoAtTop K _
      have s := polynomialInProof K (naturalInProof_43.elimGt K (pYImpl K w pointSubmodule_2 :) z0 (detNeAlgebraMap K M (oneLtValuation K w h.p) (oneLtValuation K w h.q) (pV K w hz :) (r Δ σ w _ (derivationMatrixGt K hr).1)).2) (derivationMatrixGt K hr).2
      exact s)
  have s := analyticAtGtPolynomial K s1 (analyticAtGtPolynomial K (notAevalOneNeZero K (evalIff_4 K expSymPowerSeries hπ)) (analyticAtGtPolynomial K cardGt (analyticAtGtPolynomial K synthInstanceCheckSynthOrder (analyticAtGtPolynomial K valuationSubringMembership (analyticAtGtPolynomial K hLamIdentity_5 (analyticAtGtPolynomial K hMulLeMulOfNonnegRightIdentity hLamEqBy_2))))))
  exact s

theorem q2Impl (h : filterInProof_5 Γ E b b q c m y τ) (hz : MatrixMvPolynomialCondition Γ z) (hvImpl : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (p a)) => v a r.1 r.2)
    (powerSeriesCoeff_13 : MatrixMvPolynomialCondition Γ fun a (r : Fin (c a) × Fin (p a) × Fin (q a)) => Ξ a r.1 r.2) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), Bd (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) t π := by
  have s := nodeInProof K (submoduleZMod_12 K (fractionRingSubring K h.c) (submoduleZMod_12 K (fractionRingSubring K h.p) (fractionRingSubring K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      Bd (E a) (b a) (y a) (τ a) (z a) (v a) (Ξ a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    nodeInProof K (pYImpl K w (derivationGt K (fractionRingSubring K h.p) h.m) :) (Φ := fun e π => Bd (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (v (σ e)) (Ξ (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        valuationLePow K M V R C (v := fun e => v (σ (ρ e))) (Ξ := fun e => Ξ (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.isPullbackSpec K (renameEqCoeff K w w'))
          (pV K (renameEqCoeff K w w') hz :) (pV K (renameEqCoeff K w w') hvImpl :) (pV K (renameEqCoeff K w w') powerSeriesCoeff_13 :) (pV K w' hT :) hπ
  exact continuousAtGt s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem q4Impl (h : filterInProof_5 Γ E b b q c m y τ) (hz : MatrixMvPolynomialCondition Γ z) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ (v : Fin (q a) → Fin (p a) → ℂ) (Ξ : Fin (c a) → Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), Bd (E a) (b a) (y a) (τ a) (z a) v Ξ t π := by
  have s := nodeInProof K (submoduleZMod_12 K (fractionRingSubring K h.q) (fractionRingSubring K h.p)) (Φ := fun a U => ∃ (W : Fin (c a) × Fin (p a) × Fin (q a) → ℂ) (t : Fin (c a) → Fin (p a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), Bd (E a) (b a) (y a) (τ a) (z a) (fun l i => U (l, i)) (fun j u => W (j, u)) t π) fun _ σ w U hU =>
    nodeInProof K (pYImpl K w (submoduleZMod_12 K (fractionRingSubring K h.c) (submoduleZMod_12 K (fractionRingSubring K h.p) (fractionRingSubring K h.q))) :) (Φ := fun e W => ∃ (t : Fin (c (σ e)) → Fin (p (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), Bd (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (z (σ e)) (fun l i => U e (l, i)) (fun j u => W (j, u)) t π)
      fun _ ρ w' W hW => q2Impl K M V R C (v := fun e l i => U (ρ e) (l, i)) (Ξ := fun e j u => W e (j, u)) (h.isPullbackSpec K (renameEqCoeff K w w')) (pV K (renameEqCoeff K w w') hz :) (pV K w' hU :) hW
  exact continuousAtGt s fun a => ⟨fun ⟨v, Ξ, r⟩ => ⟨fun u => v u.1 u.2, fun u => Ξ u.1 u.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩

omit K M V R C in
def MoreCondition {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (q c m : ℕ) : Prop := ∃ (z : Fin q → ℂ) (v : Fin q → Fin p → ℂ)
  (Ξ : Fin c → Fin p × Fin q → ℂ) (t : Fin c → Fin p → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ), Bd E e y τ z v Ξ t π

theorem matrixGt_5 (h : filterInProof_5 Γ E b b q b b y τ) : MatrixPderivGtNotAndCases Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, MoreCondition (E a) (b a) (y a) (τ a) (q a) c m :=
  bddSigmaLe K h.b (Φ := fun a c => ∃ m ≤ b a, MoreCondition (E a) (b a) (y a) (τ a) (q a) c m) fun _ σ w c hc =>
    bddSigmaLe K (oneLtValuation K w h.b) (Φ := fun e m => MoreCondition (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (q (σ e)) (c e) m) fun _ ρ w' m hm =>
      nodeInProof K (fractionRingSubring K (oneLtValuation K (renameEqCoeff K w w') h.q)) (Φ := fun e z => ∃ (v : Fin (q (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (Ξ : Fin (c (ρ e)) → Fin (p (σ (ρ e))) × Fin (q (σ (ρ e))) → ℂ)
        (t : Fin (c (ρ e)) → Fin (p (σ (ρ e))) → Fin (p (σ (ρ e))) → ℂ) (π : (Fin (m e) → Fin (p (σ (ρ e)))) → ℂ),
          Bd (E (σ (ρ e))) (b (σ (ρ e))) (y (σ (ρ e))) (τ (σ (ρ e))) z v Ξ t π) fun _ _ w₃ _ hz =>
        have h' := h.isPullbackSpec K (renameEqCoeff K (renameEqCoeff K w w') w₃)
        q4Impl K M V R C ⟨h'.t, h'.E, h'.b, h'.b, h'.q, oneLtValuation K (renameEqCoeff K w' w₃) hc, oneLtValuation K w₃ hm, h'.p, h'.y, h'.τ⟩ hz
end NumberFieldLamCondition

theorem filterMapInProof : EffectiveData → ProjectiveVarietiesCondition_49 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toSchemeBranchSmoothCurveIntegralData
  have h : hFib.filterInProof_5 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := bddSigmaLe K hb (Φ := fun a q => ∃ c ≤ b a, ∃ m ≤ b a, NumberFieldLamCondition.MoreCondition (E a) (b a) (y a) (τ a) q c m) fun _ _ w _ hq =>
    have h' := h.isPullbackSpec K w
    NumberFieldLamCondition.matrixGt_5 K o.more o.searchInProof_3 o.matrixCondition_39 o.searchInProof_10 ⟨h'.t, h'.E, h'.b, h'.b, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties.C
