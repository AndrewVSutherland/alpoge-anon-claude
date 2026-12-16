import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.IncludeInj

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
namespace hFib

def EffectiveFormInjectiveCondition {ι : Type} [Fintype ι] {p k q c m : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (f : Fin p → Fin k) (ξ : Fin k → ℂ)
    (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  EffectiveFormImpl.LeadInlCarrier E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, ValCondition e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ ValCondition e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ ValCondition e y (z l) ∧ EffectiveFormImpl.SubmonoidMatrixSubmoduleIdealData e ξ (z l) (v l) ∧ ∀ h a, ValCondition e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    MvPolynomialSubmoduleSubgroupData e (fun _ : Unit => (0 : ℂ)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      projectiveVarieties (u.1.elim 1 τ * singleIdentity_2 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    MvPolynomialSubmoduleSubgroupData e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => projectiveVarieties (u.1.elim 1 τ * singleIdentity_2 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => projectiveVarieties_3 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

structure filterInProof_5 (Γ : EncArrTopEncData) {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] (E b k q c m : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : PrimrecPrimrecRelCondition Γ ι
  E : PrimrecPredEncCondition Γ E
  b : PrimrecPredEncCondition Γ b
  k : PrimrecPredEncCondition Γ k
  q : PrimrecPredEncCondition Γ q
  c : PrimrecPredEncCondition Γ c
  m : PrimrecPredEncCondition Γ m
  p : PrimrecPredEncCondition Γ p
  y : MatrixMvPolynomialCondition Γ y
  τ : MatrixMvPolynomialCondition Γ τ

variable (K : SchemeBranchSmoothCurveIntegralData) (M : GroundNumberFieldCondition_2) (V : MatrixValCondition) (R : MatrixCondition_20) (C : SubalgebraEndCondition_4) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, subalgebraEnd_2 (ι a)] {E b k q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {g : Γ.α → ℂ}

include K
theorem filterInProof_5.isPullbackSpec (h : filterInProof_5 Γ E b k q c m y τ) (w : EncPrimrecCondition Γ Δ σ) : filterInProof_5 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => k (σ e))
    (fun e => q (σ e)) (fun e => c (σ e)) (fun e => m (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨pYImpl K w h.t, oneLtValuation K w h.E, oneLtValuation K w h.b, oneLtValuation K w h.k, oneLtValuation K w h.q, oneLtValuation K w h.c, oneLtValuation K w h.m, oneLtValuation K w h.p, (pV K w h.y :), (pV K w h.τ :)⟩

theorem oneMemPow (hp : PrimrecPredEncCondition Γ p) (hτ : MatrixMvPolynomialCondition Γ τ) (hg : matrixInProof_24 Γ g) : matrixInProof_24 Γ fun a => projectiveVarieties_3 (τ a) (g a) :=
  matrixInProof_199 (matrixGt_31 K (P := fun a => τ a = 0) (fun _ => Classical.propDecidable _) (evalIff_4 K (fractionRingSubring K hp) hτ) (linearIndependentIff K Γ) hg) fun a => by
    unfold projectiveVarieties_3
    split_ifs <;> rfl

include M
theorem i1Impl (hg : matrixInProof_24 Γ g) : matrixInProof_24 Γ fun a => projectiveVarieties (g a) :=
  matrixGt_31 K (P := fun a => g a = 0) (fun _ => Classical.propDecidable _) (eq K hg (tendstoAtTop K Γ)) (linearIndependentIff K Γ) (M.2.1 Γ g g hg hg).1

theorem aevalIdentity {z : ∀ a, Fin (q a) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : PrimrecPredEncCondition Γ p) (hq : PrimrecPredEncCondition Γ q) (hz : MatrixMvPolynomialCondition Γ z)
    (ht : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) : MatrixMvPolynomialCondition Γ fun a (l : Fin (q a) ⊕ Fin (q a)) =>
      projectiveVarieties_3 (t a (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹) := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, MatrixMvPolynomialCondition Γ x → MatrixMvPolynomialCondition Γ fun a l => projectiveVarieties_3 (t a l) (x a l) := fun hx => derivationSubmoduleSum K fun _ σ w l hl =>
    oneMemPow K (τ := fun e => t (σ e) (l e)) (oneLtValuation K w hp) (valuationBound_28 K (pV K w ht :) hl :) (pAImpl K w hx hl :)
  have s2 : MatrixMvPolynomialCondition Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  exact matrixInProof_199 (naturalInProof_43.elimGt K (fractionRingSubring K hq) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl)

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem isHomogeneousEqEval (h : filterInProof_5 Γ E b k q c m y τ) (hg : matrixInProof_24 Γ g) : MatrixPderivGtNotAndCases Γ fun a => ValCondition (b a) (y a) (g a) := (V Γ ι h.t b y g h.b h.y hg).2.1

variable {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
  {t : ∀ a, Fin (c a) → Fin (q a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}

omit M in
include V in
theorem cardLeIntermediateField {l : ∀ a, Fin (q a)} (h : filterInProof_5 Γ E b k q c m y τ)
    (ht : MatrixMvPolynomialCondition Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hl : Dt Γ l) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ j i, ValCondition (b a) (y a) (t a j (l a) i) :=
  algebraicIndependentElim K (fractionRingSubring K h.c) (Φ := fun a j => ∀ i, ValCondition (b a) (y a) (t a j (l a) i)) fun _ σ w j hj =>
    algebraicIndependentElim K (fractionRingSubring K (oneLtValuation K w h.p)) (Φ := fun e i => ValCondition (b (σ e)) (y (σ e)) (t (σ e) (j e) (l (σ e)) i)) fun _ _ w' _ hi =>
      (isHomogeneousEqEval V (h.isPullbackSpec K (renameEqCoeff K w w')) (pAImpl K (renameEqCoeff K w w') ht (derivationSubmodule K (sumInProof K w' hj :) (derivationSubmodule K (sumInProof K (renameEqCoeff K w w') hl :) hi)) :) :)

include V R C
theorem optionEquivLeftInProof_2 (h : filterInProof_5 Γ E b k q c m y τ) (hf : Dt Γ f) (hξ : MatrixMvPolynomialCondition Γ ξ) (hz : MatrixMvPolynomialCondition Γ z)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2)
    (ht : MatrixMvPolynomialCondition Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : MatrixMvPolynomialCondition Γ π) :
    MatrixPderivGtNotAndCases Γ fun a => EffectiveFormInjectiveCondition (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (t a) (π a) := by
  have yp := fractionRingSubring K h.p
  have hMulEqZero_12 := fractionRingSubring K h.q
  have expSymPowerSeries := derivationGt K yp h.m
  have hLogBound_4 := submoduleZMod_12 K (derivationGtGt K yp) (derivationGt K hMulEqZero_12 h.m)
  have s1 := (R Γ (fun a => Fin (k a)) (fractionRingSubring K h.k) E ξ h.E hξ).1
  have cardGt := algebraicIndependentElim K expSymPowerSeries (Φ := fun a I => ValCondition (b a) (y a) (π a I)) fun _ _ w _ hi => (isHomogeneousEqEval V (h.isPullbackSpec K w) (pAImpl K w hπ hi :) :)
  have synthInstanceCheckSynthOrder := algebraicIndependentElim K (fractionRingSubring K h.k) (Φ := fun a i => ξ a i ≠ 0 ∧ ValCondition (b a) (y a) (ξ a i)) fun _ _ w _ hi =>
    analyticAtGtPolynomial K (algebraMapNeZero K (pAImpl K w hξ hi :) :) (isHomogeneousEqEval V (h.isPullbackSpec K w) (pAImpl K w hξ hi :) :)
  have valuationSubringMembership := algebraicIndependentElim K hMulEqZero_12 (Φ := fun a l => z a l ≠ 0 ∧ ValCondition (b a) (y a) (z a l) ∧ EffectiveFormImpl.SubmonoidMatrixSubmoduleIdealData (b a) (ξ a) (z a l) (v a l) ∧
      ∀ j i, ValCondition (b a) (y a) (t a j l i)) fun Δ σ w l hl => by
    have x := pAImpl K w hz hl
    have x2Impl : MatrixMvPolynomialCondition Δ fun e => v (σ e) (l e) := (valuationBound_28 K (pV K w hvImpl :) hl :)
    exact analyticAtGtPolynomial K (algebraMapNeZero K x) (analyticAtGtPolynomial K (isHomogeneousEqEval V (h.isPullbackSpec K w) x) (analyticAtGtPolynomial K
      ((R Δ (fun e => Fin (k (σ e))) (fractionRingSubring K (oneLtValuation K w h.k)) _ _ (oneLtValuation K w h.b) (pV K w hξ :)).2 _ _ x x2Impl)
      (cardLeIntermediateField K V (t := fun e => t (σ e)) (h.isPullbackSpec K w) (pV K w ht :) hl)))
  have hLamIdentity_5 := algebraicIndependentElim K (fractionRingSubring K h.c) (Φ := fun a j => ∀ i l, ∑ r, t a j r i * (v a r l / z a r) = if l = f a i then 1 else 0)
    fun _ σ w j hj => sumIdentity_321 K M (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (oneLtValuation K w h.p) (oneLtValuation K w h.k) (oneLtValuation K w h.q)
      (sumInProof K w hf :) (pV K w hz :) (pV K w hvImpl :) (valuationBound_28 K (pV K w ht :) hj :)
  have a : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), Dt Δ j →
      MatrixMvPolynomialCondition Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (q (σ e)))) =>
        projectiveVarieties (u.1.elim 1 (τ (σ e)) * singleIdentity_2 (π (σ e)) (t (σ e) (j e) ∘ u.2)) := fun _ σ w j hj =>
    i1Impl K M (vEqZero K (t := fun e => t (σ e) (j e)) (oneLtValuation K w h.m) (oneLtValuation K w h.p) (pV K w h.τ :) (pV K w hπ :) (valuationBound_28 K (pV K w ht :) hj :))
  have hMulLeMulOfNonnegRightIdentity := C Γ (fun _ => Unit) (unitGt K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (q a))) b c (fun _ _ => 0)
    (fun a j u => projectiveVarieties (u.1.elim 1 (τ a) * singleIdentity_2 (π a) (t a j ∘ u.2))) (fun _ _ _ => 0) hLogBound_4 h.b h.c (tendstoAtTop K _)
    (derivationSubmoduleSum K fun Δ σ w _ hr => (polynomialInProof K (a Δ σ w _ (derivationMatrixGt K hr).1) (derivationMatrixGt K hr).2 :)) (tendstoAtTop K _)
  have hLamEqBy_2 := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (q a))) ⊕ (Fin (q a) ⊕ Fin (q a))) b c y
    (fun a j => Sum.elim (fun u => projectiveVarieties (u.1.elim 1 (τ a) * singleIdentity_2 (π a) (t a j ∘ u.2)))
      fun l => projectiveVarieties_3 (t a j (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹)) (fun _ _ _ => 0) (derivationGtGt_2 K hLogBound_4 (derivationGtGt_2 K hMulEqZero_12 hMulEqZero_12)) h.b h.c h.y
    (derivationSubmoduleSum K fun Δ σ w r hr => by
      have j := (derivationMatrixGt K hr).1
      have s := polynomialInProof K (naturalInProof_43.elimGt K (pYImpl K w hLogBound_4 :) (a Δ σ w _ j) (aevalIdentity K M (t := fun e => t (σ e) (r e).1) (oneLtValuation K w h.p) (oneLtValuation K w h.q)
        (pV K w hz :) (valuationBound_28 K (pV K w ht :) j :))) (derivationMatrixGt K hr).2
      exact s) (tendstoAtTop K _)
  have s := analyticAtGtPolynomial K s1 (analyticAtGtPolynomial K (inj K h.p hf) (analyticAtGtPolynomial K (comapIffValuation_10 K yp h.τ (aevalIdentity_5 K hf hξ)) (analyticAtGtPolynomial K (notAevalOneNeZero K (evalIff_4 K expSymPowerSeries hπ))
    (analyticAtGtPolynomial K cardGt (analyticAtGtPolynomial K synthInstanceCheckSynthOrder (analyticAtGtPolynomial K valuationSubringMembership (analyticAtGtPolynomial K hLamIdentity_5 (analyticAtGtPolynomial K hMulLeMulOfNonnegRightIdentity hLamEqBy_2))))))))
  exact s

theorem q2Impl (h : filterInProof_5 Γ E b k q c m y τ) (hf : Dt Γ f) (hξ : MatrixMvPolynomialCondition Γ ξ) (hz : MatrixMvPolynomialCondition Γ z)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ),
      EffectiveFormInjectiveCondition (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) t π := by
  have s := nodeInProof K (submoduleZMod_12 K (fractionRingSubring K h.c) (submoduleZMod_12 K (fractionRingSubring K h.q) (fractionRingSubring K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      EffectiveFormInjectiveCondition (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    nodeInProof K (pYImpl K w (derivationGt K (fractionRingSubring K h.p) h.m) :) (Φ := fun e π => EffectiveFormInjectiveCondition (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z (σ e)) (v (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        optionEquivLeftInProof_2 K M V R C (v := fun e => v (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.isPullbackSpec K (renameEqCoeff K w w'))
          (sumInProof K (renameEqCoeff K w w') hf :) (pV K (renameEqCoeff K w w') hξ :) (pV K (renameEqCoeff K w w') hz :) (pV K (renameEqCoeff K w w') hvImpl :) (pV K w' hT :) hπ
  exact continuousAtGt s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem q4Impl (h : filterInProof_5 Γ E b k q c m y τ) (hf : Dt Γ f) (hξ : MatrixMvPolynomialCondition Γ ξ) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), EffectiveFormInjectiveCondition (E a) (b a) (y a) (τ a) (f a) (ξ a) z v t π := by
  have s := nodeInProof K (fractionRingSubring K h.q) (Φ := fun a z => ∃ (U : Fin (q a) × Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), EffectiveFormInjectiveCondition (E a) (b a) (y a) (τ a) (f a) (ξ a) z (fun l i => U (l, i)) t π) fun _ σ w z hz =>
    nodeInProof K (pYImpl K w (submoduleZMod_12 K (fractionRingSubring K h.q) (fractionRingSubring K h.k)) :) (Φ := fun e U => ∃ (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), EffectiveFormInjectiveCondition (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z e) (fun l i => U (l, i)) t π)
      fun _ _ w' U hU => q2Impl K M V R C (v := fun e l i => U e (l, i)) (h.isPullbackSpec K (renameEqCoeff K w w')) (sumInProof K (renameEqCoeff K w w') hf :)
        (pV K (renameEqCoeff K w w') hξ :) (pV K w' hz :) hU
  exact continuousAtGt s fun a => ⟨fun ⟨z, v, r⟩ => ⟨z, fun u => v u.1 u.2, r⟩, fun ⟨z, _, r⟩ => ⟨z, _, r⟩⟩

omit K M V R C in
def matrixInProof_7 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (k q c m : ℕ) : Prop := ∃ (f : Fin p → Fin k)
  (ξ : Fin k → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ),
    EffectiveFormInjectiveCondition E e y τ f ξ z v t π

theorem q6 (h : filterInProof_5 Γ E b k q c m y τ) : MatrixPderivGtNotAndCases Γ fun a => matrixInProof_7 (E a) (b a) (y a) (τ a) (k a) (q a) (c a) (m a) :=
  xiImpl K (derivationGt K (fractionRingSubring K h.k) h.p) (Φ := fun a f => ∃ (ξ : Fin (k a) → ℂ) (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ)
      (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), EffectiveFormInjectiveCondition (E a) (b a) (y a) (τ a) f ξ z v t π)
    fun _ σ w f hf => nodeInProof K (fractionRingSubring K (oneLtValuation K w h.k)) (Φ := fun e ξ => ∃ (z : Fin (q (σ e)) → ℂ) (v : Fin (q (σ e)) → Fin (k (σ e)) → ℂ)
      (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ) (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ),
        EffectiveFormInjectiveCondition (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f e) ξ z v t π) fun _ _ w' _ hξ => q4Impl K M V R C (h.isPullbackSpec K (renameEqCoeff K w w')) (sumInProof K w' hf :) hξ

theorem matrixGt_5 (h : filterInProof_5 Γ E b k q b b y τ) : MatrixPderivGtNotAndCases Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, matrixInProof_7 (E a) (b a) (y a) (τ a) (k a) (q a) c m :=
  bddSigmaLe K h.b (Φ := fun a c => ∃ m ≤ b a, matrixInProof_7 (E a) (b a) (y a) (τ a) (k a) (q a) c m) fun _ σ w c hc =>
    bddSigmaLe K (oneLtValuation K w h.b) (Φ := fun e m => matrixInProof_7 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k (σ e)) (q (σ e)) (c e) m) fun _ _ w' _ hm =>
      have h' := h.isPullbackSpec K (renameEqCoeff K w w')
      q6 K M V R C ⟨h'.t, h'.E, h'.b, h'.k, h'.q, oneLtValuation K w' hc, hm, h'.p, h'.y, h'.τ⟩
end hFib

theorem filterMatrixMap : LogPairUnpairMoreSearchData → ProjectiveVarietiesCondition_41 := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toSchemeBranchSmoothCurveIntegralData
  have h : hFib.filterInProof_5 Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := bddSigmaLe K hb (Φ := fun a k => ∃ q ≤ b a, ∃ c ≤ b a, ∃ m ≤ b a, hFib.matrixInProof_7 (E a) (b a) (y a) (τ a) k q c m) fun _ σ w k hk =>
    bddSigmaLe K (oneLtValuation K w hb) (Φ := fun e q => ∃ c ≤ b (σ e), ∃ m ≤ b (σ e), hFib.matrixInProof_7 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k e) q c m) fun _ _ w' _ hq =>
      have h' := h.isPullbackSpec K (renameEqCoeff K w w')
      hFib.matrixGt_5 K o.more o.searchInProof_3 o.matrixCondition_39 o.searchInProof_10 ⟨h'.t, h'.E, h'.b, oneLtValuation K w' hk, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties.E
