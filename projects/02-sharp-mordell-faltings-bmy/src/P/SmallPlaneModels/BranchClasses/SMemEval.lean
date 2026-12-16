module
public import P.SmallPlaneModels.BranchClasses.SizeLePow2
public import P.SmallPlaneModels.BranchClasses.TransitionMap
public import P.SmallPlaneModels.BranchClasses.ForallIrred

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : ProjectiveVarietiesCondition_2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} {i b : ℕ} {σ : DepTauCardDepData}

private theorem arithmeticInProof_284 (c : σ.Γ) : NumberFieldIdealCondition_2 (ι := σ.EqnNumUnitIrredCases) fun _ _ x => DepTauCardDepData.kerEqIdeal x c :=
  fun _ _ _ _ f x => DepTauCardDepData.mapRingHomIdentity_4 f x c

private theorem arithmeticInProof_363 (c : σ.Γ) (t : σ.mvPowerSeries_2) : NumberFieldIdealCondition_2 (ι := σ.EqnNumUnitIrredCases) fun _ _ x => DepTauCardDepData.polynomialMvPolynomial_4 x c t :=
  fun _ _ _ _ f x => DepTauCardDepData.mapRingHomIdentity_6 f x c t

private theorem derivativeChartSize (c : σ.Γ) :
    NumberFieldIdealCondition_2 (ι := σ.EqnNumUnitIrredCases) fun _ _ x => σ.derivativeInProof_3 (DepTauCardDepData.kerEqIdeal x) (DepTauCardDepData.chartSize_2 x) c :=
  DepTauCardDepData.derivativeGt arithmeticInProof_284 (fun t => arithmeticInProof_363 σ.chartSize t) c

private theorem mapRingHomIff {S : Type} [CommRing S] (f : R →+* S) (E : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y])
    (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) :
    σ.ModelDerivationCondition (fun c => (E c).map (mapRingHom f)) (fun t => (N t).map (mapRingHom f)) c k
        (u.map (mapRingHom f)) (u'.map (mapRingHom f)) ↔
      (E σ.chartSize).map (mapRingHom f) ∣ (u * (N (σ.s c 0) ^ (σ.irredInProof + 2) * σ.derivativeInProof_3 E N c ^ σ.irredInProof) ^ k -
        σ.irredInProof_2 N c (k * σ.irredInProof ^ 2) u' *
          (σ.arithmeticGtChartSize E N c * derivative (E σ.chartSize) ^ (σ.irredInProof - 1)) ^ k).map (mapRingHom f) := by
  simp only [DepTauCardDepData.ModelDerivationCondition]
  rw [DepTauCardDepData.mapRingHomIdentity_3, DepTauCardDepData.mapRingHomIdentity_8, DepTauCardDepData.mapRingHomIdentity_10, derivative_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

variable (hG : ValuationCondition G)
include hG

private theorem arithmeticGt_16 (h : UnivSupCondition_2 ν (G^[i + 10] b) π ρ) {x : σ.EqnNumUnitIrredCases → R} {P E : ClosedCarrier σ.EqnNumUnitIrredCases}
    (hP : NumberFieldIdealCondition_2 P) (hE : NumberFieldIdealCondition_2 E) (hm : (P R x).Monic) (hPs : ν.finsuppEqAdd.size (P R x) ≤ G^[i] b)
    (submoduleSpanInProof_53 : ν.finsuppEqAdd.size (E R x) ≤ G^[i] b) (hd : P B (fun l => ρ (x l)) ∣ E B fun l => ρ (x l)) :
    P A (fun l => π (x l)) ∣ E A fun l => π (x l) := by
  rw [hP R B ρ x, hE R B ρ x] at hd
  rw [hP R A π x, hE R A π x]
  exact h.mapRingHomDivisibility hG hm hPs submoduleSpanInProof_53 hd

private theorem mapRingHomGt_5 (h : UnivSupCondition_2 ν (G^[i + 6] b) π ρ) {x : σ.EqnNumUnitIrredCases → R} {α : Type} [DecidableEq α]
    {d : ℕ} {l : α → ArithmeticCarrier_4 d → σ.EqnNumUnitIrredCases} {v : α → ClosedCarrier σ.EqnNumUnitIrredCases} (hvImpl : ∀ a, NumberFieldIdealCondition_2 (v a))
    (hd : d ≤ G^[i] b) (hx : ∀ w, ν.size (x w) ≤ G^[i] b) (hvs : ∀ a, ν.finsuppEqAdd.size (v a R x) ≤ G^[i] b)
    (H : CoeffCondition_9 (fun a q => ρ (x (l a q))) fun a => v a B fun w => ρ (x w)) :
    CoeffCondition_9 (fun a q => π (x (l a q))) fun a => v a A fun w => π (x w) := by
  have hElimIdentity_5 : (fun a => v a B fun w => ρ (x w)) = fun a => (v a R x).map (mapRingHom ρ) :=
    funext fun a => hvImpl a R B ρ x
  have hMapRingHomIdentity_2 : (fun a => v a A fun w => π (x w)) = fun a => (v a R x).map (mapRingHom π) :=
    funext fun a => hvImpl a R A π x
  rw [hElimIdentity_5] at H
  rw [hMapRingHomIdentity_2]
  exact h.mapRingHomGt_2 hG hd (fun a q => hx (l a q)) hvs H

theorem UnivSupCondition_2.mapRingHomGt (h : UnivSupCondition_2 ν (G^[i + 40] b) π ρ) (hσ : σ.SizePolyCentreClassesData (G^[i] b)) {E : σ.Γ → R[X][Y]}
    {N : σ.mvPowerSeries_2 → R[X][Y]} (hm : (E σ.chartSize).Monic) (hE : ∀ c, ν.finsuppEqAdd.size (E c) ≤ G^[i] b)
    (hN : ∀ t, ν.finsuppEqAdd.size (N t) ≤ G^[i] b) {c : σ.Γ} {k : ℕ} (hk : k ≤ G^[i] b) {u u' : R[X][Y]}
    (hu : ν.finsuppEqAdd.size u ≤ G^[i] b) (hu' : ν.finsuppEqAdd.size u' ≤ G^[i] b)
    (H : σ.ModelDerivationCondition (fun c => (E c).map (mapRingHom ρ)) (fun t => (N t).map (mapRingHom ρ)) c k
      (u.map (mapRingHom ρ)) (u'.map (mapRingHom ρ))) :
    σ.ModelDerivationCondition (fun c => (E c).map (mapRingHom π)) (fun t => (N t).map (mapRingHom π)) c k
      (u.map (mapRingHom π)) (u'.map (mapRingHom π)) := by
  have hp : σ.irredInProof ≤ G^[i + 3] b := hσ.powBoundInProof_39 hG
  have fMembership : ν.finsuppEqAdd.size (σ.derivativeInProof_3 E N c) ≤ G^[i + 14] b := hσ.sizeLePow_25 hG hE hN c
  have hwr : ν.finsuppEqAdd.size (σ.arithmeticGtChartSize E N c) ≤ G^[i + 20] b := DepTauCardDepData.sizeLePow_36 hG hE hN c
  have hA : ν.finsuppEqAdd.size (N (σ.s c 0) ^ (σ.irredInProof + 2) * σ.derivativeInProof_3 E N c ^ σ.irredInProof) ≤ G^[i + 16] b :=
    ν.finsuppEqAdd.mulLeMax hG
      (hG.up (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hG.up (hN _) (by omega)) (hG.succLeCastSucc (hG.succLeCastSucc hp))) (by omega))
      (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG fMembership (hG.up hp (by omega)))
  have hB : ν.finsuppEqAdd.size (u * (N (σ.s c 0) ^ (σ.irredInProof + 2) * σ.derivativeInProof_3 E N c ^ σ.irredInProof) ^ k) ≤
      G^[i + 18] b :=
    ν.finsuppEqAdd.mulLeMax hG (hG.up hu (by omega)) (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG hA (hG.up hk (by omega)))
  have hd : k * σ.irredInProof ^ 2 ≤ G^[i + 5] b :=
    hG.mulLeMax (hG.up hk (by omega)) (hG.derivIdealSheafIterate_pow_le hp (hG.subalgebraBound (by norm_num)))
  have hC : ν.finsuppEqAdd.size (σ.irredInProof_2 N c (k * σ.irredInProof ^ 2) u') ≤ G^[i + 13] b :=
    DepTauCardDepData.sizeLePow_31 hG (i := i + 5) (fun t => hG.up (hN t) (by omega)) c hd (hG.up hu' (by omega))
  have hD : ν.finsuppEqAdd.size (σ.arithmeticGtChartSize E N c * derivative (E σ.chartSize) ^ (σ.irredInProof - 1)) ≤ G^[i + 21] b :=
    ν.finsuppEqAdd.mulLeMax hG hwr (hG.up (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG (hE _))
      (hG.up (hG.coordLeWithZero hp) (by omega))) (by omega))
  have hF : ν.finsuppEqAdd.size (u * (N (σ.s c 0) ^ (σ.irredInProof + 2) * σ.derivativeInProof_3 E N c ^ σ.irredInProof) ^ k -
      σ.irredInProof_2 N c (k * σ.irredInProof ^ 2) u' *
        (σ.arithmeticGtChartSize E N c * derivative (E σ.chartSize) ^ (σ.irredInProof - 1)) ^ k) ≤ G^[i + 30] b :=
    hG.up (ν.finsuppEqAdd.coordLeWithZero hG (hG.up hB (by omega))
      (ν.finsuppEqAdd.mulLeMax hG (hG.up hC (by omega)) (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG hD (hG.up hk (by omega))))) (by omega)
  exact (mapRingHomIff π E N c k u u').2
    (h.mapRingHomDivisibility hG (i := i + 30) hm (hG.up (hE _) (by omega)) hF ((mapRingHomIff ρ E N c k u u').1 H))

section Core

variable (h : UnivSupCondition_2 ν (G^[i + 60] b) π ρ) (hσ : σ.SizePolyCentreClassesData (G^[i] b)) {x : σ.EqnNumUnitIrredCases → R}
  (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : DepTauCardDepData.Core fun l => ρ (x l))
include h hσ hx H

private theorem irredGtArithmeticGt (c : σ.Γ) :
    CoeffCondition_9 (fun a q => π (x (.irred c a q))) fun a => arithmeticGt (DepTauCardDepData.kerEqIdeal (fun l => π (x l)) c)
      (derivative (DepTauCardDepData.kerEqIdeal (fun l => π (x l)) c)) (arithmeticPolynomial A σ.irredInProof a) %ₘ
        DepTauCardDepData.kerEqIdeal (fun l => π (x l)) c := by
  have hE : ν.finsuppEqAdd.size (DepTauCardDepData.kerEqIdeal x c) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx c
  have hp : σ.irredInProof ≤ G^[i + 3] b := hσ.powBoundInProof_39 hG
  refine mapRingHomGt_5 hG (i := i + 42) (h.transitionMapImpl hG (by omega)) (l := fun a q => .irred c a q)
    (fun a => ((arithmeticInProof_284 c).arithmeticGt (arithmeticInProof_284 c).derivPowerSeries (NumberFieldIdealCondition_2.arithmeticPolynomial _ a)).divModByMonicUnique
      (arithmeticInProof_284 c) fun _ _ y => DepTauCardDepData.monicInProof y c)
    (hG.up (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) hp) (by omega)) (fun w => hG.up (hx w) (by omega))
    (fun a => ?_) (H.irred c)
  exact ν.starRingEndEqPadicAlgCl.sizeLePow_7 hG (i := i + 34)
    (ν.sizeLePow_15 hG (hG.up hE (by omega)) (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG hE)
      (ν.sizeLePow_44 hG (hG.up hp (by omega)) a))
    (hG.up hE (by omega))

private theorem derivativeDivisibility_4 (c : σ.Γ) :
    DepTauCardDepData.kerEqIdeal (fun l => π (x l)) c ∣
      DepTauCardDepData.polynomialMvPolynomial_4 (fun l => π (x l)) c (σ.s c 0) * DepTauCardDepData.arithmeticGtUnit (fun l => π (x l)) c -
      derivative (DepTauCardDepData.kerEqIdeal (fun l => π (x l)) c) ^ (4 * σ.irredInProof + 1) := by
  have hE : ν.finsuppEqAdd.size (DepTauCardDepData.kerEqIdeal x c) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx c
  have hp : σ.irredInProof ≤ G^[i + 3] b := hσ.powBoundInProof_39 hG
  refine arithmeticGt_16 hG (i := i + 16) (h.transitionMapImpl hG (by omega)) (arithmeticInProof_284 c)
    (((arithmeticInProof_363 c (σ.s c 0)).mul (NumberFieldIdealCondition_2.arithmeticGt_3 fun q => .unit c q)).intermediateFieldGt
      ((arithmeticInProof_284 c).derivPowerSeries.pow (4 * σ.irredInProof + 1))) (DepTauCardDepData.monicInProof x c) (hG.up hE (by omega)) ?_
    (H.unit c)
  exact ν.finsuppEqAdd.coordLeWithZero hG
    (hG.up (ν.finsuppEqAdd.mulLeMax hG (hσ.sizeLePow_9 hG hx c _) (hσ.sizeLePow_37 hG hx c)) (by omega))
    (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG hE) (by omega))
      (hG.up (hG.succLeCastSucc (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) hp)) (by omega)))

private theorem sizePowBoundGt (c : σ.Γ) :
    CoeffCondition_9 (fun (_ : Unit) q => π (x (.nonzero c q))) fun _ =>
      (DepTauCardDepData.chartSize_2 (fun l => π (x l)) (σ.s c 0) *
          σ.derivativeInProof_3 (DepTauCardDepData.kerEqIdeal (fun l => π (x l))) (DepTauCardDepData.chartSize_2 (fun l => π (x l))) c) %ₘ
        DepTauCardDepData.polynomialMvPolynomial_12 (fun l => π (x l)) := by
  have hE : ∀ c, ν.finsuppEqAdd.size (DepTauCardDepData.kerEqIdeal x c) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx
  have hN : ∀ t, ν.finsuppEqAdd.size (DepTauCardDepData.chartSize_2 x t) ≤ G^[i + 10] b := hσ.sizeLePow_9 hG hx σ.chartSize
  have hp : σ.irredInProof ≤ G^[i + 3] b := hσ.powBoundInProof_39 hG
  have fMembership : ν.finsuppEqAdd.size (σ.derivativeInProof_3 (DepTauCardDepData.kerEqIdeal x) (DepTauCardDepData.chartSize_2 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.powLeSize (by omega) le_rfl)).sizeLePow_25 hG hE hN c
  refine mapRingHomGt_5 hG (i := i + 33) (h.transitionMapImpl hG (by omega)) (α := Unit) (l := fun _ q => .nonzero c q)
    (fun _ => ((arithmeticInProof_363 σ.chartSize (σ.s c 0)).mul (derivativeChartSize c)).divModByMonicUnique
      (arithmeticInProof_284 σ.chartSize) fun _ _ y => DepTauCardDepData.monicInProof y σ.chartSize)
    (hG.up (hG.mulLeMax (hG.subalgebraBound (i := i + 2) (by norm_num)) (hG.derivIdealSheafIterate_pow_le hp (hG.subalgebraBound (i := i + 1) (by norm_num))))
      (by omega))
    (fun w => hG.up (hx w) (by omega)) (fun _ => ?_) (H.nonzero c)
  exact ν.starRingEndEqPadicAlgCl.sizeLePow_7 hG (i := i + 25)
    (ν.finsuppEqAdd.mulLeMax hG (hG.up (hN _) (by omega)) fMembership) (hG.up (hE _) (by omega))

private theorem mulDivisibility_9 :
    DepTauCardDepData.polynomialMvPolynomial_12 (fun l => π (x l)) ∣
        DepTauCardDepData.chartSize_2 (fun l => π (x l)) (σ.s σ.chartSize 1) -
          C X * DepTauCardDepData.chartSize_2 (fun l => π (x l)) (σ.s σ.chartSize 0) ∧
      DepTauCardDepData.polynomialMvPolynomial_12 (fun l => π (x l)) ∣
        DepTauCardDepData.chartSize_2 (fun l => π (x l)) (σ.s σ.chartSize 2) -
          Y * DepTauCardDepData.chartSize_2 (fun l => π (x l)) (σ.s σ.chartSize 0) := by
  have hE : ν.finsuppEqAdd.size (DepTauCardDepData.polynomialMvPolynomial_12 x) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx _
  have hN : ∀ t, ν.finsuppEqAdd.size (DepTauCardDepData.chartSize_2 x t) ≤ G^[i + 10] b := hσ.sizeLePow_9 hG hx σ.chartSize
  constructor
  · refine arithmeticGt_16 hG (i := i + 12) (h.transitionMapImpl hG (by omega)) (arithmeticInProof_284 σ.chartSize)
      ((arithmeticInProof_363 _ (σ.s σ.chartSize 1)).intermediateFieldGt (NumberFieldIdealCondition_2.closedInProof_13.mul (arithmeticInProof_363 _ (σ.s σ.chartSize 0))))
      (DepTauCardDepData.monicInProof x _) (hG.up hE (by omega)) ?_ H.hChartSizeDivisibility
    exact ν.finsuppEqAdd.coordLeWithZero hG (hG.up (hN _) (by omega))
      (ν.finsuppEqAdd.mulLeMax hG (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_4 hG (i := i + 9))) (hN _))
  · refine arithmeticGt_16 hG (i := i + 12) (h.transitionMapImpl hG (by omega)) (arithmeticInProof_284 σ.chartSize)
      ((arithmeticInProof_363 _ (σ.s σ.chartSize 2)).intermediateFieldGt (NumberFieldIdealCondition_2.closedInProof_10.mul (arithmeticInProof_363 _ (σ.s σ.chartSize 0))))
      (DepTauCardDepData.monicInProof x _) (hG.up hE (by omega)) ?_ H.famMatrix_2
    exact ν.finsuppEqAdd.coordLeWithZero hG (hG.up (hN _) (by omega))
      (ν.finsuppEqAdd.mulLeMax hG (ν.starRingEndEqPadicAlgCl.sizeLePow_4 hG (i := i + 9)) (hN _))

private theorem sizeTransitionMapGt (c : σ.Γ) :
    DepTauCardDepData.polynomialMvPolynomial_12 (fun l => π (x l)) ∣
      σ.irredInProof_2 (DepTauCardDepData.chartSize_2 (fun l => π (x l))) c σ.irredInProof (DepTauCardDepData.kerEqIdeal (fun l => π (x l)) c) := by
  have hE : ∀ c, ν.finsuppEqAdd.size (DepTauCardDepData.kerEqIdeal x c) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx
  refine arithmeticGt_16 hG (i := i + 18) (h.transitionMapImpl hG (by omega)) (arithmeticInProof_284 σ.chartSize)
    (DepTauCardDepData.forallGt (fun t => arithmeticInProof_363 σ.chartSize t) (arithmeticInProof_284 c) c σ.irredInProof)
    (DepTauCardDepData.monicInProof x _) (hG.up (hE _) (by omega)) ?_ (H.eqn c)
  exact DepTauCardDepData.sizeLePow_31 hG (hσ.sizeLePow_9 hG hx σ.chartSize) c (hG.up (hσ.powBoundInProof_39 hG) (by omega)) (hE c)

private theorem mapRingHomGt_4 (c : σ.Γ) (t : σ.mvPowerSeries_2) :
    σ.ModelDerivationCondition (DepTauCardDepData.kerEqIdeal (fun l => π (x l))) (DepTauCardDepData.chartSize_2 (fun l => π (x l))) c (σ.wt t)
      (DepTauCardDepData.chartSize_2 (fun l => π (x l)) t) (DepTauCardDepData.polynomialMvPolynomial_4 (fun l => π (x l)) c t) := by
  have hElimIdentity_5 : DepTauCardDepData.kerEqIdeal (fun l => ρ (x l)) = fun c => (DepTauCardDepData.kerEqIdeal x c).map (mapRingHom ρ) :=
    funext fun c => DepTauCardDepData.mapRingHomIdentity_4 ρ x c
  have hNormEqNormOfNonneg : DepTauCardDepData.chartSize_2 (fun l => ρ (x l)) = fun t => (DepTauCardDepData.chartSize_2 x t).map (mapRingHom ρ) :=
    funext fun t => DepTauCardDepData.mapRingHomIdentity_6 ρ x _ t
  have hMapRingHomIdentity_2 : DepTauCardDepData.kerEqIdeal (fun l => π (x l)) = fun c => (DepTauCardDepData.kerEqIdeal x c).map (mapRingHom π) :=
    funext fun c => DepTauCardDepData.mapRingHomIdentity_4 π x c
  have hDvd_3 : DepTauCardDepData.chartSize_2 (fun l => π (x l)) = fun t => (DepTauCardDepData.chartSize_2 x t).map (mapRingHom π) :=
    funext fun t => DepTauCardDepData.mapRingHomIdentity_6 π x _ t
  have H' := H.transition c t
  rw [hElimIdentity_5, hNormEqNormOfNonneg, DepTauCardDepData.mapRingHomIdentity_6] at H'
  rw [hMapRingHomIdentity_2, hDvd_3, DepTauCardDepData.mapRingHomIdentity_6]
  exact (h.transitionMapImpl hG (i := i + 50) (by omega)).mapRingHomGt hG (i := i + 10) (hσ.mono (hG.powLeSize (by omega) le_rfl))
    (DepTauCardDepData.monicInProof x _) (hσ.sizeLePow_8 hG hx) (hσ.sizeLePow_9 hG hx _) (hG.up (hσ.weight t) (by omega))
    (hσ.sizeLePow_9 hG hx _ t) (hσ.sizeLePow_9 hG hx c t) H'

private theorem baseDivisibility (k : Fin 2) (j : Fin 3) :
    DepTauCardDepData.polynomialMvPolynomial_12 (fun l => π (x l)) ∣
      DepTauCardDepData.chartSize_2 (fun l => π (x l)) (σ.s (σ.base k) j) ^ (4 * σ.irredInProof + 1) -
      ∑ k', σ.irredInProof_2 (DepTauCardDepData.chartSize_2 (fun l => π (x l))) (σ.base k') (3 * σ.irredInProof + 1)
          (DepTauCardDepData.arithmeticGtCover (fun l => π (x l)) k j k') *
        (DepTauCardDepData.chartSize_2 (fun l => π (x l)) (σ.s (σ.base k') 0) *
          σ.derivativeInProof_3 (DepTauCardDepData.kerEqIdeal (fun l => π (x l))) (DepTauCardDepData.chartSize_2 (fun l => π (x l))) (σ.base k')) := by
  have hE : ∀ c, ν.finsuppEqAdd.size (DepTauCardDepData.kerEqIdeal x c) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx
  have hN : ∀ t, ν.finsuppEqAdd.size (DepTauCardDepData.chartSize_2 x t) ≤ G^[i + 10] b := hσ.sizeLePow_9 hG hx σ.chartSize
  have hp : σ.irredInProof ≤ G^[i + 3] b := hσ.powBoundInProof_39 hG
  have fMembership : ∀ c, ν.finsuppEqAdd.size (σ.derivativeInProof_3 (DepTauCardDepData.kerEqIdeal x) (DepTauCardDepData.chartSize_2 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.powLeSize (by omega) le_rfl)).sizeLePow_25 hG hE hN
  have h3 : 3 * σ.irredInProof + 1 ≤ G^[i + 10] b :=
    hG.up (hG.succLeCastSucc (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) hp)) (by omega)
  refine arithmeticGt_16 hG (i := i + 28) (h.transitionMapImpl hG (by omega)) (arithmeticInProof_284 σ.chartSize)
    (((arithmeticInProof_363 _ (σ.s (σ.base k) j)).pow (4 * σ.irredInProof + 1)).intermediateFieldGt (NumberFieldIdealCondition_2.mprInProof Finset.univ fun k' _ =>
      (DepTauCardDepData.forallGt (fun t => arithmeticInProof_363 σ.chartSize t) (NumberFieldIdealCondition_2.arithmeticGt_3 fun q => .cover k j k' q)
        (σ.base k') (3 * σ.irredInProof + 1)).mul ((arithmeticInProof_363 _ (σ.s (σ.base k') 0)).mul (derivativeChartSize (σ.base k')))))
    (DepTauCardDepData.monicInProof x _) (hG.up (hE _) (by omega)) ?_ (H.cover k j)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ G^[i + 26] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.subalgebraBound (by norm_num)
  refine ν.finsuppEqAdd.coordLeWithZero hG (hG.up (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN _)
    (hG.up (hG.succLeCastSucc (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) hp)) (by omega))) (by omega))
    (ν.finsuppEqAdd.infinitePlaceLeLogHeight hG hcard fun k' _ => ?_)
  exact ν.finsuppEqAdd.mulLeMax hG
    (hG.up (DepTauCardDepData.sizeLePow_31 hG hN (σ.base k') h3 (hσ.sizeLePow_34 hG hx k j k')) (by omega))
    (ν.finsuppEqAdd.mulLeMax hG (hG.up (hN _) (by omega)) (fMembership _))

private theorem sizePowBoundGt_2 : σ.ChartSizeBaseCondition (DepTauCardDepData.kerEqIdeal (fun l => π (x l))) (DepTauCardDepData.chartSize_2 (fun l => π (x l))) := by
  have hN : ∀ t, ν.finsuppEqAdd.size (DepTauCardDepData.chartSize_2 x t) ≤ G^[i + 10] b := hσ.sizeLePow_9 hG hx σ.chartSize
  have hE : ν.finsuppEqAdd.size (DepTauCardDepData.polynomialMvPolynomial_12 x) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx _
  have hp : σ.irredInProof ≤ G^[i + 3] b := hσ.powBoundInProof_39 hG
  have hn : ∀ {e : ℕ}, e ≤ 1000 → e ≤ G^[i + 10] b := fun he => hG.subalgebraBound (i := i + 8) he
  refine arithmeticGt_16 hG (i := i + 19) (h.transitionMapImpl hG (by omega)) (arithmeticInProof_284 σ.chartSize)
    (((arithmeticInProof_363 _ (σ.s (σ.base 1) 0)).pow 19).intermediateFieldGt
      (((arithmeticInProof_363 _ (σ.inf 0)).mul ((arithmeticInProof_363 _ (σ.s σ.chartSize 0)).pow 9)).add
        ((arithmeticInProof_363 _ (σ.inf 1)).mul (((arithmeticInProof_363 _ (σ.s σ.chartSize 0)).pow 8).mul
          ((arithmeticInProof_284 σ.chartSize).derivPowerSeries.pow (4 * σ.irredInProof))))))
    (DepTauCardDepData.monicInProof x _) (hG.up hE (by omega)) ?_ H.inf
  exact ν.finsuppEqAdd.coordLeWithZero hG (hG.up (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN _) (hn (by norm_num))) (by omega))
    (hG.up (ν.finsuppEqAdd.add_memInProof hG
      (hG.up (ν.finsuppEqAdd.mulLeMax hG (hG.up (hN _) (by omega)) (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN _) (hn (by norm_num))))
        (by omega))
      (ν.finsuppEqAdd.mulLeMax hG (hG.up (hN _) (by omega)) (ν.finsuppEqAdd.mulLeMax hG
        (hG.up (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN _) (hn (by norm_num))) (by omega))
        (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG hE)
          (hG.up (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) hp) (by omega))))))
      (by omega))

end Core

theorem UnivSupCondition_2.sMemEval (h : UnivSupCondition_2 ν (G^[i + 60] b) π ρ) (hσ : σ.SizePolyCentreClassesData (G^[i] b)) {x : σ.EqnNumUnitIrredCases → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : DepTauCardDepData.Core fun l => ρ (x l)) : DepTauCardDepData.Core fun l => π (x l) :=
  ⟨irredGtArithmeticGt hG h hσ hx H, derivativeDivisibility_4 hG h hσ hx H, sizePowBoundGt hG h hσ hx H, (mulDivisibility_9 hG h hσ hx H).1,
    (mulDivisibility_9 hG h hσ hx H).2, sizeTransitionMapGt hG h hσ hx H, mapRingHomGt_4 hG h hσ hx H, baseDivisibility hG h hσ hx H,
    sizePowBoundGt_2 hG h hσ hx H⟩

end Arithmetic.CurveReduction
