module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

def famInProof_38 {Γ : Type} [Fintype Γ] {V : MixedSampleSpace → Γ} (hV : IsUniformLocal V) {u : w.A.M.F} (hu : IsFixedByStabilizer V u)
    (hm : u.firstMoment = 0) : FamImpl w Γ where
  Y := locInProof_3 V u
  eqv := (eqvEqY hV hu).1
  mean := fun E hE => by
    obtain ⟨g, rfl⟩ := IsUniformLocal.conj hV hE
    rw [locIdentity_6 hu g, (actIndEq (W := w.A.toGaussianGeometry) g u).2]
    exact hm
  fix := fun E hE => (eqvEqY hV hu).1.aevalEqU hE

theorem matrixBound_247 {u s v : w.A.M.F}
    (h : ∀ t : ℝ≥0, 0 < t → dist s (t • v) ≤ dist u (t • v)) : conePairing u v ≤ conePairing s v := by
  by_contra hlt
  push_neg at hlt
  set d := conePairing u v - conePairing s v with hd
  have hd0Impl : 0 < d := by rw [hd]; linarith
  set t : ℝ≥0 := ⟨(radius u ^ 2 + 1) / (2 * d), div_nonneg (by positivity) (by linarith)⟩ with ht
  have htposImpl : (0 : ℝ) < t := by simp only [ht, NNReal.coe_mk]; exact div_pos (by positivity) (by linarith)
  have h1 := h t (by exact_mod_cast htposImpl)
  have h2 : dist s (t • v) ^ 2 ≤ dist u (t • v) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h1 2
  rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.integrableOnEqIoi, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2] at h2
  have h3 : (t : ℝ) * (2 * d) = radius u ^ 2 + 1 := by
    show (radius u ^ 2 + 1) / (2 * d) * (2 * d) = _
    exact div_mul_cancel₀ _ (mul_pos two_pos hd0Impl).ne'
  have h4 : 0 ≤ radius s ^ 2 := sq_nonneg _
  nlinarith

theorem distLeAdd_39 {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o))
    {y₀ : FamImpl w (ZMod q × ZMod q')} {y : FamImpl w (ZMod q)} {subringInProof_57 : w.A.M.F} {ε ε' δ : ℝ}
    (hmid : dist ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o)) subringInProof_57 ≤ ε)
    (hy : ∀ v : w.A.M.F, IsFixedByStabilizer Z v → v.firstMoment = 0 → conePairing subringInProof_57 v ≤ conePairing (y.Y Z) v + ε' * radius v)
    (hxl : radius (y.Y Z) ^ 2 - δ ≤ conePairing (y₀.Y fun o => (Z o, X' o)) (y.Y Z)) :
    dist (projFixedByStabilizer Z (y₀.Y fun o => (Z o, X' o))) (y.Y Z) ^ 2 ≤
      (ε + ε') * radius (projFixedByStabilizer Z (y₀.Y fun o => (Z o, X' o))) + δ := by
  set V : MixedSampleSpace → ZMod q × ZMod q' := fun o => (Z o, X' o) with hVdef
  have hV : IsUniformLocal V := setoidInProof_19
  have hp3 := indepIff.mp (show IsUniformLocal (pairVariables Z X') from setoidInProof_19)
  have hZImpl : IsUniformLocal Z := hp3.1
  have hI : Indep Z X' := hp3.2.2
  set x := y₀.Y V with hxdef
  set m := projFixedByStabilizer Z x with hMEqAdd
  set l := y.Y Z with starInProof_9
  have hx0 : x.firstMoment = 0 := y₀.mean V hV
  have hp := projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 x
  have realInProof_34 : IsFixedByStabilizer Z m := hp.1
  have hm0 : m.firstMoment = 0 := MatrixTranslateIsSymmPhaseCases.valueEqZero_100 (W := w.A.toGaussianGeometry) Z hx0
  have hLogEqLogLeSubOneOfPos_2 : IsFixedByStabilizer Z l := y.fix Z hZImpl
  have hxm : conePairing x m = radius m ^ 2 := hp.2.1
  have hMatrixIdentity_206 : conePairing x l ≤ conePairing m l := hp.2.2.1 l hLogEqLogLeSubOneOfPos_2
  have hSupportSubsetV : IsFixedByStabilizer V m := realInProof_34.mono (fun ω ω' e => congrArg Prod.fst e)
  have htV : ∀ t : ℝ≥0, IsFixedByStabilizer V (t • m) := fun t => (submoduleMatrixIsClosed V).1.smul t _ hSupportSubsetV
  have htm : ∀ t : ℝ≥0, (t • m).firstMoment = 0 := fun t => by rw [L2Filtration.mulIdentity_2, hm0, mul_zero]
  have hinj : Function.Injective fun a : ZMod q × ZMod q' => (a.1, a.2) := fun a b e => by
    simpa using e
  have hTendstoIdentity_2 : ∀ t : ℝ≥0, (famInProof_38 hV (htV t) (htm t)).Y V = t • m := fun t =>
    (eqvEqY hV (htV t)).2
  have hFamIdentity_3 : ∀ t : ℝ≥0, (toExtLeMatrix 2 Prod.fst Prod.snd (famInProof_38 hV (htV t) (htm t))).Y V = t • m := by
    intro t
    refine (hZSubmoduleMatrixEq 2 hinj (famInProof_38 hV (htV t) (htm t)) V hV hI
      ((submoduleMatrixIsClosed Z).1.smul t _ realInProof_34) ((submoduleMatrixIsClosed X').1.zero) (htm t) valueEqZero_85 ?_).trans (hTendstoIdentity_2 t)
    rw [hTendstoIdentity_2 t, RadialMetricAction.boxEqTop]
  have hEqInProof_42 : ∀ t : ℝ≥0, dist ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V) (t • m) ≤ dist x (t • m) := by
    intro t
    have key : dist ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V)
        ((toExtLeMatrix 2 Prod.fst Prod.snd (famInProof_38 hV (htV t) (htm t))).Y V) ≤
        dist x ((famInProof_38 hV (htV t) (htm t)).Y V) := by
      show dist (aevalEqRange w.A.toGaussianGeometry 2 ((distDistBound 2 Prod.snd (distDistBound 2 Prod.fst y₀)).Y V))
        (aevalEqRange w.A.toGaussianGeometry 2 ((distDistBound 2 Prod.snd (distDistBound 2 Prod.fst (famInProof_38 hV (htV t) (htm t)))).Y V)) ≤ _
      refine (distBound_25 (((distDistBound 2 Prod.snd (distDistBound 2 Prod.fst y₀)).fix V hV).impMono hV.1)
        (((distDistBound 2 Prod.snd (distDistBound 2 Prod.fst (famInProof_38 hV (htV t) (htm t)))).fix V hV).impMono hV.1) 2).trans ?_
      show dist ((x ⊞₂ _) ⊞₂ _) (((famInProof_38 hV (htV t) (htm t)).Y V ⊞₂ _) ⊞₂ _) ≤ _
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (RadialMetricAction.distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]
    rwa [hFamIdentity_3 t, hTendstoIdentity_2 t] at key
  have hsmImpl : conePairing x m ≤ conePairing ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V) m :=
    matrixBound_247 (fun t _ => hEqInProof_42 t)
  have hlip : conePairing m ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V) - conePairing m subringInProof_57 ≤
      radius m * dist ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V) subringInProof_57 := RadialMetricAction.matrixLeDist _ _ _
  have hAbsLeIdentity : radius m * dist ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V) subringInProof_57 ≤ radius m * ε :=
    mul_le_mul_of_nonneg_left hmid (RadialMetricAction.valueNonneg m)
  have toExtInProof_19 : conePairing subringInProof_57 m ≤ conePairing l m + ε' * radius m := hy m realInProof_34 hm0
  have hd := RadialMetricAction.integrableOnEqIoi m l
  rw [RadialMetricAction.matrixIdentity m ((toExtLeMatrix 2 Prod.fst Prod.snd y₀).Y V), RadialMetricAction.matrixIdentity m subringInProof_57] at hlip
  rw [RadialMetricAction.matrixIdentity l m] at toExtInProof_19
  nlinarith

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
