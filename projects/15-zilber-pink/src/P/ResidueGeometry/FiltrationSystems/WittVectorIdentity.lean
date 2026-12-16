module
public import P.ResidueGeometry.FiltrationSystems.WittVector
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D)
  {γ : ℝ → ℝ≥0} {ι : ℕ ↪ ℕ} (hγ : IsWindowRangeWeight p γ) {N N' : subringInProof_5 p m}

private theorem indepElimInr (g : stableGLModPow p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => isHomogeneousIdentity ι (ResidueGeometry.column g k.1) ω)
      (isHomogeneousIdentity ι (ResidueGeometry.column g l)) :=
  IsUniformLocal.pEqZero (E := isHomogeneousIdentity ι (ResidueGeometry.column g l)) ((matrixZModZModGt (ι := ι) g d).comp
    (uniqueApplySymmApply (Equiv.piSplitAt l fun _ => ZMod (p ^ (m + 1))))) |>.symm

private theorem updateLeAdd {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d}
    (hl : j l ≤ m) (k : Fin d) : Function.update j l (j l + 1) k ≤ m + 1 := by
  by_cases hk : k = l <;> simp [hk, hj, hl]

namespace PrimePowerFiltrationSystem
include hγ

private theorem spanIdentity_113 {g : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    (l : Fin d) :
    S.fderivEqZero_2 γ ι g j = (boxSum (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k))) ⊞₂
      S.G γ (m + 1) (j l) (isHomogeneousIdentity ι (ResidueGeometry.column g l)) ∧
    IsPolarToInvariants (boxSum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k))) := by
  obtain ⟨ℒ, flat, mem, hL, -⟩ := S.matrixEqZero_5 (n := m + 1)
    (E := fun k : Fin d => isHomogeneousIdentity ι (ResidueGeometry.column g k)) (matrixZModZModGt (ι := ι) g d)
  have hm : ∀ k, S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k)) ∈ ℒ :=
    fun k => mem k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (hL _ (flat.spanMembership fun k _ => hm k)).1⟩
  conv_lhs => rw [fderivEqZero_2, ← Finset.insert_erase (Finset.mem_univ l)]
  rw [spanIdentity_4 flat (Finset.notMem_erase l _) fun k _ => hm k, boxMidIdentityEq]

private theorem submoduleZModIdentity_22 {g : stableGLModPow p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    {l : Fin d} (hl : j l ≤ m) :
    projFixedByStabilizer (submoduleZMod_58 ι (wittVector_3 g j)) (S.fderivEqZero_2 γ ι g (Function.update j l (j l + 1))) = S.fderivEqZero_2 γ ι g j := by
  have valuationIdentity_2 : ∀ k, IsUniformLocal (isHomogeneousIdentity ι (ResidueGeometry.column g k)) := fun k => lowDependsOn (ι := ι) (finrankIdentity_4 g k)
  let Z₁ := fun ω (k : {k : Fin d // k ≠ l}) => lowDigits p (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k.1) ω)
  let Z := lowDigits p (j l) ∘ isHomogeneousIdentity ι (ResidueGeometry.column g l)
  have ind : Indep Z₁ (isHomogeneousIdentity ι (ResidueGeometry.column g l)) :=
    (indepElimInr (ι := ι) g l).mono (fun _ _ e => funext fun k => by
      simp only [Z₁]; rw [show isHomogeneousIdentity ι (ResidueGeometry.column g k.1) _ = _ from congrFun e k]) fun _ _ e => e
  have fix : IsFixedByStabilizer Z₁ (boxSum (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k))) :=
    (submoduleMatrixIsClosed Z₁).1.spanInProof fun k hk =>
      (S.submoduleMatrixPolynomialIdentity hγ (hj k) (valuationIdentity_2 k)).mono fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  have key := distBoundUIdentityEq ind (Z := Z) (fun _ _ e => congrArg (lowDigits p (j l)) e)
    (S.spanIdentity_113 hγ hj l).2 fix ((S.submoduleMatrixPolynomialIdentity (j := j l + 1) hγ (by omega) (valuationIdentity_2 l)).mono
      fun _ _ e => congrArg (lowDigits p (j l + 1)) e)
  obtain ⟨v, v'⟩ := submoduleZModGtPolynomialIdentity (ι := ι) (g := g) hj
  have toT : IsDeterminedBy (fun ω k => lowDigits p (j k) (isHomogeneousIdentity ι (ResidueGeometry.column g k) ω)) (pairVariables Z₁ Z) :=
    fun _ _ e => funext fun k => by
      rcases eq_or_ne k l with rfl | hk
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨k, hk⟩]
  rw [projMonoEq (fun _ _ e => v _ _ (toT _ _ e))
      (fun _ _ e => Prod.ext (funext fun k => congrFun (v' _ _ e) k.1) (congrFun (v' _ _ e) l)),
    (S.spanIdentity_113 hγ (updateLeAdd hj hl) l).1, (S.spanIdentity_113 hγ hj l).1, Function.update_self,
    spanIdentity fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], key,
    S.polynomialIdentityIdentity_13 hγ (by omega) (valuationIdentity_2 l)]

private theorem matrixBound_167 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : IsFixedByStabilizer (submoduleZMod_58 ι N) u) :
    conePairing (S.wittVector_4 γ ι N') u ≤ conePairing (S.wittVector_4 γ ι N) u := by
  refine chainClear h le (P := fun M => conePairing (S.wittVector_4 γ ι M) u ≤ conePairing (S.wittVector_4 γ ι N) u) le_rfl ?_
  intro g d j l hj hl hN ih
  have up := (projIdentity (submoduleMatrixIsClosed (submoduleZMod_58 ι (wittVector_3 g j))).1 (submoduleMatrixIsClosed _).2
    (S.fderivEqZero_2 γ ι g (Function.update j l (j l + 1)))).2.2.1 u (hu.mono (submoduleZMod_76 (ι := ι) hN))
  rw [S.wittVectorIdentity_6 hγ (updateLeAdd hj hl)]
  rw [S.wittVectorIdentity_6 hγ hj] at ih
  exact (up.trans_eq (congrArg (conePairing · u) (S.submoduleZModIdentity_22 hγ hj hl))).trans ih

private theorem matrixEqMeasurePrime_4 (h : N'.FG) (le : N ≤ N') :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') = weightInner p γ γ * logbToAddSubgroup N ⊥ := by
  obtain ⟨-, fix, hn⟩ := S.matrixConditionEqBot (ι := ι) hγ (leLowIff h le)
  refine le_antisymm ?_ (S.botLeMatrix hγ h le)
  rw [matrixIdentity, ← hn, ← matrixEqPow]
  exact S.matrixBound_167 hγ h le fix

theorem submoduleZModEqWittVector (h : N'.FG) (le : N ≤ N') : projFixedByStabilizer (submoduleZMod_58 ι N) (S.wittVector_4 γ ι N') = S.wittVector_4 γ ι N := by
  obtain ⟨-, fix, hn⟩ := S.matrixConditionEqBot (ι := ι) hγ (leLowIff h le)
  obtain ⟨mem, self, -, -, isOpenMemTarget⟩ :=
    projIdentity (submoduleMatrixIsClosed (submoduleZMod_58 ι N)).1 (submoduleMatrixIsClosed _).2 (S.wittVector_4 γ ι N')
  rw [projFixedByStabilizer]
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  have a := isOpenMemTarget _ fix
  rw [integrableOnEqIoi] at a ⊢
  linarith [S.matrixBound_167 hγ h le mem, self, hn, S.matrixEqMeasurePrime_4 (ι := ι) hγ h le,
    matrixIdentity (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N')]

private theorem matrixLeMeasurePrime (h : N.FG) (h' : N'.FG) :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') ≤ weightInner p γ γ * logbToAddSubgroup (N ⊓ N') ⊥ := by
  have up := (projIdentity (submoduleMatrixIsClosed (submoduleZMod_58 ι N)).1 (submoduleMatrixIsClosed _).2 (S.wittVector_4 γ ι N')).2.2.1 _
    (S.matrixConditionEqBot (ι := ι) hγ h).2.1
  rw [← projFixedByStabilizer, mvPolynomialNeAeval (submoduleZMod_82 (ι := ι) h h') (submoduleZMod_76 (ι := ι) inf_le_left)
    (S.matrixConditionEqBot (ι := ι) hγ h').2.1, S.submoduleZModEqWittVector hγ h' inf_le_right,
    S.matrixEqMeasurePrime_4 hγ h inf_le_left] at up
  rwa [matrixIdentity]

private theorem matrixEqMeasurePrime_3 (h : N.FG) (h' : N'.FG) :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') = weightInner p γ γ * logbToAddSubgroup (N ⊓ N') ⊥ ∧
    S.wittVector_4 γ ι N ⊞₂ S.wittVector_4 γ ι N' = S.wittVector_4 γ ι (N ⊔ N') ⊞₂ S.wittVector_4 γ ι (N ⊓ N') := by
  have hs := h.sup h'
  have hi : N ⊓ N' ≤ N := inf_le_left
  have mod : weightInner p γ γ * logbToAddSubgroup (N ⊔ N') ⊥ + weightInner p γ γ * logbToAddSubgroup (N ⊓ N') ⊥ =
      weightInner p γ γ * logbToAddSubgroup N ⊥ + weightInner p γ γ * logbToAddSubgroup N' ⊥ := by
    rw [← mul_add, ← mul_add, botIdentity_10 h h']
  have n {M : subringInProof_5 p m} (hM : M.FG) := (S.matrixConditionEqBot (ι := ι) hγ hM).2.2
  have e {M M' : subringInProof_5 p m} (hM : M'.FG) (le : M ≤ M') := S.matrixEqMeasurePrime_4 (ι := ι) hγ hM le
  set x := S.wittVector_4 γ ι N
  set y := S.wittVector_4 γ ι N'
  set s := S.wittVector_4 γ ι (N ⊔ N')
  set i := S.wittVector_4 γ ι (N ⊓ N')
  have le := S.matrixLeMeasurePrime (ι := ι) hγ h h'
  refine ⟨le.antisymm ?_, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩ <;>
  linarith [n h, n h', n hs, n (leLowIff h hi), e hs le_sup_left,
    e hs le_sup_right, e h hi, e h' (inf_le_right : N ⊓ N' ≤ N'), e hs (hi.trans le_sup_left),
    powEqMatrix x y, powEqMatrix s i, matrixBound (x ⊞₂ y) s i, matrixBound s x y, matrixBound i x y,
    matrixIdentity (x ⊞₂ y) s, matrixIdentity (x ⊞₂ y) i, matrixIdentity x s, matrixIdentity y s, matrixIdentity i s,
    integrableOnEqIoi (x ⊞₂ y) (s ⊞₂ i), sq_nonneg (dist (x ⊞₂ y) (s ⊞₂ i))]

theorem matrixEqMeasurePrime_2 (h : N.FG) (h' : N'.FG) :
    conePairing (S.wittVector_4 γ ι N) (S.wittVector_4 γ ι N') = weightInner p γ γ * logbToAddSubgroup (N ⊓ N') ⊥ :=
  (S.matrixEqMeasurePrime_3 hγ h h').1

theorem wittVectorIdentity_15 (h : N.FG) (h' : N'.FG) :
    S.wittVector_4 γ ι N ⊞₂ S.wittVector_4 γ ι N' = S.wittVector_4 γ ι (N ⊔ N') ⊞₂ S.wittVector_4 γ ι (N ⊓ N') :=
  (S.matrixEqMeasurePrime_3 hγ h h').2

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
