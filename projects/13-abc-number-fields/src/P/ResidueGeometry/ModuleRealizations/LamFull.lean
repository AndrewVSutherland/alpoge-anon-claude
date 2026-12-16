import P.ResidueGeometry.ModuleRealizations.Matrix2
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeNeZeroCondition_60

variable {p : ℕ} [Fact p.Prime]

theorem frobeniusEquivEqS (j : ℕ) (s : PrimeFieldClosure p) :
    (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem wittVectorEqCoeff_13 (k j : ℕ) (x : WittVectorSubfieldCarrier p) :
    ((WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem frobeniusEquivEqCoeff {m D j : ℕ} (hj : j ≤ m) {x z : WittVectorSubfieldCarrier p}
    (hx : (WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[D + m] x = z) :
    subfieldInProof_7 D ((frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [subfieldInProof_7, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    wittVectorEqCoeff_13, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobeniusEquivEqS]

theorem zModEqPow_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittVectorSubfieldCarrier p) =
    (p : WittVectorSubfieldCarrier p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixFinrank] at h0

variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n}
  {V : Bool → MixedSampleSpace → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → MatrixZModCondition W.M}

theorem atTopGtProd (hU : ZModMatrixFinrankCondition ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × PrimeFieldClosure p)) (y : WittVectorSubfieldCarrier p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, CondSuccCondition (subgroupSub (l.map fun q => torUnits L D q.1 (subfieldInProof_7 D q.2)).prod • ξ V
        (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using CondSuccCondition.reflImpl _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hPowBound_73 hPowBound_75
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittVectorSubfieldCarrier p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hPowBound_73.smul _).trans hPowBound_75

end PrimeNeZeroCondition_60

open PrimeNeZeroCondition_60 in
theorem subfieldFrobeniusEquiv : PrimeNeZeroCondition_60 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PrimeFieldClosure p := fun j => (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := atTopGtProd hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zModEqPow_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have sumEqMatrix_2 : ξ V (matrixFinrank (y + z)) a =
      ξ V (matrixFinrank (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)) a := by
    refine hT.congr V _ _ a hV (matrixFinrank_2 _) fun _ b => ?_
    cases b
    · simp [matrixFinrank]
    · simpa [matrixFinrank, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [sumEqMatrix_2, ← sum_eq]
  convert hD using 3
  rw [ofFnTorUnits, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobeniusEquivEqCoeff (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p o : ℕ}

private theorem submoduleZModGt_6 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 b ω) := by
  have h := (matrixZModZModGt (ι := ι) (1 : stableGLModPow p o) 2).comp
    (ResidueGeometry.uniqueApplySymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submoduleZMod_20, ResidueGeometry.column, Equiv.arrowCongr, finTwoEquiv]

private theorem updateEqSubmoduleZMod (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => isHomogeneousIdentity ι (basisVec k.toNat : VectorModPow p o)) false
      (isHomogeneousIdentity ι (∑ k : Bool, (if k then z else 1) • basisVec k.toNat : VectorModPow p o)) =
      submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, isHomogeneousIdentity, ResidueGeometry.formEqSym, ResidueGeometry.mulEqMvPolynomial]
  cases b <;> simp [submoduleZMod_20, add_comm]

private theorem submoduleSubfieldEqAevalIdentity (z : ZMod (p ^ (o + 1))) :
    isHomogeneousMemAlgebraMap (basisVec 0 + z • basisVec 1 : VectorModPow p o) (o + 1) =
             aevalIdentity_2 (∑ k : Bool, (if k then z else 1) • basisVec k.toNat : VectorModPow p o) := by
  simp [isHomogeneousMemAlgebraMap, aevalIdentity_2, add_comm]

theorem lamToNat : LamSubfieldCondition_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨submoduleZModGt_6 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, totalDegreeIffEval⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.finsuppEqAdd z).map hφ := by
    refine MatrixZModCondition.ext ?_ ?_
    · rw [up]
      change _ = isHomogeneousInProof hφ (X.finsuppEqAdd z).up
      rw [SubfieldActSubgroupZModModulesData.algebraMapEqFinrank, isHomogeneousInProof, val _ (.inl (submoduleFgSpanSingleton _ _)), submoduleSubfieldEqAevalIdentity]
      rfl
    · rw [totalDegreeIffEval]
      change _ = isHomogeneousInProof hφ (X.finsuppEqAdd z).totalDegreeIffEval
      rw [SubfieldActSubgroupZModModulesData.stabEq_2, isHomogeneousInProof, val _ (.inr (filterUpwardsEventuallyNeAtTop _ _))]
      rfl
  rw [← hNX, ← updateEqSubmoduleZMod ι z]
  exact hN

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem submoduleZModGt_12 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    IsUniformLocal (fun ω b => submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 b ω) := by
  have h := ResidueGeometry.IsUniformLocal.comp (matrixZModZModGt (ι := ι) (1 : stableGLModPow p o) 2)
    (ResidueGeometry.uniqueApplySymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submoduleZMod_20, Equiv.arrowCongr, ResidueGeometry.column] <;> rfl

theorem lamGam : LamSubfieldCondition_3 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hupImpl : ((X.finsuppEqAdd 0).map hφ).up = S.G (gam U) (o + 1) (o + 1) (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) := by
    show isHomogeneousInProof hφ (X.finsuppEqAdd 0).up = _
    rw [X.algebraMapEqFinrank, zero_smul, add_zero]
    refine (hX _ (.inl (submoduleFgSpanSingleton _ _))).trans ?_
    rw [S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd ok.pf submoduleSubfield_7 le_rfl]
  rw [hupImpl]
  have hE : IsUniformLocal fun ω (_ : Unit) => isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) ω :=
    ResidueGeometry.IsUniformLocal.comp (lowDependsOn submoduleSubfield_7) (ResidueGeometry.uniqueApplySymmApply (Equiv.funUnique Unit _).symm)
  have hvar : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0 β ω) =
      fun _ => isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) := by
    funext α ω
    simp [submoduleZMod_20]
  have hframe : OrthonormalCondition (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hpullImpl := hξ.2.pull (A := Unit) (σ := Unit)
    (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (submoduleZModGt_12 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hvar α) ω]; exact hE) hframe
  have mulLeAdd : (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank 0 := by
    ext _ b
    cases b <;> simp [matrixFinrank]
  have hbase : ξ (fun _ : Unit => isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (gam U) (o + 1) (o + 1) (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.finsuppIdentity_3 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → MixedSampleSpace → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) (Pi.single ((), Fin.last o) 1)) hvar.symm).trans
        (hpullImpl.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittVectorSubfieldCarrier p) =>
    ξ (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) mulLeAdd

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

section Blocks
open ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Dg : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : SubringLamCondition p (gam U) lam)
include ok

private theorem gamIdentity_5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup) {a : VectorModPow p m}
    (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) =
        S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

private theorem matrixEqZero_51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : subringInProof_5 p m}
    {N' : subringInProof_5 p m'}
    (hN : ModulesCondition N) (hN' : ModulesCondition N') : conePairing (S.wittVectorLow (gam U) lam ι N) (S.wittVectorLow (gam U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.lamRangeImage ok hN
  let ⟨_, _, hcovInProof⟩ := S.lamRangeImage ok hN'
  ResidueGeometry.matrixEqZero_6 (disjointInProof h _ _ _ _) (S.lamRangeImage ok hN).1 on hcovInProof

variable [NeZero p]

private theorem gamIdentity_16 {m n : ℕ} (hm : m < n) {L : MixedSampleSpace → ZMod (p ^ n)}
    (hL : IsUniformLocal fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (ResidueGeometry.lowDigits p (m + 1) ∘ L) =
      S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsuppIdentity_3 ok.pf hL, ← S.addIdentityFilterEq (Nat.succ_le_succ hi) hm]

private def gam_10 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : IsUniformLocal fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, moveVar g (ResidueGeometry.coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        ResidueGeometry.lowDigits p (j β + 1) ∘ E (β, b))
    (Ω : σ → FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : ∀ β, SubfieldActSubgroupZModModulesData (j β) (Ω β) (weightInner p (gam U) (gam U)))
    (φ : ∀ β, (Ω β).toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : ∀ β, FiniteMassSubmoduleSystem.SubAppCondition (φ β))
    (e : ∀ β N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration (φ β) (hφ β Unit) ((X β).ζ N) = S.wittVectorLow (gam U) lam (ι β) N) :
    SubmoduleZModSubfieldModulesData (S.gramEqDet (gam U) n) (weightInner p (gam U) (gam U)) j E :=
  have val : ∀ β N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.rank_act g)) Unit)
      ((X β).ζ N) =
      g • S.wittVectorLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), logLeNatAbs := fun β => (hφ β).comp (W.rank_act g)
    supportIdentity := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', matrixIdentity_11]
      exact matrixEqZero_51 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zMod_27 := fun β y i hi => by
      rw [val β _ (.inl (submoduleFgSpanSingleton _ _)), gamIdentity_5 S ok _ g (submoduleSubfield_16 _) (Nat.succ_le_succ hi),
        ← gamIdentity_16 S ok (hj β) (addGt_26 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [isHomogeneousIdentity, formEqSym, mulEqMvPolynomial, finsuppEqCoord, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        ResidueGeometry.polynomialIdentityIdentity_2 (hj β), ResidueGeometry.polynomialIdentityIdentity (hj β), Z, X]
    pairInProof := fun β i hi => by
      rw [val β _ (.inl (submoduleFgSpanSingleton _ _)), gamIdentity_5 S ok _ g submoduleSubfield_19 (Nat.succ_le_succ hi),
        ← gamIdentity_16 S ok (hj β) (addMonoidHomEvalAddMonoidHomGt hE β) hi, isHomogeneousIdentity, finsuppEqCoord, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem matrixFinrank_2 (z : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this

private theorem linearIndependentUniqueIff {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    OrthonormalCondition (matrixInProof_177 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixInProof_177] at this

private def comapEqValuation {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem matrixFinrankCast {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    matrixFinrank z * (comapEqValuation β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_177 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixFinrank, matrixInProof_177, comapEqValuation, h]

private theorem zModIdentity_52 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → MixedSampleSpace → ZMod q)
    (b : Bool) (ω : MixedSampleSpace) : ∑ α, ((comapEqValuation β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [comapEqValuation]

end Action

theorem lamFull : LamGamCondition_5 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ackGt_2 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gamIdentity_4 hU hI ok (j β) (ι β)
  refine ⟨gam_10 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨finiteIndexInProof, hAevalIffEval⟩ := full (j β)
  obtain ⟨c, hc⟩ := ackGt_2 (j β) finiteIndexInProof (ι β) (Ω β) (X β) (φ β) (hφ β) hAevalIffEval (e β) z
  have hZImpl : IsUniformLocal fun ω α => ResidueGeometry.lowDigits p (j β + 1) (E α ω) := polynomialIdentityGt hE fun _ => hj β
  have pairInProof_27 : IsUniformLocal fun ω b => ResidueGeometry.lowDigits p (j β + 1) (E (β, b) ω) :=
    hZImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hnInProof : ∀ b ω, submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β))) (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0 b
      (g.1.symm ω) =
      ResidueGeometry.lowDigits p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [submoduleZMod_20, isHomogeneousIdentity, ResidueGeometry.finsuppEqCoord] using this
  have hV0 : IsUniformLocal fun ω b => submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β)))
      (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0 b ω := by
    convert pairInProof_27.locInProof g⁻¹ using 1
    funext ω b
    simp [← hnInProof, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixInProof_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • finiteIndexInProof (submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β))) (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0) (matrixFinrank z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixInProof_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω)) (matrixInProof_177 β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ finiteIndexInProof hξ hAevalIffEval E (matrixInProof_177 β z) hE (linearIndependentUniqueIff β z) trivial).symm
      _ = finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω))
          (matrixFinrank z * (comapEqValuation β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [matrixFinrankCast]
      _ = finiteIndexInProof (fun b ω => ∑ α, ((comapEqValuation β b α : ℤ) : ZMod (p ^ (j β + 1))) * ResidueGeometry.lowDigits p (j β + 1)
          (E α ω))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hAevalIffEval.2.pull _ _ _ _ hZImpl
              (by convert pairInProof_27 using 1; funext ω b; exact zModIdentity_52 β
                    (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω)) b ω) (matrixFinrank_2 z)).symm
      _ = finiteIndexInProof (fun b => moveVar g (submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β)))
          (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0 b))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (zModIdentity_52 β (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω)) b ω).trans
              (hnInProof b ω).symm
      _ = _ := (hAevalIffEval.2.zMod_5 _ _ _ g hV0 (matrixFinrank_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have isOpenMemTarget := (isHomogeneousIff (W.rank_act g)).2 (hD x hx)
  rw [isHomogeneousEqSubgroupSub (W.rank_act g), unitsIdentity _ _ (W.rank_act g)] at isOpenMemTarget
  beta_reduce
  rw [rhs]
  exact isOpenMemTarget

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end
