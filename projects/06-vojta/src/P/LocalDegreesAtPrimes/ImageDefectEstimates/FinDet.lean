import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesSupportMonomialCondition

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomialCondition
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem ClosedImpl BinaryForms PadicValIntPureTheory

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem toLinearMapIdentity (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) := by
  have h := A.B.matrixSub_2 ℓ (intMatrixCast (𝓞 A.F) t) S
  rwa [A.B.matrixInProof_101, show mvPolynomialFractionRing (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t by ext k i; simp [mvPolynomialFractionRing, intMatrixCast]] at h

theorem subIdentity_2 : A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natDegreeNeEval_2 ℓ).T.o.pow ι :=
  EvalIdentityCastNeZeroCondition.xEqY_6 (A.B.hGrpOverIdentity ℓ ⊤).1 EvalIdentityCastNeZeroCondition.cardIdentity_5 (A.B.hGrpOverIdentity ℓ ⊤).1.2.1 (by
    rw [(A.B.hGrpOverIdentity ℓ ⊤).2, EvalIdentityCastNeZeroCondition.cardIdentity_25, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.eNNRealLeMetric, mul_one])

theorem grpOverEqInf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.grpOver ℓ (s.inf fun j => (S j).comap (intMatrixCast A.F (t j))) =
      (A.natDegreeNeEval_2 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.grpOver ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subIdentity_2 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.grpOverIdentity, ih, inf_assoc, inf_comm (s.inf _)]

open Classical in
theorem grpOverEqUniv (U : ι → A.M.Sub Unit) : A.B.grpOver ℓ (BinaryForms.piSubspace U) =
    Finset.univ.inf fun j => (A.B.grpOver ℓ (U j)).comap fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := grpOverEqInf A ℓ Finset.univ (fun j : ι => matrixInProof_76 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, intMatrixCast A.F (matrixInProof_76 ℤ fun _ : Unit => j) = matrixInProof_76 A.F fun _ : Unit => j from
    fun j => matrixIdentity_112 (Int.castRingHom A.F) _] at h
  rw [show BinaryForms.piSubspace U = Finset.univ.inf fun j => (U j).comap (matrixInProof_76 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => aevalMemSubmodule_3.2 fun j => ?_
  have := (A.B.hGrpOverIdentity ℓ (U j)).1.2.1 (comapSubmoduleIff_4.1 (infIff.1 hx j (Finset.mem_univ j)))
  rwa [nIdentity] at this

theorem matrixDistinct {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.primesENNReal t S ≠ ∞) : A.B.relGrpOver ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem matrixIdentity_116 (u : ℤ) (e : ℕ) : intMatrixCast A.F (ev u e) = monomialRow ((u : A.F), 1) e := by
  ext k i
  simp [monomialRow]

theorem shiftIdentity_3 (n : ℕ) : intMatrixCast A.F (shift n) = polyMulMatrix X n n := by
  ext r i
  simp [addIdentity_216]

theorem truncIdentity_2 (n e : ℕ) : intMatrixCast A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem relBound_16 (Γ : A.M.Sub (Fin e))
    (hlg : FiniteMassSubmoduleSystem.rank (Γ.map (intMatrixCast A.F (ev u e))) = FiniteMassSubmoduleSystem.rank (Γ.map (intMatrixCast A.F (ev 0 e)))) (n : ℕ) :
    (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (Γ.map (intMatrixCast A.F (ev u e)))) ((A.B.grpOver ℓ Γ).map (ev u e) ⊔
      (A.natDegreeNeEval_2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.grpOver ℓ (Γ.map (intMatrixCast A.F (ev u e))))) ≤
      n * A.B.relGrpOver ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.hGrpOverIdentity ℓ Γ).1
  refine (relBound_18 (A.B.hGrpOverIdentity ℓ _).1.1 ((A.natDegreeNeEval_2 ℓ).T.map_mem_C _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [relIdentity_28 (A.B.hGrpOverIdentity ℓ _).1 (A.B.hGrpOverIdentity ℓ (Γ.map (intMatrixCast A.F (ev 0 e)))).1
    (by rw [(A.B.hGrpOverIdentity ℓ _).2, (A.B.hGrpOverIdentity ℓ _).2, hlg]) (toLinearMapIdentity A ℓ _ Γ) (toLinearMapIdentity A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padicValIntBound (A.B.normLeN ℓ) hu (uDvdSub u) hΓ.2.1) le_sup_right)
      (sup_le (padicValIntBound (A.B.normLeN ℓ) hu (fun k i => dvd_sub_comm.1 (uDvdSub u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.natDegreeNeEval_2 ℓ).T.relBound _ le_sup_left

theorem grpOverBound {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hJImpl : Γ.map (intMatrixCast A.F (trunc ℤ n e)) ≤ H) :
    (A.B.grpOver ℓ Γ).map (ev u e) ≤ (A.B.grpOver ℓ H).map (ev u n) ⊔
      (A.natDegreeNeEval_2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natDegreeNeEval_2 ℓ).T.o.pow Unit) := by
  rw [← padicValIntIdentity_2]
  refine (padicValIntBound (A.B.normLeN ℓ) (pow_ne_zero n hu) (powDvdTrunc u n)
    (A.B.hGrpOverIdentity ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.hIdentity]
  exact monoIdentity _ ((toLinearMapIdentity A ℓ _ Γ).trans ((A.B.grpOver ℓ).mono hJImpl))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.natDegreeNeEval_2 ℓ).T.Sub Unit}
  (hRingHomIdentity_2 : ∀ i : ℕ, (A.natDegreeNeEval_2 ℓ).T.scale (i * padicValInt ℓ u) (A.B.grpOver ℓ (U i)) ≤ 𝔫)
include mono top hRingHomIdentity_2

theorem relLeENNReal_3 {H : A.M.Sub (Fin n)} (hN : H.map (intMatrixCast A.F (shift n)) ≤ H) :
    (A.natDegreeNeEval_2 ℓ).T.rel ((A.B.grpOver ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank (M := A.M) (H ⊓ piSubspace fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ piSubspace fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, subEqTop, inf_top_eq]
  have low : (A.natDegreeNeEval_2 ℓ).T.scale (padicValInt ℓ (u ^ n)) ((A.natDegreeNeEval_2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicValIntIdentity_2, ← subIdentity_2 A ℓ, ← top]
    exact hRingHomIdentity_2 n
  have h := relLeENNReal_4 (H := fun i => A.B.grpOver ℓ (F i)) (Z := 𝔫.comap (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.B.hGrpOverIdentity ℓ _).1)
    (fun i => (A.B.grpOver ℓ).mono (inf_le_inf_left H (subTopUniqueLe fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.hGrpOverIdentity ℓ _).2, (A.B.hGrpOverIdentity ℓ _).2, last, ← MeasuredSubmoduleSystem.relIdentity_6] at h
  · refine ((A.B.grpOver ℓ).mono inf_le_right).trans (comapSubmoduleIff.1 ?_)
    rw [grpOverEqUniv]
    refine univLeZ _ _ fun j => ?_
    rw [depIdentity_2, A.B.normLeN ℓ _ (A.B.hGrpOverIdentity ℓ _).1.1 _ (pow_ne_zero _ hu), padicValIntIdentity_2]
    exact hRingHomIdentity_2 j
  · have pure := (A.B.hGrpOverIdentity ℓ (F (i + 1))).1
    rw [← A.B.normLeN ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (addBound_21 _ _ _).trans (sup_le_sup ((toLinearMapIdentity A ℓ _ _).trans ((A.B.grpOver ℓ).mono ?_)) (comapSubmoduleIff.1 ?_))
    · refine (leInfInfLeLeftLe _ _ _).trans (inf_le_inf hN ?_)
      rw [shiftIdentity_3]
      exact addBound_108 U n i
    · rw [Sub.hIdentity]
      refine (padicValIntBound (A.B.normLeN ℓ) (pow_ne_zero n hu) (powDvdMatrix u) pure.2.1).trans ?_
      rwa [matrixEqBot, bot_sup_eq]

theorem relGrpOver_7 {Γ : A.M.Sub (Fin e)}
    (hlg : FiniteMassSubmoduleSystem.rank (Γ.map (intMatrixCast A.F (ev u e))) = FiniteMassSubmoduleSystem.rank (Γ.map (intMatrixCast A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (hJImpl : Γ.map (intMatrixCast A.F (trunc ℤ n e)) ≤ H) (hN : H.map (intMatrixCast A.F (shift n)) ≤ H) :
    (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (Γ.map (intMatrixCast A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank (M := A.M) (H ⊓ piSubspace fun j : Fin n => U j)) ≤
      n * A.B.relGrpOver ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteMassSubmoduleSystem.rank H) := by
  have low : (A.natDegreeNeEval_2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natDegreeNeEval_2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← subIdentity_2 A ℓ, ← top]
    exact hRingHomIdentity_2 n
  have pure := (A.B.hGrpOverIdentity ℓ (Γ.map (intMatrixCast A.F (ev u e)))).1
  have mid : (A.B.grpOver ℓ Γ).map (ev u e) ⊔
      (A.natDegreeNeEval_2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.grpOver ℓ (Γ.map (intMatrixCast A.F (ev u e)))) ≤
      (A.natDegreeNeEval_2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natDegreeNeEval_2 ℓ).T.o.pow Unit) ⊔ (A.B.grpOver ℓ H).map (ev u n) :=
    sup_le ((grpOverBound hu hJImpl).trans_eq (sup_comm _ _))
      (((monotoneInProof _ pure.1 hSSIdentityMem).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.natDegreeNeEval_2 ℓ).T.relBound_3 mid 𝔫
  rw [MeasuredSubmoduleSystem.relIdentity_9 _ low] at h₂
  refine (add_le_add (((A.natDegreeNeEval_2 ℓ).T.relBound_2 _ _ 𝔫).trans
    (add_le_add (relBound_16 hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (relLeENNReal_3 hu mono top hRingHomIdentity_2 hN)

omit hu mono top hRingHomIdentity_2

variable {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem finInProof (e : ℕ) : A.B.toGaussianGeometry.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem truncBound_2 (e n : ℕ) : (E.sections e).map (intMatrixCast A.F (trunc ℤ n e)) ≤ (E.saturatedHull e).supportMemIdeal 1 n := by
  refine le_iSup_of_le e ?_
  rw [matrixEqOne_3, comapIffValuation_4, truncIdentity_2]
  exact monoIdentity _ (E.leRflMonotoneLe le_rfl)

theorem matrixZModIdentity_5 {u : ℤ} (h : E.subalgebraMvPolynomial ((u : A.F), 1)) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank ((E.sections e).map (intMatrixCast A.F (ev u e))) = E.matrixZMod e := by
  rw [matrixIdentity_116]
  exact E.matrixZModIdentity_5 h e

end PrimesSupportMonomialCondition

open PrimesSupportMonomialCondition PadicValIntPureTheory BinaryForms in
theorem finDet : PrimesSupportMonomialCondition := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := PrimesSupportMonomialCondition.relGrpOver_7 (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.natDegreeNeEval_2 ℓ).T.scale (R * (padicValInt ℓ u : ℝ≥0)) ((A.natDegreeNeEval_2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.hGrpOverIdentity_2]; exact grpOverLeMul (A.natDegreeNeEval_2 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sections e) (by rw [PrimesSupportMonomialCondition.matrixZModIdentity_5 E hoff, PrimesSupportMonomialCondition.matrixZModIdentity_5 E (by exact_mod_cast h₀)])
    (PrimesSupportMonomialCondition.truncBound_2 E e _)
    (by rw [PrimesSupportMonomialCondition.shiftIdentity_3]; exact (E.saturatedHull e).chartMatrixLe det _ _)
  have hMatrixDistinctIdentity := PrimesSupportMonomialCondition.matrixDistinct A ℓ (A.dg.summable (ev 0 e) _ (PrimesSupportMonomialCondition.finInProof E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FiniteMassSubmoduleSystem.rank S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  have gramInProof_3 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hMatrixDistinctIdentity,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).supportMemIdeal 1 (2 * R)))⟩
  have keyImpl := ENNReal.toReal_mono gramInProof_3 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top gramInProof_3 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 gramInProof_3).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, SaturatedFamily.mulIdentity_17 _ det,
    E.isSaturatedEqMatrixZMod] at keyImpl
  have low := relBound_21 (A.natDegreeNeEval_2 ℓ) (A.B.hGrpOverIdentity ℓ ((E.sections e).map (intMatrixCast A.F (ev u e)))).1 z (padicValInt ℓ u) R
  rw [(A.B.hGrpOverIdentity ℓ _).2, PrimesSupportMonomialCondition.matrixZModIdentity_5 E hoff] at low
  rw [SaturatedFamily.matrixLimUnder, mulEqPrime, E.isSaturatedEqMatrixZMod, NumberFieldPrimesPlaceDegData.grpOverPrimes]
  push_cast at keyImpl low
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
