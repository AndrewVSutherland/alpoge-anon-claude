module

public import P.Framework.GaussianModels.StepRankIntegrals.IntervalIntegralHanti
public import P.Framework.GaussianModels.StepRankIntegrals.Local

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

section Closed
variable {T : ClosedSubmoduleSystem} {ρ : Type} [Fintype ρ]

theorem scalarColumnImageMembership (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.columnImage v ∈ T.C ρ :=
  T.map_mem_C _ U h
theorem hSSIdentityMem : T.o ∈ T.C Unit := by
  simpa only [ClosedSubmoduleSystem.nIdentity] using ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := Unit)
theorem scalarColumnImageIdentity_2 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.scale t (U.columnImage v) = (T.scale t U).columnImage v :=
  ClosedSubmoduleSystem.mapMatrixEqUnits t _ h
theorem relIdentity_64 {P P' V : T.Sub ρ} (hP : T.IsPure P) (hP' : T.IsPure P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hValuePos_4 : 0 ≤ ϑ) : T.rel P' (T.subInProof ϑ (P ⊔ V)) =
      T.rel (T.scale φ P') (P ⊔ (T.scale φ V ⊔ T.scale (φ + ϑ) (T.o.pow ρ))) := by
  have ho := ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := ρ)
  have hIntermediateFieldIdentity := (T.C ρ).sup_mem hP.1 hV
  rw [ClosedSubmoduleSystem.subInProof, ← ClosedSubmoduleSystem.relEqENNReal φ hP'.1 ((T.C ρ).sup_mem hIntermediateFieldIdentity (T.scale_mem_C ϑ _ ho)),
    ClosedSubmoduleSystem.supMemHSEq φ hIntermediateFieldIdentity (T.scale_mem_C ϑ _ ho), ClosedSubmoduleSystem.supMemHSEq φ hP.1 hV, ← ClosedSubmoduleSystem.singleEqMul φ ϑ ho,
    sup_assoc]
  refine T.relIdentity_3 ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((ClosedSubmoduleSystem.monotoneInProof φ hV ho).2 hVo)
    (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((ClosedSubmoduleSystem.monotoneInProof φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.scale (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.scale (ϑ * (n + 1)) (T.o.pow ρ)

theorem relBound_41 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.IsPure (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (hAddBound_24 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.scale (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.subInProof ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.scale (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.scale (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have htermImpl : ∀ i : Fin n, T.rel (P (i + 1)) (T.subInProof ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg hValuePos_4 (by positivity)
    have hinImpl : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [relIdentity_64 (hP i) (hP (i + 1)) (hV i) ((hAddBound_24 i).trans (hP _).2.1) hφ hValuePos_4, hFs,
      sup_comm (F _), T.relIdentity]
    refine T.relBound _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.scale_le _ (mul_nonneg hValuePos_4 (by positivity)) _ (hV j)).trans
          ((hAddBound_24 j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((ClosedSubmoduleSystem.monotoneInProof _ (hV j) ho).2 ((hAddBound_24 j).trans (hP _).2.1)).trans
            (ClosedSubmoduleSystem.subAddCancelSubNonnegLe ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.scale_le _ (mul_nonneg hValuePos_4 (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => htermImpl i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, rangeEqRel _ hmono n, h0,
    ← T.relIdentity B]
  exact T.relBound_3 hlast _
theorem grpOverBound_6 {M : FiniteMassSubmoduleSystem.{0} ℚ} (b : ClosedSubPurePureData M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.grpOver U).columnImage v ≤ b.grpOver (U.columnImage fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : PowerInvariantGaussianModel} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem repDegGt {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    Z.J s = jd s.v (fun i => Z.F (s.x i)) s.β :=
  ((diteEqLeftOfFintypeGt Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem grpOverEqENNReal {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.scale (-a) (D.grpOverPrimes_2.grpOver (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.grpOverPrimes_2.grpOver (subInProof_19 s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.IsPure (A a) := fun a => by rw [hA]; exact (D.grpOverPrimes_2.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.grpOverPrimes_2.grpOver.monotone (antitoneInProof_9 _ _ _ h)
  have rk : ∀ b, D.R.T.localRank (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      stepCard s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [SupCommLeSupOfLeLeftTheory.stepIdentity_12, hA, (D.grpOverPrimes_2.pure _).2]
  have int : Integrable fun b => D.R.T.localRank (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using integrableInProof_2 Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, integralIdentity⟩ := ClosedSubmoduleSystem.rangeEqCard pure anti int
  have hnCImpl : n ∈ D.R.T.C ρ := D.R.T.L_le_C ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : isUnitGtElim s.v (fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine atomBound fun i => ?_
    have hx := hs.1 i
    have csup := D.R.rangeGt_4 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) hx
    have mem : ∀ b, D.R.mvPolynomialEqLam (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.hGrpOverIdentity_3 _ b hx]
      exact (D.grpOverPrimes_2.pure _).1.1
    have hn' := D.R.T.scale_mem_C (s.β i) n hnCImpl
    have le1Impl : (D.R.U (s.x i)).columnImage (fun j => s.v j i) ≤ D.R.T.scale (s.β i) n := by
      refine comapSubmoduleIff.2 ((csup.2.2 _ (D.R.T.inf_comap_mem_C _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (comapSubmoduleIff.1 ?_))).trans
          inf_le_right)
      change (D.R.T.scale (-b) (D.R.mvPolynomialEqLam (s.x i) b)).columnImage (fun j => s.v j i) ≤ _
      have col : (D.R.mvPolynomialEqLam (s.x i) b).columnImage (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.hGrpOverIdentity_3 _ b hx, hA]
        refine (grpOverBound_6 D.grpOverPrimes_2 _ _).trans (D.grpOverPrimes_2.grpOver.monotone ?_)
        simpa only [add_sub_cancel_right] using
          stepBoundInProof_18 s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← scalarColumnImageIdentity_2 (-b) _ (mem b)]
      refine ((ClosedSubmoduleSystem.monotoneInProof _ (scalarColumnImageMembership _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, ClosedSubmoduleSystem.singleEqMul _ _ (pure _).1]
      exact (ClosedSubmoduleSystem.monotoneInProof _ (D.R.T.scale_mem_C _ _ (pure _).1) hnCImpl).2 (sup.2.1 _ ⟨_, rfl⟩)
    have mvPolynomialPolynomial_4 := (ClosedSubmoduleSystem.monotoneInProof (-s.β i) (scalarColumnImageMembership _ (hU i)) hn').2 le1Impl
    rw [← ClosedSubmoduleSystem.singleEqMul _ _ hnCImpl, neg_add_cancel, ClosedSubmoduleSystem.sIdentity hnCImpl] at mvPolynomialPolynomial_4
    exact (scalarColumnImageIdentity_2 _ _ (hU i)).ge.trans mvPolynomialPolynomial_4
  have hspanImpl : isUnitGtElim s.v (fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.toLatticeSystem.submoduleSystemMembership (matrixMulApply_3 hs.2) fun i => ClosedSubmoduleSystem.hSTendstoMem _ (D.R.fMembershipMem (hs.1 i))
  have hvol : D.R.T.toLatticeSystem.logIndex n = Z.J s := by
    rw [integralIdentity, repDegGt hs, jd]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (isUnitGtElim s.v fun i => D.R.T.scale (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ hspanImpl).2⟩)
      (D.R.T.relBound_2 _ _ _)
  have e := ClosedSubmoduleSystem.comapDistinctEqIntegralIdentity hn hspanImpl
  rw [ClosedSubmoduleSystem.comapDistinct, D.R.T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
