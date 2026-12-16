import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.UpdateMembership
import P.EllipticTranscendence.PfaffianZeroCounting.VolumeLeCard

set_option autoImplicit false

namespace SiegelOptimalBounds.BallEvalCondition_2

open ModularRelationBounds.K ModularRelationBounds.K.FderivProdMkDivImTheory ModularRelationBounds.K.OfIsUnitDetFinrankEqOneIffTheory ModularRelationBounds.K.CompContDiffOnImCLMTheory Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ padicAlgCl_21 μ ι : Type} [Fintype κ] [Fintype padicAlgCl_21] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : HasDerivAtCondition X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem avImpl [DecidableEq padicAlgCl_21] (hB : IsOpen B) (hd : finrank ℝ X = finrank ℝ (padicAlgCl_21 ⊕ μ → ℝ)) {g : (μ → ℝ) → padicAlgCl_21 → ℝ}
    (hg : Continuous g) (S : Finset padicAlgCl_21) {b : ℕ → ℕ} (submoduleInProof_8 : Monotone b) (hC : SmoothSmoothBijContDiffOnData C M ξ) (hb : NormedAddCommGroupNormedSpace_4 C b)
    (h : ComplIsComplStepRevData C M ξ l B ψ K) (h2 : 2 ≤ M) (hM : finrank ℝ X ≤ M) {H : X → padicAlgCl_21 → ℝ} (hH : ∀ i, addSubmonoidInProof C M fun x => H x i)
    (s : padicAlgCl_21 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim (S.piecewise (g n) s) n ∈ IsClosedIsOpenCondition C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b ((4 * finrank ℝ X + 4) ^ S.card * M) : ℕ) := by
  classical
  induction S using Finset.induction_on generalizing C M b H s with
  | empty =>
    simpa only [Finset.piecewise_empty, Finset.card_empty, pow_zero, one_mul] using
      volumeLeCard hC.smooth (continuousLinearMapInl hC.smooth hb M hM) h hB hd hH s
  | insert a S ha ih =>
  obtain ⟨m, m1, prodEqMul⟩ := h.singleMembership
  have cH := contDiffOnInProof hC.smooth (toLinearMapPiApplyEqSumUniv hH)
  have c1 := contDiffOnGtElim cH h.cd
  have hd' : finrank ℝ X = finrank ℝ ((padicAlgCl_21 → ℝ) × (μ → ℝ)) := by simp [hd]
  obtain ⟨J, j1Impl, j2Impl⟩ := ((submoduleMatrix_46 X C).2.2.1 _ (M + M) (fun x => ((fderiv ℝ H x).prod
    ((m x).comp (fderiv ℝ l x))).comp (ξ x)) fun e => continuousLinearMapInlGt (addGtFderiv submoduleMatrix_46 hC (toLinearMapPiApplyEqSumUniv hH) e)
      (monoInProof_2 (prodEqMul e) (M.le_add_right M))).1 hd'.symm
  have toFunFinsupp : (C.detLog J).U = CoeffEvalCondition C.U fun x => Sum.elim (H x) (l x) := Set.ext fun x => and_congr_right fun hx => by
    have e := fderivEqElim_2 ((cH.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
      ((h.cd.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
    rw [j2Impl, ContinuousLinearMap.coe_comp', Bijective.of_comp_iff _ (hC.bij x hx)]
    refine ⟨fun u ζ η v => u.1 ?_, fun u => bijectiveInProof_3 hd' fun ζ η v => u ?_⟩
    · rw [e, e, Sum.elim_eq_iff] at v
      exact Prod.ext v.1 (congrArg (m x) v.2)
    · rw [e, e]
      exact congrArg₂ Sum.elim (congrArg Prod.fst v) (m1 x hx (congrArg Prod.snd v))
  have hN := detLog_2 hC j1Impl
  have le : M ≤ M + finrank ℝ X * (M + M) + 2 := by omega
  obtain ⟨ρ, p1, -, p2⟩ := hN.mvPolynomialIffAeval
  have hSmoothIdentity := contDiffOnInProof_2 hN.smooth p1
  have hL := toFunFinsupp ▸ continuousOnFderivOfIsOpenLeRfl hd hC.smooth.1 c1
  have hHImpl : ∀ i, addSubmonoidInProof (C.detLog J) (M + finrank ℝ X * (M + M) + 2) fun x => update (H x) a (ρ x) i := fun i => by
    by_cases e : i = a
    · simpa only [e, update_self] using p1
    · simpa only [update_of_ne e] using (addSubmonoidDetLog J (hH i)).mono le
  have cl := h.cd.mono (show (C.detLog J).U ⊆ C.U from fun _ h => h.1)
  have comapIffValuation : Continuous fun n => Sum.elim ((insert a S).piecewise (g n) s) n := continuous_pi (by
    rintro (i | i)
    · simp only [Sum.elim_inl, Finset.piecewise]
      split_ifs <;> fun_prop
    · exact continuous_apply i)
  let G : ℕ → Set (μ → ℝ) := fun k => B ∩ (fun n => Sum.elim ((insert a S).piecewise (g n) s) n) ⁻¹'
    IsClosedIsOpenCondition ((C.detLog J).U ∩ ρ ⁻¹' Iio k) (fun x => Sum.elim (H x) (l x)) N
  have mG : Monotone G := fun k k' u n ⟨v, Z, z1Impl, z2Impl⟩ => ⟨v, Z, z1Impl, fun x hx => ⟨⟨⟨(z2Impl x hx).1.1.1,
    preimage_mono (Iio_subset_Iio (Nat.cast_le.2 u)) (z2Impl x hx).1.1.2⟩, (z2Impl x hx).1.2⟩, (z2Impl x hx).2⟩⟩
  refine (mul_le_mul_right (measure_mono (t := ⋃ k, G k) fun n hn => ?_) _).trans ?_
  · obtain ⟨v, Z, z1Impl, z2Impl⟩ := hn
    obtain ⟨c, hc⟩ := (Z.finite_toSet.image ρ).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k, v, Z, z1Impl, fun x hx => ⟨⟨⟨toFunFinsupp.ge (z2Impl x hx).1, (hc ⟨x, hx, rfl⟩).trans_lt hk⟩, (z2Impl x hx).1.2⟩,
      (z2Impl x hx).2⟩⟩
  rw [mG.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have hSubGt_2 : IsOpen (G k) := hB.inter ((isOpenInProof_3 hd (hSmoothIdentity.continuousOn.isOpen_inter_preimage hL.1 isOpen_Iio)
    (hL.2.1.mono inter_subset_left)).preimage comapIffValuation)
  obtain ⟨R, r1, r2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (k : ℝ) (k + 1)) (by simp)
    (ae_restrict_of_ae ((Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun n R => n ∈ G k → R ∈ Ioo (k : ℝ) (k + 1) →
      update (Sum.elim ((insert a S).piecewise (g n) s) n) (.inl a) R ∈ IsClosedIsOpenCondition (C.detLog J).U
        (fun x => Sum.elim (update (H x) a (ρ x)) (l x)) N)
      ((hSubGt_2.preimage continuous_fst).measurableSet.imp ((isOpen_Ioo.preimage continuous_snd).measurableSet.imp
        ((isOpenInProof_3 hd hL.1 (contDiffOnGtElim (contDiffOnInProof hN.smooth (toLinearMapPiApplyEqSumUniv hHImpl)) cl)).preimage
          ((comapIffValuation.comp continuous_fst).update _ continuous_snd)).measurableSet))).1
      (Eventually.of_forall fun n => eventually_imp_distrib_left.2 fun hn => by
        simpa only [Sum.update_elim_inl] using updateMembership_2 hL hSmoothIdentity p2 (.inl a) hn.2)))
  refine le_trans (mul_le_mul_right (measure_mono_ae (r2.mono fun n u hn => ?_)) _)
    ((ih (b := fun M' => b (M' + finrank ℝ X * (M + M) + 3)) (fun _ _ u => submoduleInProof_8 (by omega)) hN (detLogGtAdd hC.smooth j1Impl hb)
      ⟨cl, ⟨m, fun x hx => m1 x hx.1, fun e φ => (addSubmonoidDetLog J (prodEqMul e φ)).mono le⟩, fun j => (addSubmonoidDetLog J (h.mNePolynomial j)).mono le,
        fun x hx => h.valuationLePow x hx.1⟩ (h2.trans le) (hM.trans le) hHImpl (update s a R)).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (submoduleInProof_8 ?_))))
  · have := u hn r1
    refine ⟨hn.1, ?_⟩
    rwa [Sum.update_elim_inl, Finset.piecewise_insert, update_idem, Finset.update_piecewise_of_notMem _ _ _ ha] at this
  · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have : 1 ≤ (4 * finrank ℝ X + 4) ^ S.card := Nat.one_le_pow _ _ (by omega)
    generalize (4 * finrank ℝ X + 4) ^ S.card = w at *
    calc _ ≤ w * (M + finrank ℝ X * (M + M) + 2) + w * (finrank ℝ X * (M + M) + 3) :=
          (add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ this) _)
      _ ≤ _ := (mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ (by nlinarith))

end SiegelOptimalBounds.BallEvalCondition_2
