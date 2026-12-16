import P.SiegelModularVarieties.AnalyticDiscs.IsOpenMemTarget
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}

theorem powBoundInProof_229 (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem powLeExp_11 (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem submoduleCondition_4 : SubmoduleCondition_49 := by
  classical
  intro j2Impl _ powBoundLeTrans specialisesElim isHomogeneousDvdCastRingHom short valuationEqOne_5 ch prodEqOne colIdentity isOpenMemTarget ind bp uniqInProof_5 evalEqZero_3 g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := powBoundInProof_229 c₁ C c₀
  obtain ⟨_, -, E1Impl⟩ := valuationEqOne_5 g
  obtain ⟨_, -, E2⟩ := valuationEqOne_5 (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX heightLeFinrank hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, n2Impl⟩ := hc X hX
  have hF := evalEqZero_3 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, hNeInProof, hD, ho, hfin, hnon, hcard, hsep, logHeightLeNum⟩ :=
    bp d h X hX heightLeFinrank (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hNeInProof a (mem_ball_self hε) I iMembership
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hHahnSeriesIdentity : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, hok, hc0, hR, hk, hLogBound_36, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hHahnSeriesIdentity))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (powBoundLeTrans _ _ e _ S Γ hS hcon.nonempty _ hb)
    (isHomogeneousDvdCastRingHom _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have hLamIdentity_3 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hC3 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have hVLeK : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hEqInProof_39 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hIndepEqMono : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at hVLeK hEqInProof_39 hIndepEqMono n1
  generalize X ^ c = W at n1 n2Impl ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hExpEqBy_25 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hAddLePmin : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hk3 := (powLeExp_11 k 0 V hVLeK (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, hvImpl⟩ := uniqInProof_5 g
  have han : ∀ j (D : Set (submoduleInProof_9 (g + g))), AnalyticOnNhd ℂ (symSubmatrix j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = fromBlocksSym fun j => symSubmatrix j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (hvImpl v).1]
  have hm : ∀ p ∈ S, ∀ j, symSubmatrix j p.2.1 ∈ submoduleInProof_11 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, symSubmatrix j (submoduleInProof_13 γ.1 p.2.1) = submoduleInProof_13 (ρ j γ) (symSubmatrix j p.2.1) := fun p hp γ j => by
    have := ((hvImpl _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (hvImpl _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (symSubmatrix j p.2.1)) (sym (symSubmatrix j q.2.1)) := fun p hp q hq κ hκ =>
    ((hvImpl _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨mvPolynomialInProof_1018, h₀⟩ := hLogBound_36 0 (mem_ball_self hok.1)
  obtain ⟨ε', hε', valuationAlgebraMap_5⟩ := isOpenMemTarget _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hBallSubsetBallIdentity := hNeInProof y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : mvPolynomialEqLam r y I ∈ ball (mvPolynomialEqLam r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hFieldTermLeMul, hbrImpl⟩ := colIdentity _ d e _ S Γ X r y hS hH hO hBallSubsetBallIdentity
  obtain ⟨T₀, hT₀, hTS, hAInProof_3⟩ := hO (mvPolynomialEqLam r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y β ∧ β I = inrIdentity γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3Impl⟩ := valuationAlgebraMap_5 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hFieldTermLeMul I iMembership _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ hok).1 a' hst).2.1
    rw [hc0, e0] at e2
    have e4 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) e3Impl).2.2.2.1 γ
    rw [← symEqArithmeticAction j2Impl γ _ (hH _ hq'), ← symEqArithmeticAction j2Impl γ _ (hH _ hq)] at e4
    have e5 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq'))).2 _ hAddLePmin e2).2.2.1 3 _ zero_le_three e4
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.intermediateFieldAlgebraicNumbers γ hγ _ hq))).2 _ (by linarith) e5).2.1 _ hk3
  choose β γ hγ hβ hWeightNotMem hNotMemEraseIdentity using h1
  have h2 := fun i => (hbrImpl _ (hβ i)).2
  choose mapsToIdentity T hT hp0 hpX hper using h2
  have hM := fun i j => prodEqOne g (mapsToIdentity i) (fun u => symSubmatrix j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analyticOnNhdGt_2 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (symSubmatrix j (a₀.β 0)) ∈ pNeEval g := hm _ h₀
  have hsa : ∀ v ∈ submoduleInProof_11 g, ∀ δ : submoduleAddSubmonoid g, arithmeticActionImpl δ.1 (sym v) ∈ pNeEval g := fun v hvImpl δ => by
    rw [← symEqArithmeticAction j2Impl δ v hvImpl]
    exact ((j2Impl g).2.2.2 δ v hvImpl).2.1
  have hok' : (a₀.map (symSubmatrix false)).subalgebraSubring :=
    (((ch _ 0 a₀ hok).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, mapsToIdentity, fun i => ⟨T i, hT i⟩, _, a₀.map (symSubmatrix false), fun j => sym (symSubmatrix j (a₀.β 0)),
    ⟨hind, hr, hBallSubsetBallIdentity, hT₀, hβ, fun β' hβ' => ?_, hFieldTermLeMul, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨hok', hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ hMLeIntermediateField hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I iMembership
    obtain ⟨δ, hδ, hmem⟩ := hAInProof_3 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hbrImpl _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hWeightNotMem, Equiv.symm_apply_apply, ← colIdentityIdentity j2Impl _ _ _ (hH _ hq), inrIdentityEqQ j2Impl _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ hok).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ hok').1 _ s1).1).2.1 ((a₀.map (symSubmatrix false)).map (submoduleInProof_13 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := hLogBound_36 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (specialisesElim _ Unit InrInlCondition_2 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((specialisesElim _ Unit InrInlCondition_2 (fun _ _ => True) k 1 _ _ (a₀.map (symSubmatrix false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (submoduleInProof_13 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ hok).1 _ hδ).2.1
    rw [hc0] at e2
    have e3Impl : Eqv (2 ^ k) (sym (symSubmatrix j (a₀.β 0))) (sym (symSubmatrix j (submoduleInProof_13 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.intermediateFieldAlgebraicNumbers δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, symEqArithmeticAction j2Impl _ _ (hm _ h₀ j)] at e3Impl
    exact (((E1Impl _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ hAddLePmin e3Impl).2.1 _
      (le_trans (by linarith) (hk3.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := hLogBound_36 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (logHeightLeNum m Q hQ hMLeIntermediateField)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := logHeightLeNum 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← symEqArithmeticAction j2Impl α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 n2Impl)
  · have hI := (hβ i).2 I iMembership
    have e1 : Eqv (Real.exp V) (sym (symSubmatrix j (a₀.β 0))) (sym (symSubmatrix j (β i I).1)) := hE _ h₀ _ hI _ (hNotMemEraseIdentity i) j
    have hsIImpl : sym (symSubmatrix j (β i I).1) ∈ pNeEval g := hm _ hI j
    have hp := (powLeExp_11 k (mapsToIdentity i) V hVLeK (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ mapsToIdentity i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((E1Impl _ (hs₀ j)).2.2.2 _ hsIImpl).2 _ hV1 e1
    have hVV : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((E1Impl _ hsIImpl).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have e3Impl := (((E1Impl _ hsIImpl).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have e4 := (((E1Impl _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le e3Impl
      exact (((E1Impl _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le hVV hV1) e4).2.1 _ hVW
    · have e2 := (((E1Impl _ hsIImpl).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((mapsToIdentity i : ℝ) - 2)]) hp)
      exact (((E1Impl _ (hs₀ j)).2.2.2 _ hb.1).2 _ hVV (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ hExpEqBy_25

end SiegelModularVarieties.GaloisOrbitLemmas
