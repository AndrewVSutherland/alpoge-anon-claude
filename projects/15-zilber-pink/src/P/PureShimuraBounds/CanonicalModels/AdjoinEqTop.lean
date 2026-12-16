import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal

set_option autoImplicit false
namespace PureShimuraBounds.CanonicalModels.LeOfAddRightLeOfNatLeTheory
open PureShimura PureShimura.Dt
variable {F G : ℕ → ℕ} {D : Dt} {R B j k : ℕ} {κ : Type}

theorem powIdentity_714 (F : ℕ → ℕ) (j : ℕ) : casesZero F^[j] = F^[j * 99] := (Function.iterate_mul F j 99).symm
theorem xLePow_2 (g : submoduleCompletion F) (h : j ≤ k) : F^[j] ≤ F^[k] := matrixEqTrace g h
theorem fLePow_4 (g : submoduleCompletion F) (h : 0 < k) : F ≤ F^[k] := matrixEqTrace g (j := 1) h
theorem existsEqSuccOfNeZeroNe (g : submoduleCompletion F) (h : SubmoduleIsHomogeneousCondition F) (p : 0 < k) : SubmoduleIsHomogeneousCondition F^[k] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact iterateSuccApplyLeAddLeft g h k
theorem valInProof_25 (g : submoduleCompletion F) {u : _ → κ → ℂ} (h : Val F^[j] D (F B) u) : Val F^[j + 1] D B u :=
  fun B' b y c => h (F B') (g.mono b) y (c.mono (succHG g _))
theorem monoSubring (g : submoduleCompletion F) (h : SubringSubMembershipCondition_2 F^[j] D (F R)) : SubringSubMembershipCondition_2 F^[j + 1] D R := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h (F B) (g.mono b) M (subringInProof_92 m (succHG g _))
  ⟨Γ, a, k, r, u, ⟨c.sz.1, c.sz.2.1, valInProof_25 g c.sz.2.2⟩, c.isHomogeneousIdentity, c.sep⟩
theorem logHeightLeLog (g : submoduleCompletion F) (b : ℕ) : b + b ≤ F b := by
  have h : (b + 3) ^ 2 ≤ (b + 3) ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b + b ≤ (b + 3) ^ 2 := by nlinarith
  exact h2.trans (h.trans ((specialisesElim b).trans ((monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) b).trans (g.le b))))

theorem monoLeRfl_12 (g : submoduleCompletion F) (en : SubalgebraAddSubgroupCondition F) (sr : ValCondition_5 F) (quantitativeInProof_4 : SubMembershipSubgroupEquivCondition F) (sp : FiniteDimensionalSubringCondition F) (de : MatrixSubalgebraCondition_2 F) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition F)
    (H : ∀ G, submoduleCompletion G → (FiniteDimensionalSubringCondition G → ColIdentityCardCondition G) ∧ (SubmoduleIsHomogeneousCondition G → IsAlgClosedCondition_2 G) ∧ UpdateFielCondition G ∧ MatrixPullCondition G ∧ CasesZeroCondition_2 G) (a : ℕ) (e : F^[a] = casesZero F) (p : 0 < a)
    (h : (a * 99 + 1) * 99 * 99 * 99 * 99 ≤ k) : ModelSpecCondition_3 F^[k] := by
  have s1 : ∀ D R, mvPowerSeries_3 D R → W.IsStarProjectionCondition D → SubgroupSubgroupOfCarrier F^[a * 99 + 1] D R ∧ SubringSubMembershipCondition_2 F^[a * 99 + 1] D R := by
    intro D R s t
    refine ⟨(quantitativeInProof_4 D R s t).mono (fLePow_4 g (by omega)) le_rfl, monoSubring g ?_⟩
    have s' := ofNatLeSubsemiringDep s (succHG g R)
    rcases en D R s t with c | ⟨D', ι, a1, a2, a3, a4Impl, ackBound_2⟩
    · exact (sr D _ s' t c).mono (fLePow_4 g (by omega)) le_rfl
    · have em := (H F g).1 sp D' _ (quantitativeInProof_4 D' _ a1 a2) ackBound_2
      rw [← e] at em
      have := (H _ (submoduleCompletion_4 g p)).2.1 (existsEqSuccOfNeZeroNe g fractionRingAlgebraMap p) D D' ι _ s' a1 t a2 a3 a4Impl em
      rwa [powIdentity_714] at this
  generalize hb : a * 99 + 1 = b at s1 h
  have pb : 0 < b := by omega
  intro D R s
  obtain ⟨q1Impl, q2Impl⟩ := (H _ (submoduleCompletion_4 g pb)).2.2.1 (de.mono (fLePow_4 g pb)) (existsEqSuccOfNeZeroNe g fractionRingAlgebraMap pb) s1 D R s
  rw [powIdentity_714] at q1Impl q2Impl
  have q3Impl := (H _ (submoduleCompletion_4 g (by omega : 0 < b * 99))).2.2.2.1 D R q1Impl q2Impl
  rw [powIdentity_714] at q3Impl
  have q4Impl := (H _ (submoduleCompletion_4 g (by omega : 0 < b * 99 * 99))).2.2.2.2 D R (q1Impl.mono (xLePow_2 g (by omega)) le_rfl) q3Impl
  rw [powIdentity_714, powIdentity_714] at q4Impl
  exact ⟨q1Impl.mono (xLePow_2 g (by omega)) le_rfl, q4Impl.mono (xLePow_2 g h) le_rfl fun _ _ _ _ u => u⟩

theorem szpiro (F : ℕ → ℕ) : MatCondition F := fun g en sr quantitativeInProof_4 sp de fractionRingAlgebraMap H => by
  rw [powLeAck_3]
  exact monoLeRfl_12 g en sr quantitativeInProof_4 sp de fractionRingAlgebraMap H 99 rfl (by norm_num) (by norm_num)

theorem subIsSymm (g : submoduleCompletion F) (s : mvPowerSeries_3 D R) (h : SrcCompatAevalIffTgtData F D (MvPolynomialCardCondition_2 D) R) :
    ∃ Y : IsSymmSubCondition D, subringInProof_5 F^[1 + 1] Y R ∧ ∀ M, 0 < M → 3 ∣ M → ‖Y.η M D.y₀‖ = 1 := by
  have factorialBound : 65536 ≤ R := s.1
  have l := succHG g R
  obtain ⟨submoduleExpSym, addBound, hMulEqLeMulOfOneLeLeft_3, -, b3Impl, c3Impl, v3⟩ := h R le_rfl 3 1 ⟨by omega, dvd_rfl, by omega⟩ one_pos (by omega)
  have key : ∀ M, ∃ (w r : ℕ) (η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), (M = 3 → w = submoduleExpSym) ∧ (0 < M → 3 ∣ M → submoduleExpSym ∣ w ∧
      w + r ≤ F (max (F R) M) ∧ MvPolynomialCardCondition_2 D M w η ∧ Val F D (max (F R) M) η) := by
    intro M
    have l' : R ≤ max (F R) M := l.trans (le_max_left _ _)
    by_cases e : M = 3
    · subst e
      exact ⟨submoduleExpSym, addBound, hMulEqLeMulOfOneLeLeft_3, fun _ => rfl, fun _ _ => ⟨dvd_rfl, b3Impl.trans (g.mono l'), c3Impl, v3.mono le_rfl l'⟩⟩
    by_cases m : 0 < M ∧ 3 ∣ M
    · obtain ⟨w, r, η, a⟩ := h _ l' M submoduleExpSym ⟨m.1, m.2, le_max_right _ _⟩ c3Impl.1.2.1
        ((Nat.le_add_right _ _).trans (b3Impl.trans (le_max_left _ _)))
      exact ⟨w, r, η, fun u => (e u).elim, fun _ _ => a⟩
    · exact ⟨submoduleExpSym, addBound, hMulEqLeMulOfOneLeLeft_3, fun _ => rfl, fun a b => (m ⟨a, b⟩).elim⟩
  choose w r η k1Impl k2Impl using key
  refine ⟨⟨w, r, η, fun M a b => ⟨(k1Impl 3 rfl).symm ▸ (k2Impl M a b).1, (k2Impl M a b).2.2.1.1⟩⟩, fun B b M m => ?_,
    fun M a b => (k2Impl M a b).2.2.1.2⟩
  have u : max (F R) M ≤ F B := max_le (g.mono b) (m.2.2.trans (succHG g B))
  obtain ⟨-, x, -, z⟩ := k2Impl M m.1 m.2.1
  exact ⟨x.trans (g.mono u), valInProof_25 (j := 1) g (z.mono le_rfl u)⟩

theorem overEqLift (g : submoduleCompletion F) (cn : GaloisActionOnPoints.RCondition) (ch : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition) (al : ModelSpecCondition_3 F) (H : ∀ G, submoduleCompletion G → SubringSubmoduleCompletionCondition G ∧ HeightCanonCondition G) (a : ℕ) (e : 1 + 1 = a)
    (h : a * 99 * 99 * 99 ≤ k) (D : Dt) : ∃ C : D.BaseBaseIsAlgebraicYData, ∀ R M, mvPowerSeries_3 D R → subringInProof M R → matrixInProof_2 C M (F^[k] R) ∧
      ∃ w, w + C.r M ≤ F^[a] R ∧ GaloisActionOnPoints.BsImpl M w (C.θ M) ∧ Val F^[a] D R (C.θ M) := by
  classical
  by_cases ex : ∃ R, mvPowerSeries_3 D R
  swap
  · exact ⟨(cn D).some, fun R _ s => (ex ⟨R, s⟩).elim⟩
  have s := Nat.find_spec ex
  have aevalEqZero : ∀ R, mvPowerSeries_3 D R → Nat.find ex ≤ R := fun R => Nat.find_min' ex
  generalize Nat.find ex = R₀ at s aevalEqZero
  obtain ⟨q, hs⟩ := al D R₀ s
  obtain ⟨Y, smImpl, sc⟩ := subIsSymm g s hs
  rw [e] at smImpl
  have p : 0 < a := by omega
  obtain ⟨K⟩ := ch D
  have cjImpl := (H _ (submoduleCompletion_4 g p)).1 D R₀ (q.mono (fLePow_4 g p) le_rfl) (hs.mono (fLePow_4 g p) le_rfl fun _ _ _ _ u => u) K Y smImpl
  rw [powIdentity_714, powIdentity_714] at cjImpl
  have p' : 0 < a * 99 * 99 := by omega
  obtain ⟨C, c1, c2, c3Impl⟩ := (H _ (submoduleCompletion_4 g p')).2 D R₀ (q.mono (fLePow_4 g p') le_rfl) K Y cjImpl
  rw [powIdentity_714] at c3Impl
  obtain ⟨w, r, η, bs⟩ := Y
  dsimp only at c1 c2 sc
  subst c1
  obtain rfl := eq_of_heq c2
  refine ⟨C, fun R M t m => ?_⟩
  obtain ⟨x, v⟩ := smImpl R (aevalEqZero R t) M m
  obtain ⟨z, o⟩ := c3Impl R (aevalEqZero R t) M m
  have x : w M + C.r M ≤ F^[a] R := x
  have l : F^[a] R ≤ F^[k] R := matrixEqTrace g (by omega) R
  exact ⟨⟨by omega, ⟨w M, by omega, (bs M m.1 m.2.1).2⟩, o, impOfNatLe z (matrixEqTrace g h R), sc M m.1 m.2.1⟩, w M, x, (bs M m.1 m.2.1).2, v⟩

theorem submoduleCompletion_12 (g : submoduleCompletion F) (cn : GaloisActionOnPoints.RCondition) (ch : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition) (al : ModelSpecCondition_3 F) (de : MatrixSubalgebraCondition_2 F) (natDegreeEqQ : MatrixSubringCondition_10 F)
    (H : ∀ G, submoduleCompletion G → SubringValCondition G ∧ BasisAevalIdentityCondition G ∧ SubringValCondition_2 G ∧ SubringSubmoduleCompletionCondition G ∧ HeightCanonCondition G) (a b : ℕ) (e : 1 + 1 = a) (e' : F^[b] = casesZero F) (p : a ≤ b)
    (h : a * 99 * 99 * 99 ≤ k) (h' : b * 99 + (a + 1) ≤ k) : GeneralTypeCardCondition F^[k] := by
  choose C hC using overEqLift g cn ch al (fun G u => (H G u).2.2.2) a e h
  have ld := (H F g).1 de natDegreeEqQ fun D R s => (al D R s).2
  rw [← e'] at ld
  have pb : 0 < b := by omega
  have subInProof_11 := (H _ (submoduleCompletion_4 g pb)).2.2.1 ld (H _ (submoduleCompletion_4 g pb)).2.1
  refine ⟨⟨C⟩, fun D M R s m => (hC D R M s m).1, fun D D' α z M M' R s s' m m' sα sz mp => ?_⟩
  obtain ⟨w, x, bs, v⟩ := (hC D R M s m).2
  obtain ⟨w', x', bs', v'⟩ := (hC D' R M' s' m').2
  have l : R ≤ F^[a + 1] R := matrixEqTrace g (Nat.zero_le _) R
  have t : F^[a] R + F^[a] R ≤ F^[a + 1] R := by rw [Function.iterate_succ_apply']; exact logHeightLeLog g _
  have := subInProof_11 D D' α z M' _ (ofNatLeSubsemiringDep s l) (ofNatLeSubsemiringDep s' l) (subringInProof_92 m' l) (subalgebraInProof_36 sα l) (monotoneIterateOfIdLe sz l) mp M w w' _ _ _ _
    ((al D R s).1.mono (fLePow_4 g pb) l) (subringInProof_92 m l) (by omega) bs bs' (v.mono (xLePow_2 g p) l) (v'.mono (xLePow_2 g p) l)
  rw [powIdentity_714, ← Function.iterate_add_apply] at this
  exact matrixCommuteEq this (matrixEqTrace g h' R)

theorem adjoinEqTop_6 (F : ℕ → ℕ) : ExplicitConstantsFormCondition F := fun g cn ch al de natDegreeEqQ H => by
  rw [powLeAck_3]
  exact submoduleCompletion_12 g cn ch al de natDegreeEqQ H 2 99 rfl rfl (by norm_num) (by norm_num) (by norm_num)

end PureShimuraBounds.CanonicalModels.LeOfAddRightLeOfNatLeTheory
