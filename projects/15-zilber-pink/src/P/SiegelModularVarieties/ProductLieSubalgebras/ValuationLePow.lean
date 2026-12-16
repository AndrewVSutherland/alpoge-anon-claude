import P.SiegelModularVarieties.ProductLieSubalgebras.EvalEqZero
import P.SiegelModularVarieties.ProductLieSubalgebras.CoeffSupportCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd valuationStrictBound)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def LieIntegralBoundCondition_3 (g r : ℕ) (c : ℝ) (N X : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T, MorGtSubmoduleCondition c T → OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T → TotalDegreeCondition 𝔥 N →
  ∃ h : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → matrixSymplecticGroup (g + r) ℤ, (∀ k i j, |h k i j| ≤ X) ∧
    OptimalSubvarieties.integralBound 𝔥 = Submodule.span ℂ (Set.range fun k => OptimalSubvarieties.toC (derivationInProof (h k)))
def LieValuationPrimesCondition_4 (g : ℕ) (c : ℝ) (X Y : ℕ) : Prop := ∀ (𝔥 𝔫 : Lie g) τ, MatrixIsSymmHermiteHermiteData c τ → SiegelModularVarieties.SubSubmoduleCondition 𝔥 τ → valuationPrimes 𝔫 τ → 𝔫 ≤ 𝔥 →
  𝔥 ≤ 𝔫.normalizer → SubmoduleSpanCondition 𝔥.toSubmodule X → ∃ N v, AddSubmonoidFormIsHomogeneousData 𝔫 N v ∧ N ≤ Y ∧ ∀ a b, |v a b| ≤ Y
def SubmoduleSpanCondition_55 (κ : Type) [Fintype κ] (X Y : ℕ) : Prop := ∀ (ι : Type) (A : ι → κ → ℤ), (∀ i k, |A i k| ≤ X) →
  ∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ Y) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}

theorem sumLeCard_3 {κ : Type} [Fintype κ] {f h : κ → ℤ} {X Y : ℕ} (a : ∀ k, |f k| ≤ X) (b : ∀ k, |h k| ≤ Y) :
    |∑ k, f k * h k| ≤ (Fintype.card κ * (X * Y) : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (a k) (b k) (abs_nonneg _) (Int.natCast_nonneg _))).trans_eq (by simp))
theorem yEqZero_12 (addBound_3 : LieSubmoduleCondition) {𝔩 : Lie g} {τ : Pt g} (n : SiegelModularVarieties.SubSubmoduleCondition 𝔩 τ) {y : matrixSymplecticGroup g ℚ} (hy : y ∈ 𝔩) (h : ∀ Y ∈ 𝔩, (y * Y).trace = 0) : y = 0 :=
  injectiveMatrix_2 (K := ℝ) (((addBound_3 g 𝔩 τ n).2.1 (matrixInProof_23 ℝ y) (submoduleMatrixMembership (U := 𝔩.toSubmodule) hy) fun Z hZImpl => (Submodule.span_le
    (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_23 ℝ y)))).2 (by
      rintro _ ⟨A, a, rfl⟩
      change (matrixInProof_23 ℝ y * matrixInProof_23 ℝ A).trace = 0
      rw [← matrixIdentity_79, matrixEqTrace_5, h A a, Rat.cast_zero]) hZImpl).trans matrixEqZero_18.symm)
theorem baseVarSubmodule {𝔩 : Lie (g + r)} {N : ℕ} (s : SubmoduleSpanCondition 𝔩.toSubmodule N) : TotalDegreeCondition 𝔩 N := ⟨1, baseVarInProof_6, s.trans (Submodule.span_mono
  fun A h => And.intro h.1 (h.2.imp fun _ x => And.intro x.1 (x.2.trans (xIdentity_13 A).symm)))⟩
def idealValuationSubring (𝔮 : Lie (g + r)) (h : ∀ A ∈ 𝔮, LowLieCondition A) : Lie g := lieInProof_8 (fun a => ∃ A ∈ 𝔮, coeffMembership A = a) ⟨0, zero_mem _, rfl⟩
  (by rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact ⟨A + B, add_mem a b, rfl⟩)
  (by rintro c _ ⟨A, a, rfl⟩; exact ⟨c • A, 𝔮.smul_mem c a, rfl⟩) (by
    rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
    obtain ⟨_, x⟩ := aevalIff_7.1 (h A a)
    obtain ⟨_, y⟩ := aevalIff_7.1 (h B b)
    exact ⟨A * B - B * A, wMembership a b, by rw [coeffMembershipIdentity_3, coeffMembershipIdentity_4 x y, coeffMembershipIdentity_4 y x]⟩)
theorem frameInProof.aevalIffToSubmodule (F : frameInProof) {𝔮 : Lie (g + r)} {T : Pt (g + r)} (a : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T) : SiegelModularVarieties.IntegralIdentityLogCondition (idealValuationSubring 𝔮 a.2.1) (rankLeMinpoly T) :=
  ⟨a.1.2, by
    rintro _ ⟨A, h, rfl⟩
    obtain ⟨_, x⟩ := aevalIff_7.1 (a.2.1 A h)
    exact (F.coeffMembershipIdentity_6 x).choose_spec.choose_spec.1, (matrixIffSubmoduleMatrix (U := (idealValuationSubring 𝔮 a.2.1).toSubmodule)).1 (submoduleMatrixIff.2 fun l =>
      ⟨_, algebraMapIff_5.1 a.2.2 l, by rw [← F.coeffMembershipEqMatrix a.1]; rfl⟩)⟩
theorem frameInProof.powIdentity_568 (F : frameInProof) {𝒯 : Set (Bool → Pt (g + r))} (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ detEqUniv g r) {b} (hb : ∀ j, b j ∈ detEqUniv g r)
    (cl : b ∈ closure 𝒯) {𝔮 : Lie ((g + g) + (r + r))} (p : ∀ A ∈ 𝔮, LowLieCondition A) (ad : ∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (powIdentity_2 T)) : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (powIdentity_2 b) := by
  have c1 : Continuous (mvPolynomialIdentity_20 : (Bool → matrixSymplecticGroup (g + r) ℂ) → _) :=
    ((continuous_apply false).matrix_fromBlocks continuous_const continuous_const (continuous_apply true)).matrix_reindex _ _
  have co : ContinuousOn (fun (T : Bool → Pt (g + r)) j => grImpl (T j)) {τ | ∀ j, τ j ∈ detEqUniv g r} := continuousOn_pi.2 fun j =>
    F.continuousAtInProof_2.comp (continuous_apply j).continuousOn fun _ h => h j
  refine ⟨(F.fromRowsEq hb).1, p, (F.fromRowsEq hb).2 ▸ (OptimalSubvarieties.integralBound 𝔮).closed_of_finiteDimensional.closure_subset_iff.2 ?_
    (((c1.comp_continuousOn co b hb).mono h).mem_closure_image cl)⟩
  rintro _ ⟨T, hT, rfl⟩
  have := (ad T hT).2.2
  rwa [(F.fromRowsEq (h T hT)).2] at this

theorem subMemIntegralBound_2 (F : frameInProof) (addBound_3 : LieSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) {c : ℝ} {N X X₁ X₃ : ℕ} (h1 : LieIntegralBoundCondition_3 g r c N X) (h2 : LieValuationPrimesCondition_4 g c X X₁)
    (h3 : SubmoduleSpanCondition_55 (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) * (X₁ * X) + X₁ * X) X₃) {a β : Pt (g + r)}
    (ha : a ∈ detEqUniv g r) (matrixInProof_6 : MorGtSubmoduleCondition c β) (ad : OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ a) β) (sz : TotalDegreeCondition (closedBallMembership ⊥ a) N) : ∃ 𝔠 : Lie (g + r), 𝔠 ≤ lieInProof_2 ⊥ a ∧
      closedBallMembership ⊥ a ≤ 𝔠.normalizer ∧ (∀ T, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ a) T → grImpl T - grImpl β ∈ OptimalSubvarieties.integralBound 𝔠) ∧
      SubmoduleSpanCondition 𝔠.toSubmodule (Fintype.card (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) * (X₃ * X)) := by
  obtain ⟨h, hb, e⟩ := h1 _ β matrixInProof_6 ad sz
  have hq : ∀ k, derivationInProof (h k) ∈ closedBallMembership ⊥ a := fun k => aMemU (K := ℂ) (U := (closedBallMembership ⊥ a).toSubmodule)
    (e.ge (Submodule.subset_span ⟨k, rfl⟩))
  have hx : ∀ A ∈ closedBallMembership ⊥ a, ∃ x : _ → ℚ, ∑ k, x k • derivationInProof (h k) = A := fun A hA =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (aMemU (K := ℂ) ((Submodule.span_le (p := submoduleMatrix_6 ℂ _)).2
      (by rintro _ ⟨k, rfl⟩; exact submoduleMatrixMembership (Submodule.subset_span ⟨k, rfl⟩)) (e.le (toCMemIntegralBound_2 hA))))
  have pb := F.aevalIffToSubmodule ad
  obtain ⟨𝔩, le, tiImpl, w, nz⟩ := (dimInProof_2 g _ _).1 (submoduleSubmoduleIdentity pb)
  have hTMembership_2 : ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ a) T → rankLeMinpoly T ∈ SiegelModularVarieties.submoduleSubmodule 𝔩 (rankLeMinpoly β) := fun T k =>
    w ▸ ⟨k.1.2, sub_mem (F.aevalIffToSubmodule k).2.2 pb.2.2⟩
  have am := F.lieInProof_15 ha subInProof_68
  have pm := F.aevalIffToSubmodule am
  have lm : 𝔩 ≤ idealValuationSubring _ am.2.1 := (((dimInProof_2 g 𝔩 _).2 tiImpl).1 _ (hTMembership_2 a (F.lieIffLie ha subInProof_68))).2 _ fun Y hY =>
    yMemSubmodule_5 ((F.l1 g).1 _ ha.2).1 pm.2.2 hY.2 (submoduleMembership_28 (U := 𝔩) (by
      rintro A hA _ ⟨B, b, rfl⟩
      obtain ⟨A, a', rfl⟩ := le hA
      obtain ⟨_, x⟩ := aevalIff_7.1 (ad.2.1 A a')
      obtain ⟨_, y⟩ := aevalIff_7.1 (am.2.1 B b)
      exact ⟨_, (lieIff.1 a').1 B b, by rw [coeffMembershipIdentity_3, coeffMembershipIdentity_4 x y, coeffMembershipIdentity_4 y x]⟩) Y hY.1 _ pm.2.2)
  obtain ⟨n, v, ⟨n0, pj⟩, n1, vb⟩ := h2 _ 𝔩 _ matrixInProof_6.2.1 (submoduleSubmoduleIdentity pb) tiImpl le nz (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, rfl⟩ := hx A hA
    rw [show coeffMembership (∑ k, x k • derivationInProof (h k)) = ∑ k, x k • derivationInProof (coeffMembership (h k)) from map_sum (toFunCoeffMembership ℚ) _ _]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, hq k, rfl⟩, coeffMembership (h k), fun i j => hb k _ _, rfl⟩))
  have colIdentity : ∀ A ∈ closedBallMembership ⊥ a, ∀ B ∈ closedBallMembership ⊥ a, coeffMembership (A * B - B * A) = coeffMembership A * coeffMembership B - coeffMembership B * coeffMembership A := fun A x B y => by
    obtain ⟨_, x⟩ := aevalIff_7.1 (ad.2.1 A x)
    obtain ⟨_, y⟩ := aevalIff_7.1 (ad.2.1 B y)
    rw [coeffMembershipIdentity_3, coeffMembershipIdentity_4 x y, coeffMembershipIdentity_4 y x]
  refine ⟨lieInProof_8 (fun A => A ∈ closedBallMembership ⊥ a ∧ coeffMembership A ∈ 𝔩) ⟨zero_mem _, zero_mem _⟩ (fun _ _ x y => ⟨add_mem x.1 y.1, add_mem x.2 y.2⟩)
    (fun t _ x => ⟨LieSubalgebra.smul_mem _ t x.1, 𝔩.smul_mem t x.2⟩)
    fun A B x y => ⟨wMembership x.1 y.1, colIdentity A x.1 B y.1 ▸ wMembership x.2 y.2⟩, fun A hA => ?_, fun A x => normalizerIffMul_2.2 fun B y =>
      ⟨wMembership x y.1, colIdentity A x B y.1 ▸ normalizerIffMul_2.1 (nz ⟨A, x, rfl⟩) _ y.2⟩, fun T k => algebraMapIff_5.2 fun l =>
      ⟨algebraMapIff_5.1 (sub_mem k.2.2 ad.2.2) l, ?_⟩, fun A hA => ?_⟩
  · obtain ⟨B, b, e⟩ := lm hA.2
    obtain ⟨u, u0, u1, primrecGtUnpair⟩ := F.expGt_5 ha
    have u0 : u ∈ lieInProof_2 ⊥ a := le_sup_left (b := detNeAlgebraMap g ⊥) u0
    have d := sub_mem hA.1 (F.lieLeL ha subInProof_68 b)
    obtain ⟨t, x⟩ := aevalIff_7.1 (ad.2.1 _ d)
    have y : ConeCondition 0 (A - B + t • u) := by simpa using x.add (u1.smul t)
    have z := aMemU (U := (lieInProof_2 ⊥ a).toSubmodule) (lowMembership u0 u1 primrecGtUnpair (by simpa using y.matrixInProof_23 (K := ℂ)) (by
      change matrixInProof_23 ℂ (coeffMembership A - coeffMembership B + t • coeffMembership u) = 0
      rw [e, primrecGtUnpair, sub_self, smul_zero, add_zero, matrixEqZero_18]) (by
      rw [← matrixIdentity_79, ← matrixIdentity_79, ← matrixIdentity_100]
      exact toCMemIntegralBound_2 ((lieIff.1 (add_mem d (LieSubalgebra.smul_mem _ t (F.lieLeL ha subInProof_68 u0)))).1 u u0)))
    simpa using add_mem (sub_mem (show _ ∈ lieInProof_2 ⊥ a from z) (LieSubalgebra.smul_mem _ t u0)) b
  · have := submoduleMatrixIff.1 ((matrixIffSubmoduleMatrix (U := 𝔩.toSubmodule)).2 (hTMembership_2 T k).2) l
    rwa [matrixIdentity_98, ← F.coeffMembershipEqMatrix k.1, ← F.coeffMembershipEqMatrix ad.1] at this
  obtain ⟨x, rfl⟩ := hx A hA.1
  have lin : ∀ (x : _ → ℚ) (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g), ∑ k, ((eNNRealIdentity v (coeffMembership (h k)) - (n : ℤ) • coeffMembership (h k)) p.1 p.2 : ℤ) * x k =
      (∑ k, x k • derivationInProof (eNNRealIdentity v (coeffMembership (h k))) - (n : ℚ) • coeffMembership (∑ k, x k • derivationInProof (h k))) p.1 p.2 := fun x p => by
    rw [show coeffMembership (∑ k, x k • derivationInProof (h k)) = ∑ k, x k • derivationInProof (coeffMembership (h k)) from map_sum (toFunCoeffMembership ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [derivationInProof, Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    push_cast; ring
  have matrixIdentity_5 : ∀ x : _ → ℚ, ∑ k, x k • derivationInProof (eNNRealIdentity v (coeffMembership (h k))) ∈ 𝔩 := fun x => sum_mem fun k _ => 𝔩.smul_mem _ (pj _).1
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_
    (h3 _ (fun (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) k => (eNNRealIdentity v (coeffMembership (h k)) - (n : ℤ) • coeffMembership (h k)) p.1 p.2) (fun p k => ?_) x fun p => ?_)
  · rintro _ ⟨z, z1Impl, z2Impl, rfl⟩
    refine Submodule.subset_span ⟨⟨sum_mem fun k _ => LieSubalgebra.smul_mem _ _ (hq k), ?_⟩, of fun i j => ∑ k, z k * h k i j,
      fun i j => sumLeCard_3 z1Impl fun k => hb k i j, ?_⟩
    · refine (𝔩.toSubmodule.smul_mem_iff (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.2 n0.ne')).1 ?_
      have : ∑ k, (z k : ℚ) • derivationInProof (eNNRealIdentity v (coeffMembership (h k))) - (n : ℚ) • coeffMembership (∑ k, (z k : ℚ) • derivationInProof (h k)) = 0 :=
        Matrix.ext fun i j => (lin _ (i, j)).symm.trans (show _ = (0 : ℚ) by exact_mod_cast z2Impl (i, j))
      exact sub_eq_zero.1 this ▸ matrixIdentity_5 _
    · ext i j
      simp only [Fintype.linearCombination_apply, Matrix.sum_apply, derivationInProof, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul]
      push_cast; rfl
  · rw [Nat.cast_add]
    refine (abs_sub _ _).trans (add_le_add (sumLeCard_3 (fun q => vb _ q) fun q => hb k _ _) ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast n1) (hb k _ _) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [lin, yEqZero_12 addBound_3 tiImpl.1 (sub_mem (matrixIdentity_5 x) (𝔩.smul_mem _ hA.2)) fun Y hY => ?_]
    · rfl
    rw [show coeffMembership (∑ k, x k • derivationInProof (h k)) = ∑ k, x k • derivationInProof (coeffMembership (h k)) from map_sum (toFunCoeffMembership ℚ) _ _, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, ← smul_sub, ← neg_sub, smul_mul_assoc, neg_mul, trace_smul, trace_neg, (pj _).2 Y hY, neg_zero, smul_zero]

theorem submoduleMembership_93 {A : Type} [Ring A] [Algebra ℚ A] {s t : Set A} {V : Submodule ℚ A} (h : ∀ y ∈ s, ∀ u ∈ t, y * u - u * y ∈ V) :
    ∀ y ∈ Submodule.span ℚ s, ∀ u ∈ Submodule.span ℚ t, y * u - u * y ∈ V := fun y hy u hu =>
  (Submodule.span_le (p := V.comap (LinearMap.mulRight ℚ u - LinearMap.mulLeft ℚ u))).2 (fun y hy =>
    (Submodule.span_le (p := V.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y))).2 (h y hy) hu) hy
theorem uLeCard {n : Type} [Fintype n] [DecidableEq n] {S W : Submodule ℚ (Matrix n n ℚ)} {X : ℕ} (hS : SubmoduleSpanCondition S X) (hW : SubmoduleSpanCondition W X) :
    ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      (∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V) ∧
      SubmoduleSpanCondition U ((2 * Fintype.card n * X + 1) ^ Fintype.card n ^ 2 * X) := by
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ : ∃ U : Submodule ℚ (Matrix n n ℚ), W ≤ U ∧ (∀ y ∈ S, ∀ u ∈ U, y * u - u * y ∈ U) ∧
      ∀ V, W ≤ V → (∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V) → U ≤ V :=
    ⟨sInf {V | W ≤ V ∧ ∀ y ∈ S, ∀ u ∈ V, y * u - u * y ∈ V}, le_sInf fun _ h => h.1, fun y hy u hu =>
      Submodule.mem_sInf.2 fun V h => h.2 y hy u (Submodule.mem_sInf.1 hu V h), fun V a b => sInf_le ⟨a, b⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, ∀ j, β j = (2 * Fintype.card n * X + 1) ^ j * X := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℕ → Submodule ℚ (Matrix n n ℚ), ∀ j, Z j = Submodule.span ℚ {A ∈ U | ∃ B : Matrix n n ℤ,
    (∀ i k, |B i k| ≤ β j) ∧ B.map (Int.cast : ℤ → ℚ) = A} := ⟨_, fun _ => rfl⟩
  have mono : Monotone Z := fun i j h => by
    have : β i ≤ β j := by rw [hβ, hβ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)
    rw [hZImpl, hZImpl]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, B, b, e⟩
    exact ⟨a, B, fun p q => (b p q).trans (Int.ofNat_le.2 this), e⟩
  have st : ∀ j, ∀ y ∈ S, ∀ u ∈ Z j, y * u - u * y ∈ Z (j + 1) := fun j y hy u hu => by
    have : Fintype.card n * (X * β j) + Fintype.card n * (β j * X) ≤ β (j + 1) := by
      rw [hβ (j + 1), pow_succ, mul_right_comm, ← hβ]; nlinarith
    rw [hZImpl] at hu ⊢
    refine submoduleMembership_93 ?_ y (hS hy) u hu
    rintro _ ⟨a, A, a', rfl⟩ _ ⟨b, B, b', rfl⟩
    refine Submodule.subset_span ⟨primrecGtUnpair _ a _ b, A * B - B * A, fun p q => (abs_sub _ _).trans ((add_le_add
      (sumLeCard_3 (fun t => a' p t) fun t => b' t q) (sumLeCard_3 (fun t => b' p t) fun t => a' t q)).trans (by exact_mod_cast this)), ?_⟩
    ext p q; simp [Matrix.mul_apply]
  have finsuppStrictBound : W ≤ Z 0 := hW.trans (by
    rw [hZImpl, hβ, pow_zero, one_mul]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b⟩
    exact ⟨u1 a, b⟩)
  obtain ⟨j, j1Impl, j2Impl⟩ : ∃ j ≤ Fintype.card n ^ 2, Z (j + 1) ≤ Z j := by
    by_contra! c
    have : ∀ j ≤ Fintype.card n ^ 2 + 1, j ≤ Module.finrank ℚ (Z j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun h => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mono j.le_succ) (c j (by omega))))
    have := (this _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
    omega
  refine ⟨U, u1, primrecGtUnpair, wittVector, ?_⟩
  rw [SubmoduleSpanCondition, ← hβ, ← hZImpl]
  exact (wittVector (Z j) (finsuppStrictBound.trans (mono j.zero_le)) fun y hy u hu => j2Impl (st j y hy u hu)).trans (mono j1Impl)

def valuationLePow (G X X₃ : ℕ) : ℕ := (2 * Fintype.card (idealMvPowerSeries_2 G) * (2 * (X₃ * X)) + 1) ^ Fintype.card (idealMvPowerSeries_2 G) ^ 2 * (2 * (X₃ * X))
section
variable (F : frameInProof) (addBound_3 : LieSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) {c : ℝ} {Y X X₁ X₃ : ℕ} (red : ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ))
  (h1 : LieIntegralBoundCondition_3 (g + g) (r + r) c Y X) (h2 : LieValuationPrimesCondition_4 (g + g) c X X₁) (h3 : SubmoduleSpanCondition_55 (idealMvPowerSeries_2 ((g + g) + (r + r)) × idealMvPowerSeries_2 ((g + g) + (r + r)))
    (Fintype.card (idealMvPowerSeries_2 (g + g) × idealMvPowerSeries_2 (g + g)) * (X₁ * X) + X₁ * X) X₃)
include F addBound_3 dimInProof_2 h1 h2 h3
theorem powIdentityBound {b : Pt (g + r)} (matrixInProof_6 : MorGtSubmoduleCondition c b) {a : Bool → Pt (g + r)} (ha : ∀ j, a j ∈ detEqUniv g r) (sz : TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) Y)
    (ad : OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 fun _ => b)) {𝔞 : Lie (g + r)} (sumLeMul : OptimalSubvarieties.SubSubmoduleCondition 𝔞 (a true))
    (x1 : grImpl (a true) - grImpl (a false) ∈ OptimalSubvarieties.integralBound 𝔞) : ∃ 𝔫, SubringAlgebraMapCondition (closedBallMembership ⊥ (powIdentity_2 a)) 1 𝔫 ∧ SubmoduleSpanCondition 𝔫.toSubmodule
      (valuationLePow (g + r) X (Fintype.card (idealMvPowerSeries_2 ((g + g) + (r + r)) × idealMvPowerSeries_2 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  have measureInProof_2 := F.fromRowsEq ha
  obtain ⟨𝔠, c1, c2, c3Impl, ofNatCond⟩ := subMemIntegralBound_2 F addBound_3 dimInProof_2 h1 h2 h3 measureInProof_2.1 (((F.hCardBound_3 g r g r).1 b b).2.1 c matrixInProof_6 matrixInProof_6) ad sz
  rw [← mul_assoc] at ofNatCond
  generalize Fintype.card (idealMvPowerSeries_2 ((g + g) + (r + r)) × idealMvPowerSeries_2 ((g + g) + (r + r))) * X₃ = Z at ofNatCond ⊢
  have cf : 𝔠 ≤ ringHomBound 1 𝔞 := c1.trans (sup_le (F.subDepLeU measureInProof_2.1 (measureInProof_2.2 ▸ integralBoundIff_7.2 ⟨integralBoundLeLinearMap ((F.subDepIff sumLeMul.1 sumLeMul.2.1).1 sumLeMul)
    (F.subDep_2 sumLeMul.1).2.2, by rwa [xIdentity_13]⟩)) (botBound _))
  have mulIdentity_5 : ∀ A ∈ 𝔠, ∃ t, ConeCondition t A := fun A h => aevalIff_7.1 ((F.lieInProof_15 measureInProof_2.1 subInProof_68).2.1 A (c1 h))
  have sp : ∀ (φ : matrixSymplecticGroup ((g + g) + (r + r)) ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ) (V : Submodule ℚ _), 𝔠.toSubmodule.map φ ≤ V →
      (∀ B : matrixSymplecticGroup _ ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : matrixSymplecticGroup _ ℤ, (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ derivationInProof B' = φ (derivationInProof B)) →
      𝔠.toSubmodule.map φ ≤ Submodule.span ℚ {A ∈ V | ∃ B : matrixSymplecticGroup _ ℤ, (∀ i j, |B i j| ≤ (2 * (Z * X) : ℕ)) ∧
        B.map (Int.cast : ℤ → ℚ) = A} := fun φ V v h => Submodule.map_le_iff_le_comap.2 (ofNatCond.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, B, y, rfl⟩
    exact Submodule.subset_span ⟨v ⟨_, x, rfl⟩, h B y⟩)))
  have one : ∀ s, ∀ B : matrixSymplecticGroup ((g + g) + (r + r)) ℤ, (∀ i j, |B i j| ≤ (Z * X : ℕ)) → ∃ B' : matrixSymplecticGroup (g + r) ℤ,
      (∀ i j, |B' i j| ≤ (2 * (Z * X) : ℕ)) ∧ derivationInProof B' = msInProof_2 s s (derivationInProof B) := fun s B h =>
    ⟨constantCoeffEqAdd s s B, fun i j => (h _ _).trans (Int.ofNat_le.2 (by omega)), rfl⟩
  obtain ⟨U, u1, primrecGtUnpair, wittVector, u4⟩ := uLeCard (S := 𝔠.toSubmodule.map (msInProof_2 true true) ⊔ 𝔠.toSubmodule.map (msInProof_2 false false))
    (W := 𝔠.toSubmodule.map (msInProof_2 true true - msInProof_2 false false)) (X := 2 * (Z * X))
    (sup_le (sp _ _ le_sup_left (one true)) (sp _ _ le_sup_right (one false))) (sp _ _ le_rfl fun B h =>
      ⟨constantCoeffEqAdd true true B - constantCoeffEqAdd false false B, fun i j => (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by
        push_cast; ring)), by ext i j; exact Int.cast_sub _ _⟩)
  have modularFormEta : ∀ s, ∀ A ∈ 𝔠, constantCoeffEqAdd s s A ∈ 𝔠.toSubmodule.map (msInProof_2 true true) ⊔ 𝔠.toSubmodule.map (msInProof_2 false false) := by
    rintro (_ | _) A h
    exacts [Submodule.mem_sup_right ⟨A, h, rfl⟩, Submodule.mem_sup_left ⟨A, h, rfl⟩]
  have low : ∀ V : Submodule ℚ (matrixSymplecticGroup (g + r) ℚ), (∀ A ∈ 𝔠, constantCoeffEqAdd true true A - constantCoeffEqAdd false false A ∈ V) →
      (∀ s, ∀ A ∈ 𝔠, ∀ u ∈ V, constantCoeffEqAdd s s A * u - u * constantCoeffEqAdd s s A ∈ V) → U ≤ V := fun V p q => wittVector V
    (by rintro _ ⟨A, h, rfl⟩; exact p A h) fun y hy u hu => by
      obtain ⟨_, ⟨A, x, rfl⟩, _, ⟨B, z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_mul, mul_add, add_sub_add_comm]
      exact add_mem (q true A x u hu) (q false B z u hu)
  let 𝔑 : Lie (g + r) := lieInProof_8 (fun x => ∀ u ∈ U, x * u - u * x ∈ U) (by simp)
    (fun x y p q u h => by rw [add_mul, mul_add, add_sub_add_comm]; exact add_mem (p u h) (q u h))
    (fun t x p u h => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact U.smul_mem t (p u h))
    fun x y p q u h => by convert sub_mem (p _ (q u h)) (q _ (p u h)) using 1; noncomm_ring
  have spanToList : ∀ s, ∀ A ∈ 𝔠, constantCoeffEqAdd s s A ∈ 𝔑 := fun s A h => primrecGtUnpair _ (modularFormEta s A h)
  have hToSubmoduleEqLow : U ≤ 𝔑.toSubmodule := low _ (fun A h => sub_mem (spanToList _ A h) (spanToList _ A h)) fun s A h u hu => wMembership (spanToList s A h) hu
  have MatrixSubfieldCondition_3 : U ≤ (evalEqZero_11 𝔞).toSubmodule := low _ (fun A h => ⟨by simpa only [xIdentity_13] using (cf h).2.2.2, by
      obtain ⟨t, x⟩ := mulIdentity_5 A h
      simpa using (x.constantCoeffEqAdd true).intermediateFieldGt (x.constantCoeffEqAdd false)⟩) fun s A h u hu => ⟨normalizerIffMul_2.1 (by
      cases s
      · simpa only [xIdentity_13, sub_sub_cancel] using sub_mem (cf h).2.2.1 (𝔞.le_normalizer (cf h).2.2.2)
      · exact (cf h).2.2.1) u hu.1, ((mulIdentity_5 A h).choose_spec.constantCoeffEqAdd s).colIdentity hu.2⟩
  refine ⟨lieInProof_8 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun t _ => U.smul_mem t) fun x y p q => hToSubmoduleEqLow p y q,
    ⟨fun A h => (MatrixSubfieldCondition_3 h).2, fun T h k => ?_⟩, u4, fun A h => (MatrixSubfieldCondition_3 h).1⟩
  have submoduleInProof_8 := F.fromRowsEq (T := fun _ => b) fun _ => matrixInProof_6.1
  have d : ∀ l : ℂ →ₗ[ℚ] ℚ, ∃ A ∈ 𝔠, ∀ s, constantCoeffEqAdd s s A = (grImpl (T s)).map l - (grImpl b).map l := fun l =>
    ⟨_, algebraMapIff_5.1 (c3Impl _ k) l, fun s => by
      rw [(F.fromRowsEq h).2, submoduleInProof_8.2, subIdentity_76, mulIdentityEq _ (map_zero l), mulIdentityEq _ (map_zero l), subIdentity_42, mulIdentitySubmatrixApplyEq, mulIdentitySubmatrixApplyEq, if_pos rfl, if_pos rfl]⟩
  refine ⟨algebraMapIff_5.2 fun l => normalizerIffMul_2.2 ?_, algebraMapIff_5.2 fun l => ?_⟩
  · obtain ⟨A, x, e⟩ := d l
    have j := normalizerIffMul_2.1 (c2 (algebraMapIff_5.1 ad.2.2 l))
    rw [submoduleInProof_8.2, mulIdentityEq _ (map_zero l)] at j
    generalize (grImpl b).map l = y at e j
    have finValuation : ∀ s, ∀ A, constantCoeffEqAdd s s (mvPolynomialIdentity_20 (fun _ => y) * A - A * mvPolynomialIdentity_20 fun _ => y) = y * constantCoeffEqAdd s s A - constantCoeffEqAdd s s A * y := fun s A => by
      rw [subIdentity_42, mulIdentity_202, mulIdentity_330]
    have : y ∈ 𝔑 := fun u hu => (low (U ⊓ U.comap (LinearMap.mulLeft ℚ y - LinearMap.mulRight ℚ y)) (fun A h =>
      ⟨u1 ⟨A, h, rfl⟩, by
        have : constantCoeffEqAdd true true _ - constantCoeffEqAdd false false _ ∈ U := u1 ⟨_, j A h, rfl⟩
        rw [finValuation, finValuation] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) (fun s A h u hu => ⟨spanToList s A h u hu.1, by
        have := add_mem (spanToList s _ (j A h) u hu.1) (spanToList s A h (y * u - u * y) hu.2)
        rw [finValuation] at this
        change y * _ - _ * y ∈ U
        convert this using 1; noncomm_ring⟩) hu).2
    have z := add_mem (spanToList true A x) this
    rwa [e, sub_add_cancel] at z
  · obtain ⟨A, x, e⟩ := d l
    have : constantCoeffEqAdd true true A - constantCoeffEqAdd false false A ∈ U := u1 ⟨A, x, rfl⟩
    rwa [e, e, sub_sub_sub_cancel_right, ← subIdentity_76, ← xIdentity_13 (grImpl (T false))] at this
include red
theorem powIdentityBound_2 {κ : submoduleAddSubmonoid (g + r)} (hκ : baseVarInProof κ) {b : Pt (g + r)} (hb : b ∈ detEqUniv g r) {a : Bool → Pt (g + r)}
    (ha : ∀ j, a j ∈ detEqUniv g r) (sz : TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) Y) (ad : OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 fun j => cond j (arithmeticActionImpl κ.1 b) b))
    {𝔞 : Lie (g + r)} (sumLeMul : OptimalSubvarieties.SubSubmoduleCondition 𝔞 (a true)) (x1 : grImpl (a true) - castMatrixMatrix ℂ κ (grImpl (a false)) ∈ OptimalSubvarieties.integralBound 𝔞) :
    ∃ 𝔫, SubringAlgebraMapCondition (closedBallMembership ⊥ (powIdentity_2 a)) κ 𝔫 ∧ TotalDegreeCondition 𝔫
      (valuationLePow (g + r) X (Fintype.card (idealMvPowerSeries_2 ((g + g) + (r + r)) × idealMvPowerSeries_2 ((g + g) + (r + r))) * X₃)) ∧ 𝔫 ≤ 𝔞 := by
  obtain ⟨γ, hγ, matrixInProof_6⟩ := (F.maxLeMaxRightMap g r).2.2.2.2.2.2 c red _ (F.arithmeticActionIdentity_24 hb hκ).1
  have hβ : ∀ j : Bool, baseVarInProof (cond j γ (γ * κ)) := by rintro (_ | _); exacts [baseVarInProof_5 hγ hκ, hγ]
  obtain ⟨δ, d1, -, -, mulLePow⟩ := F.symDistinct hβ
  have q := F.derivationArithmeticAction (𝔲 := ⊥) (F.fromRowsEq ha).1 d1
  have logBound_4 := F.algebraicIndependentEqZero d1 q
  rw [mulLePow a ha] at logBound_4
  obtain ⟨hHaSingleIdentity, caImpl⟩ := existsDerivation γ 𝔞
  have differentiableOnGtEval : ∀ T : Bool → Pt (g + r), (∀ j, T j ∈ detEqUniv g r) → grImpl (arithmeticActionImpl γ.1 (T true)) - grImpl (arithmeticActionImpl (γ * κ).1 (T false)) =
      castMatrixMatrix ℂ γ (grImpl (T true) - castMatrixMatrix ℂ κ (grImpl (T false))) := fun T h => by
    rw [(F.arithmeticActionIdentity_24 (h true) hγ).2, (F.arithmeticActionIdentity_24 (h false) (baseVarInProof_5 hγ hκ)).2, subIdentity_25, ← mulIdentity_111]
  obtain ⟨hAckBound_7, ⟨p0, algebraMapIffMul⟩, s, le⟩ := powIdentityBound F addBound_3 dimInProof_2 h1 h2 h3 matrixInProof_6 (a := valuationStrictBound (fun j => cond j γ (γ * κ)) a)
    (fun j => (F.arithmeticActionIdentity_24 (ha j) (hβ j)).1) (logBound_4.1 Y sz) (by
      have := (logBound_4.2 _).2 ad
      rw [mulLePow _ (by rintro (_ | _); exacts [hb, (F.arithmeticActionIdentity_24 hb hκ).1])] at this
      convert this using 2
      ext1 j
      cases j
      exacts [(F.arithmeticActionIdentity_54 hb hγ hκ).symm, rfl]) (((F.algebraicIndependentEqZero hγ caImpl).2 _).1 sumLeMul) (by
      have := (integralBoundIff_5 caImpl _).1 x1
      rw [← differentiableOnGtEval a ha] at this
      exact this)
  obtain ⟨𝔫, cn⟩ := existsDerivation γ⁻¹ hAckBound_7
  have hContinuousIdIdentity := ofRealIdentity_8 (starEqAeval cn) (inv_inv γ).symm
  refine ⟨𝔫, ⟨fun A h => ?_, fun T h k => ?_⟩, (F.algebraicIndependentEqZero (baseVarInProof_3 hγ) cn).1 _ (baseVarSubmodule s),
    fun A h => (iffDerivationCastMatrix caImpl A).2 (le ((iffDerivationCastMatrix hContinuousIdIdentity A).1 h))⟩
  · have := (p0 _ ((iffDerivationCastMatrix hContinuousIdIdentity A).1 h)).AdImpl (baseVarInProof_3 hγ)
    rwa [← mulIdentity_111, inv_mul_cancel, xIdentity_13] at this
  have m' := fun j => (F.arithmeticActionIdentity_24 (h j) (hβ j)).1
  obtain ⟨y1Impl, y2⟩ := algebraMapIffMul (valuationStrictBound (fun j => cond j γ (γ * κ)) T) m' (by rw [← mulLePow T h]; exact (logBound_4.2 _).2 k)
  rw [xIdentity_13] at y2
  refine ⟨?_, (integralBoundIff_5 hContinuousIdIdentity _).2 (by rw [← differentiableOnGtEval T h]; exact y2)⟩
  have := ((F.algebraicIndependentEqZero (baseVarInProof_3 hγ) cn).2 _).1 ((F.subDepIff (m' true) fun A h => aevalIff_7.2 ⟨0, p0 A h⟩).2 (F.subDepLeU (m' true) y1Impl))
  replace this : OptimalSubvarieties.SubSubmoduleCondition 𝔫 (T true) := F.arithmeticActionEqX (h true) hγ ▸ this
  exact integralBoundLeLinearMap ((F.subDepIff this.1 this.2.1).1 this) (F.subDep_2 this.1).2.2
theorem cardArithmeticAction (M : ℕ) (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (𝔲 : Sub r) b (κ : submoduleAddSubmonoid (g + r)) (N : ℕ) t
    (D : MemBaseVarCoeffMembershipData ρ π 𝒯) (u : IsSymmSubCondition 𝔲) (hκ : baseVarInProof κ) (hb : b ∈ detEqUniv g r) (cl : (fun j => cond j (arithmeticActionImpl κ.1 b) b) ∈ closure 𝒯) a
    (ha : a ∈ 𝒯) (s1 : TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) N) (s2 : TotalDegreeCondition (closedBallMembership ⊥ (powIdentity_2 a)) Y) (ad : ∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 T)) s (hs : s ∈ 𝒯)
    (cjImpl : ∀ γ, SiegelModularVarieties.numberFieldHeight (derivationInProof (ρ true γ * κ * (ρ false γ)⁻¹).1) (closedBallMembership 𝔲 (s false)) (closedBallMembership 𝔲 (s true))) (α : Bool → submoduleAddSubmonoid (g + r))
    (hα : ∀ j, baseVarInProof (α j)) (st : (α true)⁻¹ * κ * α false ∈ subgroupInProof_5 g r M) : PostCarrier (M := M) 𝔲 N
      (valuationLePow (g + r) X (Fintype.card (idealMvPowerSeries_2 ((g + g) + (r + r)) × idealMvPowerSeries_2 ((g + g) + (r + r))) * X₃))
      (arithmeticActionImpl (α false)⁻¹.1 (s false)) (arithmeticActionImpl (α true)⁻¹.1 (s true)) (.inl t) := by
  have m := D.mem s hs
  have le : lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)) ≤ closedBallMembership 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, xIdentity_13] at this
  have x1 := subMemIntegralBound F D u hκ hb cl hs cjImpl ha
  have sumLeMul := existsTop_2 F D u hs a ha
  generalize lieInProof_12 (ρ true) (closedBallMembership 𝔲 (s true)) = 𝔞 at le x1 sumLeMul
  have zilberPinkConjectureEqToL : ∀ T : Bool → Pt (g + r), (∀ j, T j ∈ detEqUniv g r) → OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (powIdentity_2 a)) (powIdentity_2 T) →
      grImpl (T true) ∈ OptimalSubvarieties.integralBound 𝔞.normalizer ∧ grImpl (T true) - castMatrixMatrix ℂ κ (grImpl (T false)) ∈ OptimalSubvarieties.integralBound 𝔞 := fun T h k => by
    have := F.mvPolynomialEqAdjoin (F.fromRowsEq (D.mem a ha)).1 k (𝔣 := ringHomBound κ 𝔞) (by
      rw [(F.fromRowsEq (D.mem a ha)).2]
      exact integralBoundIff_7.2 ⟨integralBoundLeLinearMap ((F.subDepIff sumLeMul.1 sumLeMul.2.1).1 sumLeMul) (F.subDep_2 sumLeMul.1).2.2, x1⟩)
    rw [(F.fromRowsEq h).2] at this
    exact integralBoundIff_7.1 this
  obtain ⟨cardInProof_149, ⟨p0, algebraMapIffMul⟩, sz, na'⟩ := powIdentityBound_2 F addBound_3 dimInProof_2 red h1 h2 h3 hκ hb (D.mem a ha) s2 (F.powIdentity_568 D.mem
    (by rintro (_ | _); exacts [hb, (F.arithmeticActionIdentity_24 hb hκ).1]) cl (ad a ha).2.1 ad) sumLeMul x1
  have hα' := fun j => baseVarInProof_3 (hα j)
  refine ⟨F.lieTCondition_2 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.submoduleSubmoduleInclusion_3 (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have k1Impl := (zilberPinkConjectureEqToL (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have k2Impl := (integralBoundIff_5 ((F.modelInProof_3 g r _ (F.natDegreeEqEval hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (integralBoundLeLinearMap le (sub_mem k1Impl (zilberPinkConjectureEqToL s m (ad s hs)).2))
      (integralBoundLeLinearMap ((le_sup_right : detNeAlgebraMap g 𝔲 ≤ lieInProof_2 𝔲 _).trans (F.lieLeL (m true) u)) k2Impl) using 1
    simp only [subIdentity_25, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := existsDerivation (α true)⁻¹ cardInProof_149
    have n1 : OptimalSubvarieties.SubSubmoduleCondition cardInProof_149 (s true) := (F.subDepIff (m true) fun A h => aevalIff_7.2 ⟨0, p0 A h⟩).2
      (F.subDepLeU (m true) (algebraMapIffMul s m (ad s hs)).1)
    have mk := F.arithmeticActionIdentity_24 (m false) hκ
    refine ⟨𝔫, ((F.algebraicIndependentEqZero (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.algebraicIndependentEqZero (hα' true) c).1 _ sz, fun T hT => ?_,
      _, inv_mem st, _, (F.mulVecLinEqSubmoduleSubmodule (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((iffDerivationCastMatrix (starEqAeval c) A).1 hA)).AdImpl (hα' true)
      rw [xIdentity_20] at this
      rw [lowIffInl.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.surjectiveMvPolynomial (hα' true) hT.1
      exact (F.mulVecLinEqSubmoduleSubmodule (hα' true) (F.derivationLie (m true) (hα' true)) (m true) h).1 (F.submoduleSubmoduleInclusion_3 (m true) u
        ⟨h, integralBoundLeLinearMap (na'.trans le) ((F.mulVecLinEqSubmoduleSubmodule (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (algebraMapIffMul s m (ad s hs)).2
    · rw [← F.arithmeticActionIdentity_54 (m false) (hα' true) hκ, ← F.arithmeticActionIdentity_54 (m false)
        (baseVarInProof_3 (baseVarInProof_5 (baseVarInProof_5 (hα' true) hκ) (hα false))) (baseVarInProof_5 (hα' true) hκ)]
      exact congrArg (fun x : submoduleAddSubmonoid (g + r) => arithmeticActionImpl x.1 (s false)) (by group)
end
end OptimalSubvarieties.ThetaGaloisOrbits.G
