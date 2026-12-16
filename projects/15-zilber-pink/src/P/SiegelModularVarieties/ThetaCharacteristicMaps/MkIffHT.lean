import P.SiegelModularVarieties.ThetaCharacteristicMaps.LieMulNonsingInv
import P.MumfordTateHeights.EffectiveLieBounds.ExtNatAdd
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem liftKaehlerDifferentialMemIdeal {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, LowLieCondition A) {w : matrixSymplecticGroup (g + r) ℚ} (hw : w ∈ 𝔥) (w1Impl : ConeCondition (-1) w)
    (w2Impl : coeffMembership w = 0) {y : matrixSymplecticGroup (g + r) ℂ} (y1Impl : ConeCondition 0 y) (y2 : coeffMembership y ∈ submoduleMatrix_6 ℂ (𝔥.toSubmodule.map (toFunCoeffMembership ℚ)))
    (k : y * matrixInProof_23 ℂ w - matrixInProof_23 ℂ w * y ∈ OptimalSubvarieties.integralBound 𝔥) : y ∈ OptimalSubvarieties.integralBound 𝔥 := by
  obtain ⟨A', a1, a2⟩ : _ ∈ (OptimalSubvarieties.integralBound 𝔥).map (toFunCoeffMembership ℂ) :=
    vMembership_3 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, toCMemIntegralBound_2 hB, rfl⟩) _ y2
  obtain ⟨e, he⟩ := existsConeCondition hp a1
  have a3 := add_mem a1 (Submodule.smul_mem _ e (toCMemIntegralBound_2 hw))
  have := lowMembership hw w1Impl w2Impl (y := y - (A' + e • matrixInProof_23 ℂ w)) (by simpa using y1Impl.intermediateFieldGt (he.add ((w1Impl.matrixInProof_23 (K := ℂ)).smul e)))
    (by rw [coeffMembershipIdentity_3, coeffMembershipIdentity_11, coeffMembershipIdentity_10, show coeffMembership A' = coeffMembership y from a2, show coeffMembership (matrixInProof_23 ℂ w) = matrixInProof_23 ℂ (coeffMembership w) from rfl, w2Impl,
      matrixEqZero_18, smul_zero, add_zero, sub_self]) (by
      convert sub_mem k (valueEqZero_49 (fun _ a _ b => wMembership a b) _ a3 _ (toCMemIntegralBound_2 hw)) using 1
      generalize A' + e • matrixInProof_23 ℂ w = B
      noncomm_ring)
  simpa using add_mem this a3
def frameInProof.subringSubalgebra_2 (F : frameInProof) (g r : ℕ) : matrixSymplecticGroup g ℚ × OptimalSubvarieties.subringInProof_9 g r ℚ × subalgebraInProof_3 r ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ :=
  ⟨⟨fun p => analyticAtIdentity 0 p.1 p.2.1 p.2.2, fun p q => by simpa using (F.addIdentity_129 1 p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm⟩,
    fun t p => by
      have z0 : analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 = 0 := by simpa using (F.addIdentity_129 (-1) 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 0 0).symm
      simpa [z0] using (F.addIdentity_129 t 0 p.1 0 p.2.1 0 p.2.2).symm⟩
theorem frameInProof.mk_iff (F : frameInProof) {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} {L} (triImpl : ConstVarSaturationData 𝔨 B L) (A) :
    A ∈ OptimalSubvarieties.mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity 0 a v S :=
  (((F.m1 g r).2.2.2 false _ _ _ triImpl).1 A).trans ⟨fun ⟨_, h, k⟩ => h rfl ▸ k, fun k => ⟨0, fun _ => rfl, k⟩⟩

theorem comapInProof_3 (F : frameInProof) (logLeMul : ModelSequenceOfBlowupsCondition) : EffectiveLieBounds.SubmoduleSpanCondition_37 := fun g r T 𝔨 B L triImpl inlEqMvPolynomial hL hB hw T' hT' => by
  have h := inlEqMvPolynomial.1
  have pm := (F.subDep_2 h).2.1
  obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl, v, e⟩ := F.matrixMembership_18 h
  have minAnalyticAt : ∀ A ∈ OptimalSubvarieties.mk false 𝔨 B L, A * w - w * A ∈ OptimalSubvarieties.mk false 𝔨 B L := fun A hA => by
    simpa using neg_mem (normalizerIffMul_2.1 ((F.subDepIff h inlEqMvPolynomial.2.1).1 inlEqMvPolynomial finsuppStrictBound) A hA)
  let K := (OptimalSubvarieties.subDep T).toSubmodule.comap (F.subringSubalgebra_2 g r)
  have k1Impl : ∀ b ∈ B, ∃ S, (0, b, S) ∈ K := fun b hb => by
    let D : Lie (g + r) := lieInProof_8 (fun A => A ∈ evalIffAeval g r ∧ ∃ m ∈ OptimalSubvarieties.subDep T, A - m ∈ detNeAlgebraMap g (subInProof_28 r))
      ⟨zero_mem _, 0, zero_mem _, by simp⟩
      (fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨add_mem a a', _, add_mem b b', add_sub_add_comm _ _ m m' ▸ add_mem c c'⟩)
      (fun t _ ⟨a, m, b, c⟩ => ⟨LieSubalgebra.smul_mem _ t a, _, LieSubalgebra.smul_mem _ t b,
        smul_sub t _ m ▸ LieSubalgebra.smul_mem _ t c⟩)
      fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨wMembership a a', _, wMembership b b', by
        convert sub_mem (F.mulMembership_47 (aevalIff_7.2 a) c') (F.mulMembership_47 (pm m' b') c) using 1
        noncomm_ring⟩
    have : lieInProof_2 (subInProof_28 r) T ≤ D := sup_le (fun A hA => ⟨aevalIff_7.1 (pm A hA), A, hA, by simp⟩) fun A hA =>
      ⟨aevalIff_7.1 ((F.lieInProof_15 h submoduleSpanInduction_2).2.1 A ((le_sup_right : detNeAlgebraMap g _ ≤ lieInProof_2 _ T) hA)), 0, zero_mem _, by simpa using hA⟩
    obtain ⟨-, m, m1, prodEqMul⟩ := this (hB b hb)
    obtain ⟨S, -, maxLeMaxRightMap⟩ := ((F.m1 g r).2.2.1 _ _).1 prodEqMul
    refine ⟨-S, ?_⟩
    rw [show ((0, b, -S) : matrixSymplecticGroup g ℚ × OptimalSubvarieties.subringInProof_9 g r ℚ × subalgebraInProof_3 r ℚ) = (0, b, 0) - (0, 0, S) by simp, Submodule.mem_comap, map_sub]
    change analyticAtIdentity 0 0 b 0 - analyticAtIdentity 0 0 0 S ∈ _
    rwa [← maxLeMaxRightMap, sub_sub_cancel]
  have k2Impl : ∀ S ∈ L, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      obtain ⟨S, s⟩ := k1Impl b hb
      obtain ⟨S', s'⟩ := k1Impl b' hb'
      have : analyticAtIdentity 0 0 b S * analyticAtIdentity 0 0 b' S' - analyticAtIdentity 0 0 b' S' * analyticAtIdentity 0 0 b S ∈ OptimalSubvarieties.subDep T := wMembership s s'
      rw [F.mulEqAdd_4 _ _ _ _ _ _ filterUpwardsEventuallyGeAtTopGt filterUpwardsEventuallyGeAtTopGt] at this
      change analyticAtIdentity 0 0 0 (bkImpl b b') ∈ OptimalSubvarieties.subDep T
      simpa using this) (hL hS)
  have k3 : ∀ b ∈ B, (0, b, 0) ∈ K := fun b hb => by
    obtain ⟨S, s⟩ := k1Impl b hb
    have s2 : (0, b, bkImpl b v + (2 : ℚ) • S) ∈ K := (congrArg (· ∈ OptimalSubvarieties.subDep T) (e b S)).mp (wMembership s finsuppStrictBound)
    obtain ⟨_, -, _, -, S', s3Impl, s4Impl⟩ := (F.mk_iff triImpl _).1 (minAnalyticAt _ ((F.mk_iff triImpl _).2
      ⟨0, zero_mem _, b, hb, 0, zero_mem _, rfl⟩))
    rw [e] at s4Impl
    convert add_mem (sub_mem (add_mem s s) s2) (k2Impl _ s3Impl) using 1
    rw [← (F.bIdentity_2 s4Impl).2.2]; simp [two_smul]
  have x2Impl : coeffMembership (grImpl T' - grImpl T) = matrixInProof_12 (ofRealIdentity (rankLeMinpoly T') - ofRealIdentity (rankLeMinpoly T)) := by rw [coeffMembershipIdentity_3, matrixIdentity_98, F.coeffMembershipEqMatrix h, F.coeffMembershipEqMatrix hT'.1]
  refine ⟨hT'.1, liftKaehlerDifferentialMemIdeal pm finsuppStrictBound w1Impl w2Impl (by simpa using (F.coneCondition hT'.1).intermediateFieldGt (F.coneCondition h)) ?_
    (vMembership_3 (U := (OptimalSubvarieties.mk false 𝔨 B L).toSubmodule) (LinearMap.mulRight ℂ (matrixInProof_23 ℂ w) - LinearMap.mulLeft ℂ (matrixInProof_23 ℂ w)) _
      (fun A hA => ?_) _ hT'.2)⟩
  · let I : Lie g := lieInProof_8 (· ∈ (OptimalSubvarieties.subDep T).toSubmodule.map (toFunCoeffMembership ℚ)) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (by
        rintro _ _ ⟨A, a, rfl⟩ ⟨A', a', rfl⟩
        obtain ⟨_, p⟩ := aevalIff_7.1 (pm A a)
        obtain ⟨_, p'⟩ := aevalIff_7.1 (pm A' a')
        exact ⟨_, wMembership a a', (coeffMembershipIdentity_3 _ _).trans (by rw [coeffMembershipIdentity_4 p p', coeffMembershipIdentity_4 p' p]; rfl)⟩)
    have : SiegelModularVarieties.subDep (rankLeMinpoly T) ≤ I := ((logLeMul g).2.2.2.2 _ h.2).2 I ((matrixIffSubmoduleMatrix (U := I.toSubmodule)).1
      (F.coeffMembershipEqMatrix h ▸ submoduleMatrixIff.2 fun l => ⟨_, algebraMapIff_5.1 (F.subDep_2 h).2.2 l, rfl⟩))
    rw [x2Impl]
    refine (matrixIffSubmoduleMatrix (U := I.toSubmodule)).2 (submoduleBound this (hw ⟨hT'.1.2, xMemSubmodule_4 (integralBoundLeLinearMap (lieInProof_138 := lieInProof_7 r 𝔨) (fun A hA =>
      ⟨aevalIff_7.1 (inlEqMvPolynomial.2.1 A hA), ?_⟩) hT'.2) x2Impl⟩).2)
    obtain ⟨a, ha, _, -, _, -, rfl⟩ := (F.mk_iff triImpl _).1 hA
    rwa [F.coeffMembershipEqB]
  · change matrixInProof_23 ℂ A * matrixInProof_23 ℂ w - matrixInProof_23 ℂ w * matrixInProof_23 ℂ A ∈ _
    rw [← matrixIdentity_79, ← matrixIdentity_79, ← matrixIdentity_100]
    obtain ⟨_, p⟩ := aevalIff_7.1 (inlEqMvPolynomial.2.1 A hA)
    obtain ⟨a, -, b, hb, S, hS, s⟩ := (F.mk_iff triImpl _).1 (minAnalyticAt A hA)
    have := congrArg coeffMembership s
    rw [F.coeffMembershipEqB, coeffMembershipIdentity_3, coeffMembershipIdentity_4 p w1Impl, coeffMembershipIdentity_4 w1Impl p, w2Impl, mul_zero, zero_mul, sub_self] at this
    rw [s, ← this]
    have k := add_mem (k3 b hb) (k2Impl S hS)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at k
    exact toCMemIntegralBound_2 k

def SubmoduleSubmoduleLieCondition_4 (𝔲 : Sub r) (𝔫 : Lie (g + r)) (T : Pt (g + r)) : Prop := OptimalSubvarieties.SubSubmoduleCondition 𝔫 T ∧ OptimalSubvarieties.submoduleSubmodule 𝔫 T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T ∧
  ¬ OptimalSubvarieties.submoduleSubmodule 𝔫 T ⊆ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T
theorem frameInProof.imageMono (F : frameInProof) {𝔲 : Sub r} {α : matrixSymplecticGroup (g + r) ℚ} (p : mapMatrixIdentity_2 α) {𝔫 hAckBound_7 : Lie (g + r)} (c : SiegelModularVarieties.numberFieldHeight α 𝔫 hAckBound_7) {T}
    (h : SubmoduleSubmoduleLieCondition_4 𝔲 𝔫 T) : SubmoduleSubmoduleLieCondition_4 𝔲 hAckBound_7 (castToBlocks α T) := by
  obtain ⟨a1, a2, a3, a4Impl⟩ := F.modelInProof_3 g r α p
  have m := h.1.1
  refine ⟨((a4Impl _ _ c).2.2 T m).1 h.1, ?_, fun k => h.2.2 fun x hx => ?_⟩
  · rw [← ((a4Impl _ _ c).2.2 T m).2.2.1, ← ((a4Impl _ _ (a3 𝔲 T m)).2.2 T m).2.2.1]; exact Set.image_mono h.2.1
  · rw [← ((a4Impl _ _ c).2.2 T m).2.2.1, ← ((a4Impl _ _ (a2 𝔲)).2.2 T m).2.2.1] at k
    obtain ⟨y, hy, e⟩ := k ⟨x, hx, rfl⟩
    have i : ∀ z ∈ detEqUniv g r, castToBlocks α⁻¹ (castToBlocks α z) = z := fun z hz => by
      rw [← ((F.modelInProof g r z hz).2.2.2 α p).2.2 _ a1, nonsing_inv_mul _ (SymplecticGroup.symplectic_det p.1),
        ((F.l2Impl _).2.2.1 z).1]
    rwa [← i x hx.1, ← e, i y hy.1]
theorem existsLieMulAdd {G : ℕ} {α : matrixSymplecticGroup G ℚ} (d : IsUnit α.det) (a : Lie G) : ∃ b, SiegelModularVarieties.numberFieldHeight α a b :=
  ⟨lieInProof_8 (fun A => α⁻¹ * A * α ∈ a) (by simp) (fun _ _ h k => by simpa [mul_add, add_mul] using add_mem h k)
    (fun c _ h => by simpa using a.smul_mem c h) fun x y h k => by
      convert wMembership h k using 1
      linear_combination (norm := noncomm_ring) α⁻¹ * y * mul_nonsing_inv _ d * x * α - α⁻¹ * x * mul_nonsing_inv _ d * y * α,
    fun A => by
      change _ ↔ α⁻¹ * (α * A * α⁻¹) * α ∈ a
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ d, one_mul, mul_assoc, nonsing_inv_mul _ d, mul_one]⟩
section
variable {m n k : Type} {P a b : ℕ}
def IBImpl (K : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ K) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem IBImpl.up {A : Matrix m n ℚ} (h : IBImpl a A) (k : a ≤ b) : IBImpl b A :=
  h.imp fun _ x => ⟨fun i j => (x.1 i j).trans (by exact_mod_cast k), x.2⟩
theorem IBImpl.mul [Fintype n] {A : Matrix m n ℚ} {B : Matrix n k ℚ} (hn : Fintype.card n ≤ P) (h : IBImpl (P ^ a) A)
    (k : IBImpl (P ^ b) B) : IBImpl (P ^ (a + b + 1)) (A * B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, b1Impl, rfl⟩ := k
  refine ⟨A * B, valuationLePow_6.1 (xLePow (cardInProof_3 (valuationLePow_6.2 a1) (valuationLePow_6.2 b1Impl)) ?_), Matrix.map_mul (f := Int.castRingHom ℚ)⟩
  rw [pow_succ', pow_add]; exact_mod_cast Nat.mul_le_mul_right _ hn
theorem IBImpl.intermediateFieldGt {A B : Matrix m n ℚ} (hP : 2 ≤ P) (h : IBImpl (P ^ a) A) (k : IBImpl (P ^ a) B) : IBImpl (P ^ (a + 1)) (A - B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, b1Impl, rfl⟩ := k
  refine ⟨A - B, valuationLePow_6.1 (xLePow (normSubLeAddLeAdd (valuationLePow_6.2 a1) (valuationLePow_6.2 b1Impl)) ?_), by ext; simp⟩
  rw [pow_succ', ← two_mul]; exact_mod_cast Nat.mul_le_mul_right _ hP
theorem IBImpl.existsCharZeroIsAlgClosed {A : Matrix m n ℚ} (h : IBImpl a A) : IBImpl a (-A) := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨-A, by simpa using a1, by ext; simp⟩
theorem IBImpl.algebraicIndependentEqZero {A : Matrix m n ℚ} (h : IBImpl a A) : IBImpl a Aᵀ := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨Aᵀ, fun i j => a1 j i, rfl⟩
theorem IBImpl.smul {A : Matrix m n ℚ} {c : ℕ} (hc : c ≤ P) (h : IBImpl (P ^ a) A) : IBImpl (P ^ (a + 1)) ((c : ℚ) • A) := by
  obtain ⟨A, a1, rfl⟩ := h
  refine ⟨(c : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (a1 i j) (abs_nonneg _) (by positivity)
theorem matrixInProof_295 : IBImpl a (0 : Matrix m n ℚ) := ⟨0, by simp, Matrix.map_zero _ Int.cast_zero⟩
theorem matrixOneApply : IBImpl (P ^ 0) (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp, by
  ext (i | i) (j | j) <;> simp [J, one_apply]⟩
theorem IBImpl.bkImpl {p q : OptimalSubvarieties.subringInProof_9 g r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (idealMvPowerSeries_2 g) ≤ P) (h : IBImpl (P ^ a) p) (k : IBImpl (P ^ a) q) :
    IBImpl (P ^ (a + 0 + 1 + a + 1 + 1)) (bkImpl p q) := ((k.algebraicIndependentEqZero.mul hn matrixOneApply).mul hn h).intermediateFieldGt hP ((h.algebraicIndependentEqZero.mul hn matrixOneApply).mul hn k)
theorem IBImpl.analyticAtIdentity {x : matrixSymplecticGroup g ℚ} {v : OptimalSubvarieties.subringInProof_9 g r ℚ} {S : subalgebraInProof_3 r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (idealMvPowerSeries_2 g) ≤ P) (h1 : IBImpl (P ^ a) x)
    (h2 : IBImpl (P ^ a) v) (h3 : IBImpl (P ^ a) S) : IBImpl (P ^ (a + 0 + 1)) (analyticAtIdentity 0 x v S) := by
  have u : P ^ a ≤ P ^ (a + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, z1Impl, z2Impl⟩ := (h2.algebraicIndependentEqZero.mul hn matrixOneApply).existsCharZeroIsAlgClosed
  obtain ⟨x, x1, rfl⟩ := h1.up u
  obtain ⟨S, s1, rfl⟩ := h3.up u
  obtain ⟨V, v1, v2⟩ := h2.up u
  rw [OptimalSubvarieties.analyticAtIdentity, ← z2Impl, ← v2]
  generalize P ^ (a + 0 + 1) = K at *
  refine ⟨reindex (e3Impl g r) (e3Impl g r) (fromBlocks x (fromCols 0 V) (fromRows Z 0) (fromBlocks 0 S 0 0)), fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
    obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [x1, s1, v1, z1Impl]
  · ext i j
    obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
    obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [detEqFromCols]
end

end OptimalSubvarieties.ThetaGaloisOrbits.G
