import P.MumfordTateHeights.SymplecticBlockEmbeddings.IdealEqFinrank
import P.MumfordTateHeights.SymplecticBlockEmbeddings.ToBlocksOrthogonal
import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction (intermediateFieldInProof_2 L SSImpl subalgebraInProof_6 onePoint_2 MatrixDetCondition MvPolynomialIdealCondition OfFunCondition_2 M3Impl zeroLocusGt fderivEqZero matrixInProof_8 idealMvPolynomial addSubgroupInProof_5 subalgebraIffIdeal idealIff_2 subgroupGtArithmeticAction iffPosOfDvdOfPosCastNeZero subringInProof_5 Bd matrixInProof_154 matrixInProof_157 jTransposeJSquared)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)} {u : ℕ → matrixSymplecticGroup (g + r) ℤ}

def subalgebraInProof_7 {G : ℕ} (P : ℕ → matrixSymplecticGroup G ℂ) (U U' : Set (matrixSymplecticGroup G ℚ)) : Prop := ∀ A ∈ U, ∃ A' : ℕ → matrixSymplecticGroup G ℚ, (∀ K, A' K ∈ U') ∧
  (Bd fun K => idealEqFinrank (A' K)) ∧ subringInProof_5 fun K => P K * idealEqFinrank A - idealEqFinrank (A' K) * P K
theorem singleIdentity_4 {G : ℕ} : idealEqFinrank (1 : matrixSymplecticGroup G ℚ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem torZModMapMul {G : ℕ} {u w : ℕ → matrixSymplecticGroup G ℤ} (zModIdentity : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N'))
    (hw : ∀ N, 0 < N → CoreCondition N (w N * u N) 1) {U U' : Set (matrixSymplecticGroup G ℚ)} (h : subalgebraInProof_7 (fun K => matrixInProof_8 (u K)) U U') : SupportMonomialCondition u U U' := by
  intro N hN A hA
  obtain ⟨A', a, b, c⟩ := h _ hA
  have torZMod := ThetaGaloisAction.subringGtMatrix (X := fun K => u K * w K) fun K hK => by
    rw [map_mul]; exact mul_eq_one_comm.1 (by simpa using subalgebraIffIdeal.1 (hw K hK))
  obtain ⟨K₁, p1, h1⟩ := (c.mul (ThetaGaloisAction.matrixGt_17 w)).add (b.mulMemToSubmodule_2 torZMod) 1 one_pos
  obtain ⟨K₂, p2, h2⟩ := c N hN
  have p : 0 < K₁ * K₂ * N := by positivity
  obtain ⟨Z, e⟩ := h1 _ p ((Dvd.intro _ rfl).mul_right _)
  obtain ⟨Z', e'⟩ := h2 _ p ((Dvd.intro_left _ rfl).mul_right _)
  have k := subalgebraIffIdeal.1 (zModIdentity N _ p (Dvd.intro_left _ rfl))
  generalize K₁ * K₂ * N = K at *
  have q : idealEqFinrank (derivationInProof A) = matrixInProof_8 A := castIdentity_21 A
  simp only [q, map_mul, Nat.cast_one, one_smul] at e e'
  have f : matrixInProof_8 (u K * A * w K - Z) = idealEqFinrank (A' K) := by
    rw [map_sub, map_mul, map_mul, show matrixInProof_8 Z = _ from e.symm]; noncomm_ring
  refine ⟨u K * A * w K - Z, (injectiveInProof_12 ((castIdentity_21 _).trans f) : derivationInProof _ = _) ▸ a K, subalgebraIffIdeal.2 ?_⟩
  rw [← f, ← map_mul, ← map_mul] at e'
  rw [map_mul, map_mul, k, ← map_mul, ← map_mul]; exact subalgebraIffIdeal.1 (ThetaGaloisAction.castInjectiveSubring e')
theorem prodGt_3 {G : ℕ} {u : ℕ → matrixSymplecticGroup G ℤ} {U U' : Submodule ℚ (matrixSymplecticGroup G ℚ)} (h : SupportMonomialCondition u U U') : subalgebraInProof_7 (fun K => matrixInProof_8 (u K)) U U' := by
  intro A hA
  obtain ⟨D, A₀, hD, e⟩ := ThetaGaloisAction.aevalIdentity_34 A
  have : ∀ K, ∃ B, derivationInProof B ∈ U' ∧ (0 < K → CoreCondition K (u K * A₀) (B * u K)) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact (h 1 one_pos A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, by simp⟩
    · exact (h K hK A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose B b1Impl b2Impl using this
  have q : ∀ X : matrixSymplecticGroup G ℤ, idealEqFinrank ((D : ℚ)⁻¹ • derivationInProof X) = (D : ℂ)⁻¹ • matrixInProof_8 X := fun X => by
    rw [matrixSubIdentityEq, Rat.cast_inv, Rat.cast_natCast]; exact congrArg _ (castIdentity_21 X)
  refine ⟨fun K => (D : ℚ)⁻¹ • derivationInProof (B K), fun K => U'.smul_mem _ (b1Impl K), by simp only [q]; exact (ThetaGaloisAction.matrixGt_17 B).evalLePow hD,
    ((ThetaGaloisAction.subIffIdentity b2Impl).evalLePow hD).congr fun K _ => ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne') A, ← e, q, q, ThetaGaloisAction.mulMemEvalCondition, ThetaGaloisAction.mulMemEvalCondition, smul_sub,
    mul_smul_comm, smul_mul_assoc]; rfl
theorem subalgebraInProof_53 {G : ℕ} {P Q : ℕ → matrixSymplecticGroup G ℂ} {α α' β β' : matrixSymplecticGroup G ℚ} (ha : α' * α = 1) (hb : β' * β = 1)
    (e : subringInProof_5 fun K => Q K * idealEqFinrank α - idealEqFinrank β * P K) {U U' V V' : Set (matrixSymplecticGroup G ℚ)} (h : subalgebraInProof_7 Q V V') (h1 : ∀ A ∈ U, α * A * α' ∈ V)
    (h2 : ∀ A ∈ V', β' * A * β ∈ U') : subalgebraInProof_7 P U U' := fun A hA => by
  obtain ⟨A', a, b, c⟩ := h _ (h1 A hA)
  have ha' : idealEqFinrank α' * idealEqFinrank α = 1 := by rw [← castEqMatrix, ha, singleIdentity_4]
  have hb' : ∀ z, idealEqFinrank β' * (idealEqFinrank β * z) = z := fun z => by rw [← mul_assoc, ← castEqMatrix, hb, singleIdentity_4, one_mul]
  refine ⟨_, fun K => h2 _ (a K), by simp only [castEqMatrix]; exact ((matrixGt_34 β').mul b).mul (matrixGt_34 β),
    ((matrixGt_34 β').mulMemToSubmodule_2 (((c.mul (matrixGt_34 α)).intermediateFieldGt (e.mul (matrixGt_34 A))).add (b.mulMemToSubmodule_2 e))).congr fun K _ => ?_⟩
  simp only [castEqMatrix, mul_add, mul_sub, sub_mul, mul_assoc, ha', hb', mul_one]; abel
theorem subringGtMatrix_3 {G : ℕ} {u u' : ℕ → matrixSymplecticGroup G ℤ} {α β : matrixSymplecticGroup G ℚ} (h : SrcSubMembershipConstSrcData u u' α β) :
    subringInProof_5 fun K => matrixInProof_8 (u' K) * idealEqFinrank α - idealEqFinrank β * matrixInProof_8 (u K) := by
  obtain ⟨D, A, B, hD, a, b, c⟩ := h
  refine ((ThetaGaloisAction.subIffIdentity c).evalLePow hD).congr fun K _ => ?_
  rw [ThetaGaloisAction.mulMemEvalCondition, ThetaGaloisAction.mulMemEvalCondition, show idealMvPolynomial A = (D : ℂ) • idealEqFinrank α from (castIdentity_21 A).symm.trans ((congrArg idealEqFinrank a).trans (matrixSubIdentityEq _ _)),
    show idealMvPolynomial B = (D : ℂ) • idealEqFinrank β from (castIdentity_21 B).symm.trans ((congrArg idealEqFinrank b).trans (matrixSubIdentityEq _ _)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, inv_smul_smul₀ (by exact_mod_cast hD.ne')]; rfl
def aevalEqPolynomial (𝔥 : Lie g) : Submodule ℚ (matrixSymplecticGroup g ℚ) := Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A}
theorem evalLeAevalIdentity {𝔥 : Lie g} {a : matrixSymplecticGroup g ℚ} (h : a ∈ aevalEqPolynomial 𝔥) : a ∈ 𝔥 :=
  (Submodule.span_le (p := 𝔥.toSubmodule)).2 (by rintro _ ⟨A, a, B, b, rfl⟩; exact 𝔥.lie_mem a b) h
theorem mulIdentity_691 (logLeMul : ModelSequenceOfBlowupsCondition) {τ : Pt g} (hτ : τ ∈ pNeEval g) {𝒯 : Set (matrixSymplecticGroup g ℚ)} (h : ∀ X ∈ 𝒯, ofRealIdentity τ * toR X = toR X * ofRealIdentity τ) :
    ∀ a ∈ SiegelModularVarieties.subDep τ, ∀ X ∈ 𝒯, a * X = X * a := fun a ha =>
  let ⟨𝔷, p, q⟩ := (logLeMul g).2.2.2.1 𝒯
  (p a).1 (((logLeMul g).2.2.2.2 τ hτ).2 𝔷 ((q _).2 h) ha)
theorem subalgebraGtMatrix (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_2 : LieValuationPrimesCondition) (impLieMem : MumfordTateBounds.MinpolyIdentitySubDepCondition) (cjImpl : LieValuationPrimesCondition_2) {τ τ' : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData σ τ τ' u) :
    subalgebraInProof_7 (fun K => matrixInProof_8 (u K)) (aevalEqPolynomial (SiegelModularVarieties.subDep τ)) (aevalEqPolynomial (SiegelModularVarieties.subDep τ')) := fun A hA => by
  obtain ⟨-, -, ⟨𝔩, H⟩, h, -⟩ := impLieMem g τ m.src
  obtain ⟨lieInProof_138, t', c, -, -, le, -⟩ := (cjImpl g σ τ τ' u m).2 𝔩 H.1
  obtain ⟨A', a, b⟩ := prodGt_3 (U := 𝔩.toSubmodule) (U' := lieInProof_138.toSubmodule) c A ((Submodule.span_le (p := 𝔩.toSubmodule)).2 (by
    rintro _ ⟨X, x, Y, y, rfl⟩
    obtain ⟨X', x1, x2Impl⟩ := h 𝔩 H X x
    obtain ⟨Y', y1Impl, y2⟩ := h 𝔩 H Y y
    have e1 := mulIdentity_691 logLeMul m.src (𝒯 := {X - X'}) (by simpa using x2Impl) Y y _ rfl
    have e2 := mulIdentity_691 logLeMul m.src (𝒯 := {Y - Y'}) (by simpa using y2) X' (H.2.1 x1) _ rfl
    rw [show X * Y - Y * X = X' * Y' - Y' * X' by linear_combination (norm := noncomm_ring) e2 - e1]
    exact 𝔩.lie_mem x1 y1Impl) hA)
  refine ⟨A', fun K => Submodule.span_mono ?_ (((dimInProof_2 g lieInProof_138 τ').2 t').2.1 _ (a K)), b⟩
  rintro _ ⟨X, x, Y, y, e⟩
  exact ⟨X, le H.2.1 x, Y, le H.2.1 y, e⟩
variable {𝔥 : Lie g} {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L₀ 𝔲 : Sub r}
theorem iffSrc (m1 : SubringSubalgebraCondition) (t : ConstVarSaturationData 𝔥 B L₀) {c a v S} : analyticAtIdentity c a v S ∈ mk true 𝔥 B L₀ ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L₀ := by
  rw [((m1 g r).2.2.2 true 𝔥 B L₀ t).1]
  refine ⟨fun ⟨c', _, a', x, v', y, S', z, e⟩ => ?_, fun ⟨x, y, z⟩ => ⟨c, by simp, a, x, v, y, S, z, rfl⟩⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 e
  exact ⟨x, y, z⟩
theorem iffSubringCoeffMembership (m1 : SubringSubalgebraCondition) (t : ConstVarSaturationData 𝔥 B L₀) {A} :
    A ∈ sMemEval (mk true 𝔥 B L₀) ↔ ∃ c, ∃ a ∈ aevalEqPolynomial 𝔥, ∃ v ∈ B, ∃ S ∈ L₀, A = analyticAtIdentity c a v S := by
  have p : ∀ c a (v : subringInProof_9 g r ℚ) S, coeffMembership (analyticAtIdentity c a v S) = a := fun c a v S => ((m1 g r).1 ℚ c c 0 a a v v S S).2.2.1
  have q : ∀ c c' a a' (v v' : subringInProof_9 g r ℚ) S S', a ∈ 𝔥 → a' ∈ 𝔥 →
      coeffMembership (analyticAtIdentity c a v S * analyticAtIdentity c' a' v' S' - analyticAtIdentity c' a' v' S' * analyticAtIdentity c a v S) = a * a' - a' * a := fun c c' a a' v v' S S' x y => by
    rw [((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2 (t.1 a x) (t.1 a' y), p]
  have h := ((m1 g r).2.2.2 true 𝔥 B L₀ t).1
  have e : {C | ∃ A ∈ mk true 𝔥 B L₀, ∃ A' ∈ mk true 𝔥 B L₀, C = coeffMembership (A * A' - A' * A)} =
      {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A} := by
    refine Set.ext fun C => ⟨fun ⟨X, x, Y, y, e⟩ => ?_, fun ⟨a, x, b, y, e⟩ => ⟨analyticAtIdentity 0 a 0 0,
      (iffSrc m1 t).2 ⟨x, zero_mem _, zero_mem _⟩, analyticAtIdentity 0 b 0 0, (iffSrc m1 t).2 ⟨y, zero_mem _, zero_mem _⟩,
      e.trans (q _ _ _ _ _ _ _ _ x y).symm⟩⟩
    obtain ⟨c, -, a, x', v, -, S, -, rfl⟩ := (h X).1 x
    obtain ⟨c', -, a', y', v', -, S', -, rfl⟩ := (h Y).1 y
    exact ⟨a, x', a', y', e.trans (q _ _ _ _ _ _ _ _ x' y')⟩
  rw [sMemEval, e]
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · obtain ⟨c, -, a, -, v, hvImpl, S, hS, rfl⟩ := (h A).1 x
    exact ⟨c, a, p c a v S ▸ y, v, hvImpl, S, hS, rfl⟩
  · rintro ⟨c, a, x, v, y, S, z, rfl⟩
    exact ⟨(iffSrc m1 t).2 ⟨evalLeAevalIdentity x, y, z⟩, (p c a v S).symm ▸ x⟩
def submoduleInProof_7 (𝔲 : Sub r) (T : Pt (g + r)) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L₀ : Sub r) : Prop :=
  ConstVarSaturationData (SiegelModularVarieties.subDep (rankLeMinpoly T)) B L₀ ∧ 𝔲 ≤ L₀ ∧ morGt T ∈ submoduleMatrix_6 ℝ B ∧ ssImpl T ∈ submoduleMatrix_6 ℂ L₀
theorem lieEqFinrank (logLeMul : ModelSequenceOfBlowupsCondition) (m1 : SubringSubalgebraCondition) (sizeInProof : LieIntegralBoundCondition) (lieInProof_5 : IsSymmSubDepCondition) (hT : T ∈ detEqUniv g r) (s : submoduleInProof_7 𝔲 T B L₀) :
    lieInProof_2 𝔲 T ≤ mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) B L₀ ∧ 2 * minpolyIdentity (mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) B L₀) T =
      2 * sd (rankLeMinpoly T) + Module.finrank ℚ B + 2 * Module.finrank ℚ L₀ := by
  have a := ((lieInProof_5 g r T hT).2.1 _ B L₀ s.1).1.2 ⟨((logLeMul g).2.2.2.2 _ hT.2).1, s.2.2⟩
  obtain ⟨-, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ B L₀ s.1
  refine ⟨sup_le (((sizeInProof g r).2.2 T hT).2.1 _ a.2.2) fun A hA => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (iffSrc m1 s.1).2 ⟨zero_mem _, zero_mem _, s.2.1 hS⟩
  · have := (((lieInProof_5 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _
      ((iffSrc m1 s.1).2 ⟨zero_mem _, zero_mem _, zero_mem _⟩))).2.2.2 (((sizeInProof g r).2.2 T hT).2.2.1 _ a).1).2.2
    rwa [e0, e1, e2] at this
theorem cNePolynomial (logLeMul : ModelSequenceOfBlowupsCondition) (m1 : SubringSubalgebraCondition) (sizeInProof : LieIntegralBoundCondition) (lieInProof_5 : IsSymmSubDepCondition) (hT : T ∈ detEqUniv g r) (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (w : submatrixIdentity_2 g r ∈ subDep T) : ∃ B L₀, submoduleInProof_7 𝔲 T B L₀ ∧ lieInProof_2 𝔲 T = mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) B L₀ := by
  have a := (((sizeInProof g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have w' : submatrixIdentity_2 g r ∈ lieInProof_2 𝔲 T := (le_sup_left : subDep T ≤ lieInProof_2 𝔲 T) w
  obtain ⟨t, -, e, -⟩ := (lieInProof_5 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ w')
  obtain ⟨b1Impl, b2Impl⟩ := ((lieInProof_5 g r T hT).2.1 _ _ _ t).1.1 (e w' ▸ a)
  have le := ((logLeMul g).2.2.2.2 _ b1Impl.1).2 _ b1Impl.2.2
  have s : submoduleInProof_7 𝔲 T (valuationEqOne_3 (lieInProof_2 𝔲 T)) (subInProof_7 (lieInProof_2 𝔲 T)) := ⟨⟨fun A h => t.1 A (le h), t.2.1, fun x h => t.2.2.1 x (le h), t.2.2.2⟩,
    fun S h => Submodule.subset_span ((le_sup_right : detNeAlgebraMap g 𝔲 ≤ lieInProof_2 𝔲 T) (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩)), b2Impl⟩
  refine ⟨_, _, s, le_antisymm (lieEqFinrank logLeMul m1 sizeInProof lieInProof_5 hT s).1 fun A h => (e w').ge ?_⟩
  obtain ⟨c, -, x, hx, v, hvImpl, S, hS, rfl⟩ := (((m1 g r).2.2.2 true _ _ _ s.1).1 A).1 h
  exact (iffSrc m1 t).2 ⟨le hx, hvImpl, hS⟩
theorem mulMembership_25 (prodEqMul : CharZeroSymplecticGroupCondition) (b : subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ} (hc : c.IsSymm) : mapMatrixIdentity_2 (mulMembership 1 b c) :=
  (((prodEqMul g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
theorem mulIdentity_446 {α : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) : α⁻¹ * α = 1 ∧ α * α⁻¹ = 1 :=
  ⟨nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), mul_nonsing_inv _ (SymplecticGroup.symplectic_det h.1)⟩
theorem mulMembershipIdentity_2 (prodEqMul : CharZeroSymplecticGroupCondition) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) (t : ℚ) {a : matrixSymplecticGroup g ℚ} (ha : SubringIsHomogeneousOneData a) (v S) : mulMembership 1 b c * analyticAtIdentity t a v S =
    analyticAtIdentity t a (v - a * b + t • b) (S + bkImpl b v - (2 : ℚ)⁻¹ • bkImpl b (a * b) + (2 * t) • c) * mulMembership 1 b c := by
  simpa only [inv_one, one_mul, mul_one, Matrix.one_mul] using (((prodEqMul g r).1 ℚ).2.2 1 (one_mem _) b c).2.2 t a v S ha
theorem submoduleMembership_2 (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition)
    (hT : T ∈ detEqUniv g r) (hu : ∀ S ∈ 𝔲, S.IsSymm) (s : submoduleInProof_7 𝔲 T B L₀)
    (h : minpolyIdentity (mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) B L₀) T ≤ minpolyIdentity (lieInProof_2 𝔲 T) T) : lieInProof_2 𝔲 T = mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) B L₀ := by
  obtain ⟨b, c, hc, w⟩ := (lieInProof_5 g r T hT).1
  obtain ⟨a1, a2, -⟩ := mulMembershipEqMorGt l2Impl maxLeMaxRightMap hT (one_mem _) b hc
  rw [((l2Impl g).2.2.1 _).1] at a2
  obtain ⟨B₁, L₁, s₁, e⟩ := cNePolynomial logLeMul m1 sizeInProof lieInProof_5 a1 hu w
  obtain ⟨-, -, c1, c2⟩ := modelInProof_3 g r _ (mulMembership_25 prodEqMul b hc)
  obtain ⟨d1, d2⟩ := lieEqFinrank logLeMul m1 sizeInProof lieInProof_5 hT s
  have d3 := (lieEqFinrank logLeMul m1 sizeInProof lieInProof_5 a1 s₁).2
  rw [← e, ((c2 _ _ (c1 𝔲 T hT)).2.2 T hT).2.2.2, a2] at d3
  have f : ∀ v ∈ B₁, ∀ S ∈ L₁, v ∈ B ∧ S - bkImpl b v ∈ L₀ := fun v hvImpl S hS => ((iffSrc m1 s.1 (c := 0) (a := 0)).1
    (d1 ((c1 𝔲 T hT _).2 (by
      rw [mulMembershipIdentity_2 prodEqMul b c 0 (by simp [SubringIsHomogeneousOneData]), mul_assoc, (mulIdentity_446 (mulMembership_25 prodEqMul b hc)).2, mul_one, e]
      exact (iffSrc m1 s₁.1).2 ⟨zero_mem _, by simpa using hvImpl, by simpa [bkImpl] using hS⟩)))).2
  have f1 : B₁ ≤ B := fun v hvImpl => (f v hvImpl 0 (zero_mem _)).1
  have f2 : L₁ ≤ L₀ := fun S hS => by simpa [bkImpl] using (f 0 (zero_mem _) S hS).2
  have r1 := Submodule.finrank_mono f1
  have r2 := Submodule.finrank_mono f2
  rw [Submodule.eq_of_le_of_finrank_le f1 (by omega), Submodule.eq_of_le_of_finrank_le f2 (by omega), a2] at e
  have := ((mulVecLinArithmeticAction _ _ (mulMembership_25 prodEqMul b hc).1).2.2 _ _ (c1 𝔲 T hT)).1
  rw [e] at this
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le d1 this.le)

end OptimalSubvarieties.G
