import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec
import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma toCIdentity {G : ℕ} (A B : matrixSymplecticGroup G ℚ) : OptimalSubvarieties.toC (A * B) = OptimalSubvarieties.toC A * OptimalSubvarieties.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
lemma toCIdentity_3 {G : ℕ} (A B : matrixSymplecticGroup G ℚ) : OptimalSubvarieties.toC (A - B) = OptimalSubvarieties.toC A - OptimalSubvarieties.toC B := by ext i j; simp [OptimalSubvarieties.toC]
lemma submoduleToC {G : ℕ} {𝔩 : Lie G} (h : ∀ A ∈ 𝔩, SubringIsHomogeneousOneData A) {X : matrixSymplecticGroup G ℂ} (hX : X ∈ integralBound 𝔩) : SubringIsHomogeneousOneData X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := congrArg (Rat.castHom ℂ).mapMatrix (h A hA)
    have e : (Rat.castHom ℂ).mapMatrix (J (Fin G) ℚ) = J (Fin G) ℂ := by
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]
    rw [map_add, map_mul, map_mul, map_zero, e] at this
    exact this
  | zero => simp [SubringIsHomogeneousOneData]
  | add x y _ _ a b => unfold SubringIsHomogeneousOneData at *; rw [transpose_add, add_mul, mul_add]; linear_combination (norm := abel) a + b
  | smul c x _ a => unfold SubringIsHomogeneousOneData at *; rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

section
variable (l : submoduleFrame)
include l
lemma aevalIff_7 {A : matrixSymplecticGroup (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : matrixSymplecticGroup (g + r) ℚ | LowLieCondition A} ↔ LowLieCondition A := by
  obtain ⟨𝔭, h, -⟩ := (l.extInProof_3 g r).2.1
  exact ⟨fun a => (h A).1 (LieSubalgebra.lieSpan_le.2 (fun B b => (h B).2 b) a), fun a => LieSubalgebra.subset_lieSpan a⟩
lemma aevalIffLieSubalgebraMem {𝔩 𝔨 : Lie (g + r)} (a : ∀ A ∈ 𝔩, LowLieCondition A) (b : ∀ A ∈ 𝔨, LowLieCondition A) : ∀ A ∈ 𝔩 ⊔ 𝔨, LowLieCondition A := fun _ h =>
  (aevalIff_7 l).1 ((show 𝔩 ⊔ 𝔨 ≤ LieSubalgebra.lieSpan ℚ _ _ from
    sup_le (fun A x => (aevalIff_7 l).2 (a A x)) fun A x => (aevalIff_7 l).2 (b A x)) h)
lemma lieBound {𝔲 : Sub r} (hu : IsSymmSubCondition 𝔲) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership 𝔲 T) T ∧ lieInProof_2 𝔲 T ≤ closedBallMembership 𝔲 T :=
  have a := (((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have le : lieInProof_2 𝔲 T ≤ closedBallMembership 𝔲 T := le_inf (LieSubalgebra.le_normalizer _) fun A x => (aevalIff_7 l).2 (a.2.1 A x)
  ⟨a.up le fun _ x => (aevalIff_7 l).1 x.2, le⟩
lemma submoduleSubmoduleInclusion_7 {𝔲 : Sub r} (hu : IsSymmSubCondition 𝔲) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : OptimalSubvarieties.submoduleSubmodule (closedBallMembership 𝔲 T) T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T := by
  have a := (((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨b, le⟩ := lieBound l hu hT
  refine ((l.extInProof_12 g r _ T (b.inlEqMvPolynomial l)).2.2.2.1 _ (a.inlEqMvPolynomial l)).2.2.2.1.2 ?_
  rw [inf_eq_right.2 le]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have R : grImpl T * matrixInProof_37 T = I • matrixInProof_37 T := (((l.extInProof_9 g r T hT).2.1 _).2 rfl).1
  have e : matrixInProof_36 T = (matrixInProof_37 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [matrixInProof_37, transpose_fromRows, J, fromCols_mul_fromBlocks, hT.1.eq]; simp [matrixInProof_36]
  have L : matrixInProof_36 T * grImpl T = -(I • matrixInProof_36 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (submoduleToC (fun A x => (a.2.1 A x).1) a.2.2), Matrix.mul_neg,
      ← Matrix.mul_assoc, ← transpose_mul, R, transpose_smul, Matrix.smul_mul]
  have m : ∀ X ∈ integralBound (lieInProof_2 𝔲 T), matrixInProof_36 T * (OptimalSubvarieties.toC A * X - X * OptimalSubvarieties.toC A) * matrixInProof_37 T ∈ evalEqCoeff (lieInProof_2 𝔲 T) T := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [← toCIdentity, ← toCIdentity, ← toCIdentity_3]
      exact Submodule.subset_span ⟨_, (LieSubalgebra.mem_normalizer_iff _ A).1 hA.1 B hB, rfl⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_add, Matrix.add_mul]; exact add_mem a b
    | smul c x _ a =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c a
  have := Submodule.smul_mem _ (2 * I)⁻¹ (m _ a.2.2)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L, Matrix.mul_assoc _ (grImpl T), R, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul] at this
  exact this
lemma normalizerBound_3 (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, LowLieCondition A) : 𝔩 ≤ (detNeAlgebraMap g 𝔲).normalizer := fun A hA => by
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, -⟩ := l.extInProof_7 g r
  obtain ⟨s, c, hc⟩ := h A hA
  obtain ⟨a, v, S, ha, -, rfl⟩ := (prodEqMul ℚ A (-c)).1 ⟨s, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', hS, rfl⟩ := (maxLeMaxRightMap 𝔲 B).1 hB
  rw [Ring.lie_def, (m1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [SubringIsHomogeneousOneData])]
  exact (maxLeMaxRightMap 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ hS, by simp [bkImpl]⟩
lemma finrankLtMinpolyIdentity {𝔲 : Sub r} (hu : IsSymmSubCondition 𝔲) {T : Pt (g + r)} {𝔩 : Lie (g + r)} (h : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T)
    (s : OptimalSubvarieties.submoduleSubmodule 𝔩 T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T) : OptimalSubvarieties.SubSubmoduleCondition (detNeAlgebraMap g 𝔲 ⊔ 𝔩) T ∧ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲 ⊔ 𝔩) T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T ∧
      (¬ OptimalSubvarieties.submoduleSubmodule 𝔩 T ⊆ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T → Module.finrank ℚ 𝔲 < OptimalSubvarieties.minpolyIdentity (detNeAlgebraMap g 𝔲 ⊔ 𝔩) T) := by
  obtain ⟨a, n, d, -⟩ := ((l.extInProof_3 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu
  have i := ((l.extInProof_12 g r _ T h).2.2.2.1 _ (a.inlEqMvPolynomial l)).1
  obtain ⟨n1, e1⟩ := ((l.extInProof_12 g r _ T n).2.2.2.1 _ h).2.2.2.2 (normalizerBound_3 l 𝔲 h.2.1)
  obtain ⟨-, e2⟩ := ((l.extInProof_12 g r _ T n).2.2.2.1 _ i).2.2.2.2 (normalizerBound_3 l 𝔲 i.2.1)
  have e3Impl := minpolyIdentityBound_3 l h (a.inlEqMvPolynomial l) s
  have e4 := minpolyIdentityBound (show detNeAlgebraMap g 𝔲 ⊔ 𝔩 ⊓ lieInProof_2 𝔲 T ≤ (detNeAlgebraMap g 𝔲 ⊔ 𝔩) ⊓ lieInProof_2 𝔲 T from
    sup_le (le_inf le_sup_left le_sup_right) (inf_le_inf_right _ le_sup_right)) T
  have e5 := minpolyIdentityBound (show detNeAlgebraMap g 𝔲 ⊓ (𝔩 ⊓ lieInProof_2 𝔲 T) ≤ detNeAlgebraMap g 𝔲 ⊓ 𝔩 from inf_le_inf_left _ inf_le_left) T
  refine ⟨n1, ((l.extInProof_12 g r _ T n1).2.2.2.1 _ (a.inlEqMvPolynomial l)).2.2.2.1.2 (by omega), fun c => ?_⟩
  have := ((l.extInProof_12 g r _ T h).2.2.2.1 _ n).2.2.2.1.not.1 c
  rw [inf_comm] at this
  omega
lemma submoduleSubmoduleIdentity_7 {𝔲 : Sub r} (hu : IsSymmSubCondition 𝔲) {p T : Pt (g + r)} (hp : p ∈ detEqUniv g r) (h : T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p) :
    OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T) T = OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 p) p := by
  have a := (((l.extInProof_3 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.extInProof_3 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le_sup_right p h)
  have b' := b.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  have e : lieInProof_2 𝔲 T = lieInProof_2 𝔲 p := le_antisymm (sup_le (a'.subDepLeU l) le_sup_right) (sup_le (b'.subDepLeU l) le_sup_right)
  rw [e, a.matrixIdentity_28 a']
lemma existsLie (𝔲 : Sub r) : ∃ c : ℕ, ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, LowLieCondition A) → TotalDegreeCondition 𝔩 N → TotalDegreeCondition (detNeAlgebraMap g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∀ A ∈ detNeAlgebraMap g 𝔲, derivationInProof γ.1 * A * derivationInProof γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.extInProof_7 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.extInProof_10 g r).1 ℚ).1 _).1 ((l.extInProof_10 g r).2.2.1 γ hγ).1
    have := (((l.extInProof_10 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [SubringIsHomogeneousOneData])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← mulIdentity_12, mul_inv_cancel, show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [bkImpl]
  obtain ⟨c, γ₀, h0, hc⟩ := (l.conjInProof_2 g r).1 (detNeAlgebraMap g 𝔲)
  refine ⟨c, fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩⟩
  have finrankEqProd := normalizerBound_3 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (detNeAlgebraMap g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((detNeAlgebraMap g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (finrankEqProd hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (finrankEqProd hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : detNeAlgebraMap g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := detNeAlgebraMap g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end

lemma mulBoundInProof_14 {c c' : ℝ} {τ : Pt g} (h : MatrixIsSymmHermiteHermiteData c τ) (hc : c' ≤ c) (c0 : 0 < c') : MatrixIsSymmHermiteHermiteData c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (c0.le.trans (hc.trans (h.2.1 i))) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem prodIdentity_5 (q : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldSubalgebraCondition_3) (go : SubMembershipValuationCondition) (lc : SubringNumberFieldCondition_2) : TightValInvCornerData := by
  have one : ∀ G, PrimesPminLogPminData fun M => ∃ c 𝒯, ValuationCondition G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ SiegelModularVarieties.GaloisOrbitLemmas.CardSubalgebraCondition U := fun G =>
    PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (q G) (go G)) fun M _ ⟨⟨𝒯, lv, hq⟩, c₁, _, h⟩ => by
      obtain ⟨-, -, c, c', -, c0, le, -, red, -, b⟩ := id lv
      rcases le_total c' c₁ with e | e
      · obtain ⟨C, δ, d0, d⟩ := b.decay
        exact ⟨c₁, 𝒯, ⟨lv, h.red, { b with decay := ⟨C, δ, d0, fun τ x => d τ (mulBoundInProof_14 x e c0)⟩ }, h.low, h.overSpec⟩, hq⟩
      · obtain ⟨C, C0, d⟩ := h.low
        exact ⟨c', 𝒯, ⟨lv, ⟨c0, fun τ x => (red τ x).imp fun _ y => mulBoundInProof_14 y le c0⟩, b,
          ⟨C, C0, fun τ x => d τ (mulBoundInProof_14 x e h.red.1)⟩, h.overSpec⟩, hq⟩
  intro g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (one g) (one (g + g))) (lc (g + g)))
    (⟨64, by norm_num, fun _ _ h => h⟩ : PrimesPminLogPminData (64 ∣ ·))) fun M _ h => ⟨h.2, ?_, h.1.2⟩
  rintro G (rfl | rfl)
  exacts [h.1.1.1, h.1.1.2]
end OptimalSubvarieties.ThetaGaloisOrbits
