import P.MumfordTateHeights.EffectiveLieBounds.LaurentPolynomial

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixTopCondition
open Matrix Complex SiegelModularVarieties OptimalSubvarieties.PolynomialBounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L : Sub r} {T T' : Pt (g + r)}

def TwoFamGenSymData (𝔩 : Lie (g + r)) (𝔥 : Lie g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) : Prop :=
  ∀ a v S, analyticAtIdentity 0 a v S ∈ 𝔩 ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L
def inlInr_2 (𝔥 : Lie g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) (T : Pt (g + r)) : Prop :=
  SiegelModularVarieties.SubSubmoduleCondition 𝔥 (rankLeMinpoly T) ∧ (∀ b ∈ B, ofRealIdentity (rankLeMinpoly T) * matrixInProof_4 b ∈ submoduleMatrix_6 ℝ B ∧ bkImpl (morGt T) (matrixInProof_4 b) ∈ submoduleMatrix_6 ℝ L) ∧ ∀ a ∈ 𝔥, toR a * morGt T ∈ submoduleMatrix_6 ℝ B

theorem TwoFamGenSymData.comapIdentity (h : TwoFamGenSymData 𝔩 𝔥 B L) {a : matrixSymplecticGroup g ℝ} {v : subringInProof_9 g r ℂ} {S : subalgebraInProof_3 r ℂ} :
    analyticAtIdentity 0 (matrixInProof_12 a) v S ∈ OptimalSubvarieties.integralBound 𝔩 ↔ a ∈ submoduleInProof_2 𝔥 ∧ v ∈ submoduleMatrix_6 ℂ B ∧ S ∈ submoduleMatrix_6 ℂ L := by
  refine Iff.trans ?_ (and_congr_left' (matrixIffSubmoduleMatrix_2 (U := 𝔥.toSubmodule)))
  refine (submoduleMatrixIff_2 (U := 𝔩.toSubmodule)).trans ?_
  simp only [submoduleMatrixIff_2, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [show (analyticAtIdentity 0 (matrixInProof_12 a) v S).map φ = _ from mulIdentitySurjectiveEq φ.toAddMonoidHom _ _ _ _, map_zero]
  exact h _ _ _

theorem toCIdentity_4 (c : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) :
    toC (analyticAtIdentity c a v S) = analyticAtIdentity (c : ℂ) (matrixInProof_12 (toR a)) (matrixInProof_12 (matrixInProof_4 v)) (matrixInProof_12 (matrixInProof_4 S)) :=
  (mulIdentitySurjectiveEq (Rat.castHom ℂ).toAddMonoidHom c a v S).trans (by congr 1 <;> ext <;> simp [rc, matrixInProof_4, toR])

theorem matrixIdentity_25 {l m n : Type} [Fintype m] (x : Matrix l m ℝ) (y : Matrix m n ℝ) : matrixInProof_12 (x * y) = matrixInProof_12 x * matrixInProof_12 y :=
  Matrix.map_mul (f := ofRealHom)
theorem matrixIdentity_98 {m n : Type} (x y : Matrix m n ℝ) : matrixInProof_12 (x - y) = matrixInProof_12 x - matrixInProof_12 y := by ext; simp [matrixInProof_12]
theorem matrixEqZero_78 {m n : Type} : matrixInProof_12 (0 : Matrix m n ℝ) = 0 := by ext; simp [matrixInProof_12]
theorem matrixEqZero_150 {m n : Type} : matrixInProof_4 (0 : Matrix m n ℚ) = 0 := by ext; simp [matrixInProof_4]
theorem matrixIdentity_452 (v w : subringInProof_9 g r ℝ) : matrixInProof_12 (bkImpl v w) = bkImpl (matrixInProof_12 v) (matrixInProof_12 w) := matrixMapSubEq ofRealHom v w
theorem matrixMemSubmoduleMatrix {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {A} (h : A ∈ U) : matrixInProof_4 A ∈ submoduleMatrix_6 ℝ U :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem mulMemSubmoduleMatrix_3 (h : ConstVarSaturationData 𝔥 B L) {a : matrixSymplecticGroup g ℝ} {v : subringInProof_9 g r ℝ} (ha : a ∈ submoduleInProof_2 𝔥) (hvImpl : v ∈ submoduleMatrix_6 ℝ B) : a * v ∈ submoduleMatrix_6 ℝ B := by
  refine vMembership_15 (U := 𝔥.toSubmodule) (V := submoduleMatrix_6 ℝ B) (mulRightLinearMap _ ℝ v) (fun A hA => ?_) ha
  refine vMembership_15 (V := submoduleMatrix_6 ℝ B) (mulLeftLinearMap _ ℝ (A.map Rat.cast)) (fun b hb => ?_) hvImpl
  exact (congrArg (· ∈ submoduleMatrix_6 ℝ B) (Matrix.map_mul (f := Rat.castHom ℝ))).mp (matrixMemSubmoduleMatrix (h.2.2.1 A hA b hb))
theorem submoduleMatrixMembership_7 (h : ConstVarSaturationData 𝔥 B L) {v w : subringInProof_9 g r ℝ} (hvImpl : v ∈ submoduleMatrix_6 ℝ B) (hw : w ∈ submoduleMatrix_6 ℝ B) : bkImpl v w ∈ submoduleMatrix_6 ℝ L := by
  refine vMembership_15 (V := submoduleMatrix_6 ℝ L) ((subringSubalgebra ℝ).flip w) (fun A hA => ?_) hvImpl
  refine vMembership_15 (V := submoduleMatrix_6 ℝ L) (subringSubalgebra ℝ (A.map Rat.cast)) (fun b hb => ?_) hw
  exact (congrArg (· ∈ submoduleMatrix_6 ℝ L) (matrixMapSubEq (Rat.castHom ℝ) A b)).mp (matrixMemSubmoduleMatrix (h.2.2.2 A hA b hb))
theorem inlInr_2.matrixDep (h : inlInr_2 𝔥 B L T) {b : subringInProof_9 g r ℝ} (hb : b ∈ submoduleMatrix_6 ℝ B) : ofRealIdentity (rankLeMinpoly T) * b ∈ submoduleMatrix_6 ℝ B :=
  vMembership_15 (V := submoduleMatrix_6 ℝ B) (mulLeftLinearMap _ ℝ (ofRealIdentity (rankLeMinpoly T))) (fun b hb => (h.2.1 b hb).1) hb
theorem inlInr_2.toSubmoduleAlg (h : inlInr_2 𝔥 B L T) {b : subringInProof_9 g r ℝ} (hb : b ∈ submoduleMatrix_6 ℝ B) : bkImpl (morGt T) b ∈ submoduleMatrix_6 ℝ L :=
  vMembership_15 (V := submoduleMatrix_6 ℝ L) (subringSubalgebra ℝ (morGt T)) (fun b hb => (h.2.1 b hb).2) hb
theorem inlInr_2.v (h : inlInr_2 𝔥 B L T) {a : matrixSymplecticGroup g ℝ} (ha : a ∈ submoduleInProof_2 𝔥) : a * morGt T ∈ submoduleMatrix_6 ℝ B :=
  vMembership_15 (U := 𝔥.toSubmodule) (V := submoduleMatrix_6 ℝ B) (mulRightLinearMap _ ℝ (morGt T)) h.2.2 ha
theorem transposeSubTransposeMul {a b : matrixSymplecticGroup g ℝ} (ha : SubringIsHomogeneousOneData a) (hb : SubringIsHomogeneousOneData b) : SubringIsHomogeneousOneData (a * b - b * a) := by
  have e1 := eq_neg_of_add_eq_zero_left ha
  have e2 := eq_neg_of_add_eq_zero_left hb
  simp only [SubringIsHomogeneousOneData, transpose_sub, transpose_mul, sub_mul, mul_assoc, e1, e2, mul_neg]
  simp only [← mul_assoc, e1, e2]
  noncomm_ring
theorem submoduleIffLinearMap (h : MatrixMatrixCondition 𝔥) {a : matrixSymplecticGroup g ℝ} (ha : a ∈ submoduleInProof_2 𝔥) : SubringIsHomogeneousOneData a := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact mapMatrixIdentity_5 (Rat.castHom ℝ) (h A hA)
  | zero => exact filterUpwardsEventuallyGeAtTopGt
  | add x y _ _ a b => rw [SubringIsHomogeneousOneData, transpose_add, add_mul, mul_add, add_add_add_comm, a, b, add_zero]
  | smul t x _ a => rw [SubringIsHomogeneousOneData, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

variable (l1 : coefficientNormImpl) (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) (hT : T ∈ detEqUniv g r)
include m1 in
theorem bIdentityMem (ε : Bool) (h : ConstVarSaturationData 𝔥 B L) : TwoFamGenSymData (mk ε 𝔥 B L) 𝔥 B L ∧ ∀ A ∈ mk ε 𝔥 B L, LowLieCondition A := by
  have k := ((m1 g r).2.2.2 ε 𝔥 B L h).1
  refine ⟨fun a v S => (k _).trans ⟨?_, fun e => ⟨0, fun _ => rfl, a, e.1, v, e.2.1, S, e.2.2, rfl⟩⟩, fun A hA => ?_⟩
  · rintro ⟨c, -, a', ha, v', hvImpl, S', hS, e⟩
    obtain ⟨-, rfl, rfl, rfl⟩ := (bIdentity_2 _ _ _ _ _ _ _ _ m1).1 e
    exact ⟨ha, hvImpl, hS⟩
  · obtain ⟨c, -, a, ha, v, -, S, hS, e⟩ := (k A).1 hA
    exact (aevalIff_7 m1).2 ⟨c, a, v, S, h.1 a ha, h.2.1 S hS, e⟩

include l1 m1 modelInProof hT
theorem matrixIdentity_792 (c : ℂ) {a : matrixSymplecticGroup g ℝ} (ha : SubringIsHomogeneousOneData a) (b : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ) :
    ∃ X Y, ⁅grImpl T, analyticAtIdentity c (matrixInProof_12 a) b S⁆ = analyticAtIdentity 0 (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * a - a * ofRealIdentity (rankLeMinpoly T))) X Y := by
  rw [matrixIdentity_98, matrixIdentity_25, matrixIdentity_25, (modelInProof g r T hT).2.2.1]
  exact ⟨_, _, mulEqAdd_4 _ _ _ _ _ _ m1 (mapMatrixIdentity_5 ofRealHom ((l1 g).1 (rankLeMinpoly T) hT.2).2.1) (mapMatrixIdentity_5 ofRealHom ha)⟩

theorem sumIdentity_20 {a : matrixSymplecticGroup g ℝ} (ha : SubringIsHomogeneousOneData a) (b : subringInProof_9 g r ℝ) (S : subalgebraInProof_3 r ℂ) : ⁅grImpl T, analyticAtIdentity 0 (matrixInProof_12 a) (matrixInProof_12 b) S⁆ =
    analyticAtIdentity 0 (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * a - a * ofRealIdentity (rankLeMinpoly T)))
      (-(I • matrixInProof_12 (a * morGt T) - matrixInProof_12 (a * (ofRealIdentity (rankLeMinpoly T) * morGt T))) - (I • matrixInProof_12 b - matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * b)))
      (I • matrixInProof_12 (bkImpl (morGt T) b) - matrixInProof_12 (bkImpl (ofRealIdentity (rankLeMinpoly T) * morGt T) b) - (2 * I) • S) := by
  rw [(modelInProof g r T hT).2.2.1, mulEqAdd_4 _ _ _ _ _ _ m1 (a := matrixInProof_12 _) (a' := matrixInProof_12 a)
    (mapMatrixIdentity_5 ofRealHom ((l1 g).1 (rankLeMinpoly T) hT.2).2.1) (mapMatrixIdentity_5 ofRealHom ha)]
  congr 1
  · rw [matrixIdentity_98, matrixIdentity_25, matrixIdentity_25]
  · simp only [matrixIdentity_25, Matrix.mul_sub, Matrix.mul_smul, zero_smul]; abel
  · simp only [matrixIdentity_452]
    simp [reindexIdentity]

theorem inlInr_107 (hd : TwoFamGenSymData 𝔩 𝔥 B L) (h : SubSubmoduleCondition 𝔩 T) : inlInr_2 𝔥 B L T := by
  have sp : MatrixMatrixCondition 𝔥 := fun a ha => (isSymmInProof_4 m1 (h.2.1 _ ((hd a 0 0).2 ⟨ha, zero_mem _, zero_mem _⟩))).1
  have k := fun a (ha : a ∈ 𝔥) b (hb : b ∈ B) => hd.comapIdentity.1 ((congrArg (· ∈ OptimalSubvarieties.integralBound 𝔩)
    (sumIdentity_20 l1 m1 modelInProof hT (a := toR a) (mapMatrixIdentity_5 (Rat.castHom ℝ) (sp a ha)) (matrixInProof_4 b) 0)).mp (by
      simpa only [toCIdentity_4, Rat.cast_zero, matrixEqZero_150, matrixEqZero_78, Ring.lie_def] using h.2.2 _ ((hd a b 0).2 ⟨ha, hb, zero_mem _⟩)))
  refine ⟨⟨hT.2, sp, fun a ha => (k a ha 0 (zero_mem _)).1⟩, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨-, k1Impl, k2Impl⟩ := k 0 (zero_mem _) b hb
    simp only [show toR (0 : matrixSymplecticGroup g ℚ) = 0 from matrixEqZero_150, Matrix.zero_mul, matrixEqZero_78, smul_zero, sub_zero, neg_zero,
      zero_sub, neg_mem_iff, mulMemIcc] at k1Impl k2Impl
    exact ⟨k1Impl.2, k2Impl.1⟩
  · have k1Impl := (k a ha 0 (zero_mem _)).2.1
    simp only [matrixEqZero_150, Matrix.mul_zero, matrixEqZero_78, smul_zero, sub_zero, neg_mem_iff, mulMemIcc] at k1Impl
    exact k1Impl.1

omit m1 modelInProof in
theorem inlInr_2.bjImpl (h : inlInr_2 𝔥 B L T) {b : subringInProof_9 g r ℝ} (hb : b ∈ submoduleMatrix_6 ℝ B) : OptimalSubvarieties.bkImpl (ofRealIdentity (rankLeMinpoly T) * morGt T) b ∈ submoduleMatrix_6 ℝ L := by
  rw [mulIdentity_177 ((l1 g).1 (rankLeMinpoly T) hT.2).2.1]
  exact neg_mem (h.toSubmoduleAlg (h.matrixDep hb))

theorem toCIdentityCastZero (ht : ConstVarSaturationData 𝔥 B L) (h : inlInr_2 𝔥 B L T) : SubSubmoduleCondition (mk false 𝔥 B L) T := by
  refine ⟨hT, (bIdentityMem m1 _ ht).2, fun A hA => ?_⟩
  obtain ⟨c, hc, a, ha, b, hb, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ 𝔥 B L ht).1 A).1 hA
  rw [hc rfl, toCIdentity_4, Rat.cast_zero, ← Ring.lie_def, sumIdentity_20 l1 m1 modelInProof hT (a := toR a) (mapMatrixIdentity_5 (Rat.castHom ℝ) (ht.1 a ha)),
    (bIdentityMem m1 _ ht).1.comapIdentity]
  refine ⟨h.1.2.2 a ha, sub_mem (neg_mem (mulMemIcc.2 ⟨h.2.2 a ha, ?_⟩)) (mulMemIcc.2 ⟨matrixMemSubmoduleMatrix hb, (h.2.1 b hb).1⟩),
    sub_mem (mulMemIcc.2 ⟨(h.2.1 b hb).2, h.bjImpl l1 hT (matrixMemSubmoduleMatrix hb)⟩) (Submodule.smul_mem _ _ (matrixIffSubmoduleMatrix (matrixMemSubmoduleMatrix hS)))⟩
  simpa only [Matrix.sub_mul, Matrix.mul_assoc, sub_sub_cancel] using sub_mem (h.matrixDep (h.2.2 a ha)) (h.v (h.1.2.2 a ha))

omit l1 in
theorem isSymmEqMatrix (ht : ConstVarSaturationData 𝔥 B L) : IntegralIdentityLogCondition (mk true 𝔥 B L) T ↔ SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T) ∧ morGt T ∈ submoduleMatrix_6 ℝ B ∧ ssImpl T ∈ submoduleMatrix_6 ℂ L := by
  have w : I • toC (analyticAtIdentity 1 0 (0 : subringInProof_9 g r ℚ) 0) ∈ integralBound (mk true 𝔥 B L) := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((m1 g r).2.2.2 _ 𝔥 B L ht).1 _).2 ⟨1, nofun, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩, rfl⟩)
  have i2Impl : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [IntegralIdentityLogCondition, ← Submodule.sub_mem_iff_left _ w, (modelInProof g r T hT).2.2.1, toCIdentity_4, mulIdentity_42 _ _ _ _ _ m1, existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1]
  simp only [show toR (0 : matrixSymplecticGroup g ℚ) = 0 from matrixEqZero_150, matrixEqZero_150, matrixEqZero_78, smul_zero, sub_zero, Rat.cast_one, mul_one,
    sub_self, (bIdentityMem m1 _ ht).1.comapIdentity, mulMemIcc]
  refine ⟨fun ⟨_, _, a, ⟨b, c⟩, d⟩ => ⟨⟨hT.2, ht.1, a⟩, b, (Submodule.smul_mem_iff _ i2Impl).1
    ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (matrixIffSubmoduleMatrix (submoduleMatrixMembership_7 ht b c)))).1 d)⟩, fun ⟨a, b, d⟩ => ?_⟩
  have c := mulMemSubmoduleMatrix_3 ht a.2.2 b
  exact ⟨hT, (bIdentityMem m1 _ ht).2, a.2.2, ⟨b, c⟩,
    sub_mem (Submodule.smul_mem _ _ d) (Submodule.smul_mem _ _ (matrixIffSubmoduleMatrix (submoduleMatrixMembership_7 ht b c)))⟩

theorem integralBoundIffSubmoduleSubmodule (hd : TwoFamGenSymData 𝔩 𝔥 B L) (ht : ConstVarSaturationData 𝔥 B L) (h : inlInr_2 𝔥 B L T) (hT' : T' ∈ detEqUniv g r) : grImpl T' - grImpl T ∈ integralBound 𝔩 ↔
    rankLeMinpoly T' ∈ SiegelModularVarieties.submoduleSubmodule 𝔥 (rankLeMinpoly T) ∧ morGt T' - morGt T ∈ submoduleMatrix_6 ℝ B ∧ ssImpl T' - ssImpl T ∈ submoduleMatrix_6 ℂ L := by
  rw [(modelInProof g r T hT).2.2.1, (modelInProof g r T' hT').2.2.1, existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1, sub_self, ← matrixIdentity_98, hd.comapIdentity,
    sub_sub_sub_comm, ← smul_sub, ← matrixIdentity_98, ← matrixIdentity_98, mulMemIcc, sub_sub_sub_comm, ← smul_sub, ← smul_sub, ← matrixIdentity_98,
    show rankLeMinpoly T' ∈ SiegelModularVarieties.submoduleSubmodule 𝔥 (rankLeMinpoly T) ↔ _ from and_iff_right hT'.2, and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  have c : ofRealIdentity (rankLeMinpoly T') * morGt T' - ofRealIdentity (rankLeMinpoly T) * morGt T ∈ submoduleMatrix_6 ℝ B := by
    convert add_mem (add_mem (h.v a) (h.matrixDep b)) (mulMemSubmoduleMatrix_3 ht a b) using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have d : bkImpl (morGt T') (ofRealIdentity (rankLeMinpoly T') * morGt T') - bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T) ∈ submoduleMatrix_6 ℝ L := by
    convert add_mem (sub_mem (h.toSubmoduleAlg c) (h.bjImpl l1 hT b)) (submoduleMatrixMembership_7 ht b c) using 1
    rw [negSubSubringEq (ofRealIdentity (rankLeMinpoly T) * morGt T)]
    simp only [reindexIdentity, map_sub, LinearMap.sub_apply]; abel
  rw [and_iff_right c, Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (matrixIffSubmoduleMatrix d)),
    Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)]

end OptimalSubvarieties.MatrixTopCondition
