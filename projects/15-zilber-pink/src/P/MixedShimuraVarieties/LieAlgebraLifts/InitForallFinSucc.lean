import P.MixedShimuraVarieties.LieAlgebraLifts.PhiLinearMap
import P.MixedShimuraVarieties.MixedSiegelBounds.MulMembershipSumEqZero

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open Matrix Module Complex OptimalSubvarieties OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3 OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 SubringIsHomogeneousOneData Lie ofRealIdentity)
open OptimalSubvarieties.matrixInProof_45 (fromBlocksIdentity mulMembership_4)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r j : ℕ}

section
variable (R : Type) [CommRing R]
def prodEqMul (g₁ r₁ g r : ℕ) : (matrixSymplecticGroup (g₁ + r₁) R × matrixSymplecticGroup (g + r) R) →ₐ[R] matrixSymplecticGroup ((g₁ + g) + (r₁ + r)) R := AlgHom.ofLinearMap
  ⟨⟨fun p => rootMultiplicityEqD p.1 p.2, fun _ _ => (addIdentity_98 ..).symm⟩, fun _ _ => (matrixSmulApplyEq ..).symm⟩ addEqOne_6 fun _ _ => (mulIdentity_100 ..).symm
theorem matrixEqZero_4 (A B : matrixSymplecticGroup 0 R) : A = B := Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0
def tendstoAtTop (X : Type) [Ring X] [Algebra R X] : X →ₐ[R] matrixSymplecticGroup 0 R := AlgHom.ofLinearMap 0 (matrixEqZero_4 R _ _) fun _ _ => matrixEqZero_4 R _ _
def mulEqDiagonal {X Y : Type} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] (f : (Fin j → X) →ₐ[R] Y) : (Fin (j + 1) → X) →ₐ[R] Y × X :=
  (f.comp (Pi.algHom R _ fun i => Pi.evalAlgHom R _ i.castSucc)).prod (Pi.evalAlgHom R _ (Fin.last j))
def submoduleInProof_8 : (j : ℕ) → (Fin j → matrixSymplecticGroup (g + r) R) →ₐ[R] matrixSymplecticGroup (g * j + r * j) R
  | 0 => tendstoAtTop R _
  | j + 1 => (prodEqMul R (g * j) (r * j) g r).comp (mulEqDiagonal R (submoduleInProof_8 j))
def isPullbackSpec : (j : ℕ) → (Fin j → matrixSymplecticGroup g R) →ₐ[R] matrixSymplecticGroup (g * j) R
  | 0 => tendstoAtTop R _
  | j + 1 => (prodEqMul R (g * j) 0 g 0).comp (mulEqDiagonal R (isPullbackSpec j))
variable {R}
theorem aEqB_140 {X : Type} {A B : Fin (j + 1) → X} (h : Fin.init A = Fin.init B) (h' : A (Fin.last j) = B (Fin.last j)) : A = B :=
  funext (Fin.forall_fin_succ'.2 ⟨congrFun h, h'⟩)
theorem injectiveInProof_257 : ∀ j, Function.Injective (submoduleInProof_8 (g := g) (r := r) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := aIdentity_17 (g₁ := g * j) (r₁ := r * j) h; aEqB_140 (injectiveInProof_257 j this.1) this.2
theorem injectiveInProof_124 : ∀ j, Function.Injective (isPullbackSpec (g := g) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := aIdentity_17 (g₁ := g * j) (r₁ := 0) (r := 0) h; aEqB_140 (injectiveInProof_124 j this.1) this.2
theorem forallFinSuccInitMap : ∀ j (A : Fin j → matrixSymplecticGroup (g + r) R), SubringIsHomogeneousOneData (submoduleInProof_8 R j A) → ∀ i, SubringIsHomogeneousOneData (A i)
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (iffMatrixOneApply (g₁ := g * j) (r₁ := r * j)).1 h; Fin.forall_fin_succ'.2 ⟨forallFinSuccInitMap j (Fin.init A) this.1, this.2⟩
theorem initLowMap : ∀ j (A : Fin j → matrixSymplecticGroup g R), (∀ i, SubringIsHomogeneousOneData (A i)) → SubringIsHomogeneousOneData (isPullbackSpec R j A)
  | 0, _, _ => matrixEqZero_4 R _ _
  | j + 1, A, h => (iffMatrixOneApply (g₁ := g * j) (r₁ := 0) (r := 0)).2 ⟨initLowMap j (Fin.init A) fun _ => h _, h _⟩
theorem lowIdentity_28 (c : R) : ∀ j (A : Fin j → matrixSymplecticGroup (g + r) R), (∀ k, submoduleInProof_8 R j A *ᵥ low R (g * j) k = c • low R (g * j) k) →
    ∀ i k, A i *ᵥ low R g k = c • low R g k
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (lowIff_2 (g₁ := g * j) (r₁ := r * j) c).1 h; Fin.forall_fin_succ'.2 ⟨lowIdentity_28 c j (Fin.init A) this.1, this.2⟩
theorem coeffMembershipIdentity_9 (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) : coeffMembership (rootMultiplicityEqD A B) = rootMultiplicityEqD (r₁ := 0) (r := 0) (coeffMembership A) (coeffMembership B) :=
  aEqB_2 (r₁ := 0) (r := 0) fun u v => by
    have ixImpl : ∀ u : idealMvPowerSeries_2 g₁ ⊕ idealMvPowerSeries_2 g, Sum.map (Fin.castAdd (n := g₁ + g) (r₁ + r)) (Fin.castAdd (n := g₁ + g) (r₁ + r)) (equivSumSumSumComm g₁ 0 g 0 u) =
        equivSumSumSumComm g₁ r₁ g r (Sum.map (Sum.map (Fin.castAdd r₁) (Fin.castAdd r₁)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
      rintro ((a | a) | (a | a))
      exacts [(congrArg _ ((inlIdentity_23 _).trans (congrArg Sum.inl (inlEqCastAdd (r₁ := 0) a)))).trans ((inlIdentity_23 _).trans (congrArg Sum.inl (inlEqCastAdd a))).symm,
        (congrArg _ ((inlEqInr _).trans (congrArg Sum.inr (inlEqCastAdd (r₁ := 0) a)))).trans ((inlEqInr _).trans (congrArg Sum.inr (inlEqCastAdd a))).symm,
        (congrArg _ ((inrEqInl _).trans (congrArg Sum.inl (inrEqCastAdd (r := 0) a)))).trans ((inrEqInl _).trans (congrArg Sum.inl (inrEqCastAdd a))).symm,
        (congrArg _ ((inrIdentity_12 _).trans (congrArg Sum.inr (inrEqCastAdd (r := 0) a)))).trans ((inrIdentity_12 _).trans (congrArg Sum.inr (inrEqCastAdd a))).symm]
    refine ((congrArg₂ (rootMultiplicityEqD A B) (ixImpl u) (ixImpl v)).trans ((fromBlocksIdentity_7 ..).trans ?_)).trans (fromBlocksIdentity_7 ..).symm
    rcases u with u | u <;> rcases v with v | v <;> rfl
theorem coeffMembershipIdentity_16 : ∀ j (A : Fin j → matrixSymplecticGroup (g + r) R), coeffMembership (submoduleInProof_8 R j A) = isPullbackSpec R j fun i => coeffMembership (A i)
  | 0, _ => matrixEqZero_4 R _ _
  | j + 1, A => (coeffMembershipIdentity_9 (submoduleInProof_8 R j (Fin.init A)) _).trans (congrArg (rootMultiplicityEqD (r₁ := 0) (r := 0) · _) (coeffMembershipIdentity_16 j _))
variable {S : Type} [CommRing S] {f : R → S} (h : f 0 = 0)
include h
theorem addIdentity_1094 : ∀ j (A : Fin j → matrixSymplecticGroup (g + r) R), (submoduleInProof_8 R j A).map f = submoduleInProof_8 S j fun i => (A i).map f
  | 0, _ => matrixEqZero_4 S _ _
  | j + 1, A => (surjectiveMapApplyEq f h (submoduleInProof_8 R j (Fin.init A)) _).trans (congrArg (rootMultiplicityEqD · _) (addIdentity_1094 j _))
theorem initToCGt : ∀ j (A : Fin j → matrixSymplecticGroup g R), (isPullbackSpec R j A).map f = isPullbackSpec S j fun i => (A i).map f
  | 0, _ => matrixEqZero_4 S _ _
  | j + 1, A => (surjectiveMapApplyEq (r₁ := 0) (r := 0) f h (isPullbackSpec R j (Fin.init A)) _).trans (congrArg (rootMultiplicityEqD (r₁ := 0) (r := 0) · _) (initToCGt j _))
end
theorem toCIdentity_26 (A : Fin j → matrixSymplecticGroup (g + r) ℚ) : toC (submoduleInProof_8 ℚ j A) = submoduleInProof_8 ℂ j fun i => toC (A i) := addIdentity_1094 Rat.cast_zero j A
theorem injectiveInProof_73 : ∀ j, Function.Injective (fromBlocksIdentity (g := g) (r := r) j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := fromBlocks_inj.1 ((reindex (elimBoxEq (g * j) (r * j) g r) _).injective h)
    aEqB_140 (injectiveInProof_73 j this.1) this.2.2.2
theorem initForallFinSuccMem : ∀ j (T : Fin j → Pt (g + r)), fromBlocksIdentity j T ∈ detEqUniv (g * j) (r * j) → ∀ i, T i ∈ detEqUniv g r
  | 0, _, _ => fun i => i.elim0
  | j + 1, T, h => have := (addIff_5 (fromBlocksIdentity j (Fin.init T)) _).1 h; Fin.forall_fin_succ'.2 ⟨initForallFinSuccMem j _ this.1, this.2⟩
theorem singleIdentity_118 {X : Type} [Ring X] (G : Fin j → X) (i : Fin j) (A : X) :
    G * Pi.single i A - Pi.single i A * G = Pi.single i (G i * A - A * G i) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]
theorem lieEqSubDep (T : Pt (g + r)) : lieInProof_2 ⊥ T = OptimalSubvarieties.subDep T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem mulMemIntegralBound_3 {𝔩 : Lie (g + r)} {T : Pt (g + r)} (o : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) : ∀ Z ∈ integralBound 𝔩, grImpl T * Z - Z * grImpl T ∈ integralBound 𝔩 :=
  show integralBound 𝔩 ≤ (integralBound 𝔩).comap (subringConditionYPairCondition.ad (grImpl T)) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact o.2.2 B b)

variable (a : MixedShimura.SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem initMulMembershipMem : ∀ j (T : Fin j → Pt (g + r)), (∀ i, T i ∈ detEqUniv g r) → grImpl (fromBlocksIdentity j T) = submoduleInProof_8 ℂ j fun i => grImpl (T i)
  | 0, _, _ => matrixEqZero_4 ℂ _ _
  | j + 1, T, h => (addIffEq a.l.extInProof_9 (fromBlocksIdentity j (Fin.init T)) _ (mulMembership_4 (j + 1) T h)).trans (congrArg (rootMultiplicityEqD · _) (initMulMembershipMem j _ fun _ => h _))
theorem zIdentity_22 : ∀ j, ∀ Z ∈ detEqUniv (g * j) (r * j), ∀ A, grImpl Z = submoduleInProof_8 ℂ j A → ∃ T, fromBlocksIdentity j T = Z
  | 0, _, _, _, _ => ⟨0, Matrix.ext fun i => i.elim0⟩
  | j + 1, Z, m, A, h => by
    obtain ⟨s, T, rfl⟩ := detEqFromCols (g₁ := g * j) (r₁ := r * j) a.l.extInProof_9 m h
    obtain ⟨T', rfl⟩ := zIdentity_22 j s ((addIff_5 s T).1 m).1 _ (aIdentity_17 ((addIffEq a.l.extInProof_9 s T m).symm.trans h)).1
    exact ⟨Fin.snoc T' T, congrArg₂ boundedDegreeMembership (congrArg _ (Fin.init_snoc ..)) (Fin.snoc_last ..)⟩
theorem detLog : ∃ 𝔨, ∀ Z, OptimalSubvarieties.IntegralIdentityLogCondition 𝔨 Z ↔ Z ∈ detEqUniv (g * j) (r * j) ∧ ∃ T, fromBlocksIdentity j T = Z := by
  obtain ⟨𝔭, h, h'⟩ := (a.l.extInProof_3 (g * j) (r * j)).2.1
  refine ⟨𝔭 ⊓ lieSubalgebraOfSubalgebra ℚ _ (submoduleInProof_8 ℚ j).range, fun Z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨A, e⟩ := (Submodule.span_le (p := LinearMap.range (submoduleInProof_8 ℂ j).toLinearMap)).2 (by
      rintro _ ⟨_, ⟨-, A, rfl⟩, rfl⟩
      exact ⟨_, (toCIdentity_26 A).symm⟩) o.2.2
    exact ⟨o.1, zIdentity_22 a j Z o.1 A e.symm⟩
  · rintro ⟨m, T, rfl⟩
    exact ⟨m, fun A u => (h A).1 u.1, toCMemIntegralBound.2 fun f => ⟨toCMemIntegralBound.1 (h' _ m).1.2.2 f, _,
      ((congrArg (Matrix.map · f) (initMulMembershipMem a j T (initForallFinSuccMem j T m))).trans (addIdentity_1094 f.map_zero j _)).symm⟩⟩
variable {T : Fin j → Pt (g + r)}
theorem ringHomBound {𝔩 : Lie (g * j + r * j)} (o : OptimalSubvarieties.SubSubmoduleCondition 𝔩 (fromBlocksIdentity j T)) (i : Fin j) :
    ∃ 𝔨, OptimalSubvarieties.SubSubmoduleCondition 𝔨 (T i) ∧ ∀ A, A ∈ integralBound 𝔨 ↔ submoduleInProof_8 ℂ j (Pi.single i A) ∈ integralBound 𝔩 := by
  let 𝔨 : Lie (g + r) :=
    { toSubmodule := 𝔩.toSubmodule.comap ((submoduleInProof_8 ℚ j).toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => matrixSymplecticGroup (g + r) ℚ) i)
      lie_mem' := fun {A B} u v => by
        have := 𝔩.lie_mem (x := submoduleInProof_8 ℚ j (Pi.single i A)) (y := submoduleInProof_8 ℚ j (Pi.single i B)) u v
        rwa [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, singleIdentity_118, Pi.single_eq_same] at this }
  have e : ∀ A, A ∈ integralBound 𝔨 ↔ submoduleInProof_8 ℂ j (Pi.single i A) ∈ integralBound 𝔩 := fun A => by
    rw [toCMemIntegralBound, toCMemIntegralBound]
    refine forall_congr' fun f => ?_
    rw [addIdentity_1094 f.map_zero, show (fun k => ((Pi.single i A : Fin j → _) k).map f) = Pi.single i (A.map f) from
      funext (Pi.apply_single (fun _ (v : matrixSymplecticGroup (g + r) ℂ) => v.map f) (fun _ => Matrix.map_zero _ f.map_zero) i A)]
    rfl
  have m := initForallFinSuccMem j T o.1
  refine ⟨𝔨, ⟨m i, fun A u => ?_, fun A u => (e _).2 ?_⟩, e⟩
  · obtain ⟨s, c, t⟩ := o.2.1 (submoduleInProof_8 ℚ j (Pi.single i A)) u
    exact ⟨by simpa only [Pi.single_eq_same] using forallFinSuccInitMap j _ s i, c, by simpa only [Pi.single_eq_same] using lowIdentity_28 c j _ t i⟩
  · have := mulMemIntegralBound_3 o _ ((e _).1 (Submodule.subset_span ⟨A, u, rfl⟩))
    rwa [initMulMembershipMem a j T m, ← map_mul, ← map_mul, ← map_sub, singleIdentity_118] at this
theorem addMemIntegralBound {𝔩 : Lie (g + r)} {T : Pt (g + r)} (o : OptimalSubvarieties.SubSubmoduleCondition 𝔩 T) {Z} (z : Z ∈ integralBound 𝔩) : (1 + I • grImpl T) * Z * (1 - I • grImpl T) ∈ integralBound 𝔩 := by
  obtain ⟨-, -, a3⟩ := subringConditionYPairCondition.matrixIdentity_332 a.l.extInProof_9 o.1
  have := sub_mem ((integralBound 𝔩).smul_mem I (mulMemIntegralBound_3 o Z z)) ((integralBound 𝔩).smul_mem (2 : ℂ)⁻¹ (mulMemIntegralBound_3 o _ (mulMemIntegralBound_3 o Z z)))
  generalize grImpl T = K at a3 this
  have a4Impl : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
  convert this using 1
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    I_mul_I, mul_assoc, a3, a4Impl, mul_neg]
  module
open MixedShimura.L (nonnegativeInProof nonnegativeIffMatrixDim nonnegativeInProof_2 normalizerValuationBound) in
theorem up {𝔩 : Lie (g + r)} (o : ∀ i, OptimalSubvarieties.SubSubmoduleCondition 𝔩 (T i)) (d : ∀ i k, grImpl (T i) - grImpl (T k) ∈ integralBound 𝔩) :
    OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.subDep (fromBlocksIdentity j T) ⊓ nonnegativeInProof _ _) (fromBlocksIdentity j T) ≤ (g + r) ^ 2 + ∑ i, OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ OptimalSubvarieties.subDep (T i) ⊓ nonnegativeInProof g r) (T i) := by
  have m := mulMembership_4 j T fun i => (o i).1
  have G := initMulMembershipMem a j T fun i => (o i).1
  have b := fun i => (a.l.extInProof_3 g r).2.2 _ (o i).1
  have n := fun i A u => (LieSubalgebra.mem_normalizer_iff 𝔩 A).1 (((b i).2.2.2.1 𝔩 (o i).2.1).1 (o i) u)
  let 𝔮 : Lie (g * j + r * j) :=
    { toSubmodule := (submoduleInProof_36 (fun i => (OptimalSubvarieties.subDep (T i)).toSubmodule) 𝔩.toSubmodule).map (submoduleInProof_8 ℚ j).toLinearMap
      lie_mem' := by
        rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩
        refine ⟨A * B - B * A, fun i => ⟨(OptimalSubvarieties.subDep (T i)).lie_mem (u i).1 (v i).1, fun k => ?_⟩, by
          simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, Ring.lie_def]⟩
        convert 𝔩.sub_mem (n k _ (u k).1 _ ((v i).2 k)) (n i _ (v i).1 _ ((u i).2 k)) using 1
        simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, LieSubalgebra.mem_toSubmodule]
        congr! 1
        noncomm_ring }
  have k1Impl : OptimalSubvarieties.subDep (fromBlocksIdentity j T) ≤ 𝔮 := sInf_le (toCMemIntegralBound.2 fun f => ⟨fun i => (grImpl (T i)).map f, fun i => ⟨toCMemIntegralBound.1 (b i).1.2.2 f, fun k =>
    Matrix.map_sub f f.map_sub _ _ ▸ toCMemIntegralBound.1 (d i k) f⟩, by rw [G, addIdentity_1094 f.map_zero]; rfl⟩)
  have k2Impl : integralBound (OptimalSubvarieties.subDep (fromBlocksIdentity j T) ⊓ nonnegativeInProof _ _) ≤ (submoduleInProof_36 (fun i => integralBound (OptimalSubvarieties.subDep (T i) ⊓ nonnegativeInProof g r)) (integralBound 𝔩)).map (submoduleInProof_8 ℂ j).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, ⟨u, v⟩, rfl⟩
      obtain ⟨A, w, rfl⟩ := k1Impl u
      have z := injectiveInProof_124 j (((coeffMembershipIdentity_16 j A).symm.trans ((nonnegativeIffMatrixDim a).1 v).2).trans (map_zero _).symm)
      exact ⟨_, fun i => ⟨Submodule.subset_span ⟨_, ⟨(w i).1, (nonnegativeIffMatrixDim a).2 ⟨(b i).1.2.1 _ (w i).1, congrFun z i⟩⟩, rfl⟩, fun k =>
        Submodule.subset_span ⟨_, (w i).2 k, Matrix.map_sub _ Rat.cast_sub _ _⟩⟩, (toCIdentity_26 A).symm⟩)
  have N := normalizerValuationBound a ((((a.l.extInProof_3 _ _).2.2 _ m).1).inlEqMvPolynomial a.l) (nonnegativeInProof_2 a m)
  have p := fun i => proj (subringConditionYPairCondition.matrixIdentity_332 a.l.extInProof_9 (o i).1).1 (subringConditionYPairCondition.matrixIdentity_332 a.l.extInProof_9 (o i).1).2.1
  have P : ∀ A, (1 + I • grImpl (fromBlocksIdentity j T)) * submoduleInProof_8 ℂ j A * (1 - I • grImpl (fromBlocksIdentity j T)) =
      submoduleInProof_8 ℂ j fun i => (1 + I • grImpl (T i)) * A i * (1 - I • grImpl (T i)) := fun A => by
    rw [G, ← map_one (submoduleInProof_8 ℂ j), ← map_smul, ← map_add, ← map_sub, ← map_mul, ← map_mul]; rfl
  have f4 : (4 : ℂ) ≠ 0 := by norm_num
  have := finrankBound_79 ((integralBound (OptimalSubvarieties.subDep (fromBlocksIdentity j T) ⊓ nonnegativeInProof _ _)).comap (submoduleInProof_8 ℂ j).toLinearMap) (ev (fromBlocksIdentity j T) ∘ₗ (submoduleInProof_8 ℂ j).toLinearMap)
    (fun i => ev (T i) ∘ₗ LinearMap.proj i) (fun i => evalEqCoeff (𝔩 ⊓ OptimalSubvarieties.subDep (T i) ⊓ nonnegativeInProof g r) (T i)) (fun A u => by
      have := (proj (subringConditionYPairCondition.matrixIdentity_332 a.l.extInProof_9 m).1 (subringConditionYPairCondition.matrixIdentity_332 a.l.extInProof_9 m).2.1 (submoduleInProof_8 ℂ j A)).1
      rw [P, show (fun i => (1 + I • grImpl (T i)) * A i * (1 - I • grImpl (T i))) = 0 from funext fun i => (p i _).2 (u i), map_zero,
        map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left f4) fun k A u z i => by
      obtain ⟨B, v, e⟩ := k2Impl (addMemIntegralBound a N u)
      obtain rfl := injectiveInProof_257 j (e.trans (P A))
      have w := (v i).2 k
      dsimp only at w
      rw [(p k (A k)).2 z, sub_zero] at w
      rw [integralBoundIdentity_3]
      refine ⟨_, Submodule.smul_mem _ (4 : ℂ)⁻¹ (toCMemIntegralBound.2 fun f => ⟨⟨toCMemIntegralBound.1 w f, (toCMemIntegralBound.1 (v i).1 f).1⟩, (toCMemIntegralBound.1 (v i).1 f).2⟩), ?_⟩
      rw [map_smul, (p i _).1, inv_smul_smul₀ f4]; rfl
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_le (k2Impl.trans LinearMap.map_le_range), ← integralBoundIdentity_3, finrank_matrix, finrank_self,
    Fintype.card_fin, mul_one, ← sq] at this
theorem coeffMembershipOfRealGt (m : ∀ i, T i ∈ detEqUniv g r) : ofRealIdentity (rankLeMinpoly (fromBlocksIdentity j T)) = isPullbackSpec ℝ j fun i => ofRealIdentity (rankLeMinpoly (T i)) := by
  have e : ∀ g r, ∀ T ∈ detEqUniv g r, coeffMembership (grImpl T) = (ofRealIdentity (rankLeMinpoly T)).map ofReal := fun g r T h => by
    rw [(a.l.extInProof_9 g r T h).2.2.1]
    exact ((a.l.extInProof_7 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1
  refine Matrix.map_injective ofReal_injective ?_
  dsimp only
  rw [← e _ _ _ (mulMembership_4 j T m), initMulMembershipMem a j T m, coeffMembershipIdentity_16, initToCGt ofReal_zero]
  exact congrArg _ (funext fun i => e _ _ _ (m i))
end MixedShimuraBounds.B
