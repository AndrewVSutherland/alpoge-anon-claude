import P.MixedShimuraVarieties.LieAlgebraLifts.IffMulVecLin
import P.MixedShimuraVarieties.MixedSiegelBounds.ToColsToBlocksFromBlocks
import P.MixedShimuraVarieties.CutOutByForms.ToRowsToR

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix Complex PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition PureShimura.AdelicGaloisAction.arithmeticActionSubring OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory SubmoduleFinAttributeCandData
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 SubringIsHomogeneousOneData submoduleAddSubmonoid pNeEval)
open OptimalSubvarieties (rootMultiplicityEqD boundedDegreeMembership coeffMembership LowLieCondition low detEqUniv rankLeMinpoly)
open OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3 (addIdentity_98 subIdentity_20 matrixSmulApplyEq iffMatrixOneApply lowIff_2 aIdentity_17)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem coeffMembershipIdentity_9 {R : Type} [CommRing R] (A B : matrixSymplecticGroup (g + r) R) : coeffMembership (rootMultiplicityEqD A B) = psImpl g R (coeffMembership A, coeffMembership B) := aIdentity_99 fun u v => by
  have ixImpl : ∀ u, Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (OptimalSubvarieties.e3Impl g g u) = equivSumSumSumComm g r g r
      (Sum.map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
    rintro ((a | a) | (a | a)) <;> simp [OptimalSubvarieties.e3Impl, inlIdentity_23, inlEqInr, inrEqInl, inrIdentity_12]
  rw [coeffMembership, submatrix_apply, ixImpl, ixImpl, fromBlocksIdentity_7]
  rcases u with u | u <;> rcases v with v | v <;> rfl
def addIdentityAddZero (R : Type) [CommRing R] : matrixSymplecticGroup (g + r) R →ₗ[R] matrixSymplecticGroup ((g + g) + (r + r)) R :=
  ⟨⟨rootMultiplicityEqD 0, fun A B => by rw [addIdentity_98, add_zero]⟩, fun c A => by rw [matrixSmulApplyEq, smul_zero]; rfl⟩
def toLinearMapMapLie : matrixSymplecticGroup (g + r) ℚ →ₗ⁅ℚ⁆ matrixSymplecticGroup ((g + g) + (r + r)) ℚ where
  toLinearMap := addIdentityAddZero ℚ
  map_lie' {A B} := show rootMultiplicityEqD 0 (A * B - B * A) = rootMultiplicityEqD 0 A * rootMultiplicityEqD 0 B - rootMultiplicityEqD 0 B * rootMultiplicityEqD 0 A by
    rw [mulIdentity_100, mulIdentity_100, subIdentity_20, sub_self]
theorem toCIdentity_23 (A : matrixSymplecticGroup (g + r) ℚ) : OptimalSubvarieties.toC (toLinearMapMapLie A) = rootMultiplicityEqD 0 (OptimalSubvarieties.toC A) :=
  (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCIdentity_7 0 A).trans (congrArg (rootMultiplicityEqD · _) (Matrix.map_zero _ Rat.cast_zero))
theorem integralBoundIdentity_7 (𝔩 : SiegelModularVarieties.Lie (g + r)) : OptimalSubvarieties.integralBound (𝔩.map toLinearMapMapLie) = (OptimalSubvarieties.integralBound 𝔩).map (addIdentityAddZero ℂ) := by
  rw [OptimalSubvarieties.integralBound, OptimalSubvarieties.integralBound, Submodule.map_span, Set.image_image]
  exact congrArg _ ((Set.image_image _ _ _).trans (Set.image_congr' toCIdentity_23))
theorem minpolyIdentityIdentity_12 (𝔩 : SiegelModularVarieties.Lie (g + r)) (s T : Pt (g + r)) : OptimalSubvarieties.minpolyIdentity (𝔩.map toLinearMapMapLie) (boundedDegreeMembership s T) = OptimalSubvarieties.minpolyIdentity 𝔩 T := by
  let β : Pt (g + r) →ₗ[ℂ] Pt ((g + g) + (r + r)) := (reindexLinearEquiv ℂ ℂ (OptimalSubvarieties.elimBoxEq g r g r) (OptimalSubvarieties.elimBoxEq g r g r)).toLinearMap ∘ₗ
    ⟨⟨fun Δ => fromBlocks 0 0 0 Δ, fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
  have : OptimalSubvarieties.evalEqCoeff (𝔩.map toLinearMapMapLie) (boundedDegreeMembership s T) = (OptimalSubvarieties.evalEqCoeff 𝔩 T).map β := by
    rw [OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.integralBoundIdentity_3, OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.integralBoundIdentity_3, integralBoundIdentity_7, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.negEqOfAddEqZeroRightAddNegCancelEq s T))
  exact (congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) this).trans (Submodule.equivMapOfInjective β
    (fun _ _ h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) _).finrank_eq.symm
theorem lowIdentity_21 {A B : matrixSymplecticGroup (g + r) ℚ} (a : LowLieCondition A) (b : LowLieCondition B) :
    SubringIsHomogeneousOneData (A * B - B * A) ∧ ∀ j, (A * B - B * A) *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j := ⟨transposeSubTransposeMul a.1 b.1, fun j => by
  obtain ⟨-, c, a⟩ := a
  obtain ⟨-, d, b⟩ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self, zero_smul]⟩
def lieInProof_96 (g r : ℕ) : SiegelModularVarieties.Lie (g + r) where
  carrier := {A | SubringIsHomogeneousOneData A ∧ ∀ j, A *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j}
  zero_mem' := ⟨(submoduleInProof_150 _ ℚ).zero_mem, fun j => by rw [zero_mulVec, zero_smul]⟩
  add_mem' a b := ⟨(submoduleInProof_150 _ ℚ).add_mem a.1 b.1, fun j => by rw [add_mulVec, a.2, b.2, zero_smul, add_zero]⟩
  smul_mem' c _ a := ⟨(submoduleInProof_150 _ ℚ).smul_mem c a.1, fun j => by rw [smul_mulVec, a.2, zero_smul, smul_zero]⟩
  lie_mem' a b := lowIdentity_21 ⟨a.1, 0, a.2⟩ ⟨b.1, 0, b.2⟩
theorem submoduleZeroMem_4 {A : matrixSymplecticGroup (g + r) ℚ} (a : A ∈ lieInProof_96 g r) : LowLieCondition (toLinearMapMapLie A) :=
  ⟨iffMatrixOneApply.2 ⟨(submoduleInProof_150 _ ℚ).zero_mem, a.1⟩, 0, (lowIff_2 0).2 ⟨(lieInProof_96 g r).zero_mem.2, a.2⟩⟩
theorem filterMembership (B : SubmoduleFinAttributeCandData g) {x : B.P r} (m : x.1 ∈ detEqUniv g r) : B.filterInProof_4 x ∈ B.E.X ↔ x.2 ∈ B.D.X :=
  (B.prodIdentity_2.2.1 _ _).trans (and_iff_right (B.singleIdentity_6.2.2.2.2.1.1 m.2))
theorem submoduleIffCoeffMembership {B : SubmoduleFinAttributeCandData g} {𝔩 : SiegelModularVarieties.Lie (g + r)} {a : MatrixMvPolynomialCondition B.E.n ℚ} :
    a ∈ Submodule.span ℚ {a : MatrixMvPolynomialCondition B.E.n ℚ | ∃ A ∈ 𝔩, coeffMembership A = B.ρ fun i => a (B.e (.inl i))} ↔
      ∃ A ∈ 𝔩, coeffMembership A = B.ρ fun i => a (B.e (.inl i)) := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem a h => exact h
  | zero => exact ⟨0, zero_mem _, (map_zero B.ρ).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨A, u, v⟩ := h
    obtain ⟨A', u', v'⟩ := h'
    exact ⟨A + A', add_mem u u', (congrArg₂ (· + ·) v v').trans (map_add B.ρ _ _).symm⟩
  | smul c a _ h =>
    obtain ⟨A, u, v⟩ := h
    exact ⟨c • A, 𝔩.smul_mem c u, (congrArg (c • ·) v).trans (map_smul B.ρ _ _).symm⟩, fun h => Submodule.subset_span h⟩

variable (l : OptimalSubvarieties.submoduleFrame)
include l
theorem lieSubalgebraIffCoeffMembership {A : matrixSymplecticGroup (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : matrixSymplecticGroup (g + r) ℚ | LowLieCondition A ∧ coeffMembership A = 0} ↔ LowLieCondition A ∧ coeffMembership A = 0 := by
  obtain ⟨𝔭, h, -⟩ := (l.extInProof_3 g r).2.1
  have q := (l.extInProof_7 g r).1 ℚ
  let W : SiegelModularVarieties.Lie (g + r) :=
    { carrier := {A | LowLieCondition A ∧ coeffMembership A = 0}
      zero_mem' := ⟨(h _).1 (zero_mem _), rfl⟩
      add_mem' := fun a b => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), (congrArg₂ (· + ·) a.2 b.2).trans (add_zero _)⟩
      smul_mem' := fun c _ a => ⟨(h _).1 (𝔭.smul_mem c ((h _).2 a.1)), (congrArg (c • ·) a.2).trans (smul_zero _)⟩
      lie_mem' := fun {A B} a b => ⟨(h _).1 (𝔭.lie_mem ((h _).2 a.1) ((h _).2 b.1)), by
        obtain ⟨⟨s, c, t⟩, u⟩ := a
        obtain ⟨⟨s', c', t'⟩, -⟩ := b
        obtain ⟨a, v, S, z, -, rfl⟩ := ((l.extInProof_7 g r).2.1 ℚ A (-c)).1 ⟨s, fun j => by rw [neg_neg, t]⟩
        obtain ⟨a', v', S', z', -, rfl⟩ := ((l.extInProof_7 g r).2.1 ℚ B (-c')).1 ⟨s', fun j => by rw [neg_neg, t']⟩
        rw [(q _ 0 0 _ 0 _ 0 _ 0).2.2.1] at u
        rw [Ring.lie_def, (q _ _ 0 _ _ _ _ _ _).2.2.2.2 z z', (q _ 0 0 _ 0 _ 0 _ 0).2.2.1, u, mul_zero, zero_mul, sub_self]⟩ }
  exact ⟨fun m => (LieSubalgebra.lieSpan_le (K := W)).2 subset_rfl m, fun m => LieSubalgebra.subset_lieSpan m⟩
theorem lieMemSubmoduleSubmodule {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : OptimalSubvarieties.SubSubmoduleCondition (lieInProof_96 g r) T ∧ ∀ T' ∈ detEqUniv g r, T' ∈ OptimalSubvarieties.submoduleSubmodule (lieInProof_96 g r) T := by
  have a := fun T h => ((l.extInProof_3 g r).2.2 T h).1
  refine ⟨(((l.extInProof_3 g r).2.2 T h).2.2.2.1 (lieInProof_96 g r) fun A a => ⟨a.1, 0, a.2⟩).2 fun A u => (LieSubalgebra.mem_normalizer_iff _ _).2
    fun B b => lowIdentity_21 ((a T h).2.1 A u) ⟨b.1, 0, b.2⟩, fun T' h' => ⟨h', OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.2 fun f => ?_⟩⟩
  have s := fun T h => ((a T h).2.1 _ (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 (a T h).2.2 f)).1
  have e : ∀ T ∈ detEqUniv g r, ∀ j, (OptimalSubvarieties.grImpl T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT j =>
    (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.lowIffInl _ _ j).2 fun y => by
      rw [Matrix.map_apply, (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.lowIffInl _ _ j).1 ((((l.extInProof_9 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
  rw [Matrix.map_sub f f.map_sub]
  exact ⟨(submoduleInProof_150 _ ℚ).sub_mem (s _ h') (s _ h), fun j => by rw [sub_mulVec, e T h, e T' h', sub_self, zero_smul]⟩
theorem coeffMembershipEqOfReal {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : coeffMembership (OptimalSubvarieties.grImpl T) = (SiegelModularVarieties.ofRealIdentity (rankLeMinpoly T)).map ofReal := by
  rw [(l.extInProof_9 g r T h).2.2.1]
  exact ((l.extInProof_7 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1

variable {B B' : SubmoduleFinAttributeCandData g} {B₂ : SubmoduleFinAttributeCandData (g + g)} {E₂ : Dt} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.DsImpl.n → matrixSymplecticGroup g ℤ} {b' : Fin B'.DsImpl.n → matrixSymplecticGroup g ℤ} {b₂ : Fin B₂.DsImpl.n → matrixSymplecticGroup (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : matrixInProof_25 e e₂ b b' b₂ Λ)
include h
theorem matrixInProof_25.filterInProof_4 {x : B.P r} {x' : B'.P r} (m : x.1 ∈ detEqUniv g r) (m' : x'.1 ∈ detEqUniv g r) :
    B₂.filterInProof_4 (r := r + r) (boundedDegreeMembership x.1 x'.1, degreeOfEqMinpoly e x.2 x'.2) = Λ.map (Int.cast : ℤ → ℝ) *ᵥ elimBound_2 e₂ (B.filterInProof_4 x) (B'.filterInProof_4 x') := by
  have m₂ := (addIff_5 _ _).2 ⟨m, m'⟩
  have c : SiegelModularVarieties.ofRealIdentity (rankLeMinpoly (boundedDegreeMembership x.1 x'.1)) = psImpl g ℝ (SiegelModularVarieties.ofRealIdentity (rankLeMinpoly x.1), SiegelModularVarieties.ofRealIdentity (rankLeMinpoly x'.1)) := Matrix.map_injective ofReal_injective (by
    dsimp only
    rw [← coeffMembershipEqOfReal l m₂, addIffEq l.extInProof_9 _ _ m₂, coeffMembershipIdentity_9, coeffMembershipEqOfReal l m, coeffMembershipEqOfReal l m', matrixIff_4 _ ofReal_zero])
  rw [h.m₂.ofRealIdentity (rankLeMinpoly _) m₂.2, h.m.ofRealIdentity (rankLeMinpoly _) m.2, h.m'.ofRealIdentity (rankLeMinpoly _) m'.2, ← Prod.smul_mk, map_smul] at c
  exact (h.iff.2 ⟨smul_right_injective _ two_ne_zero c, rfl⟩).symm
theorem matrixInProof_25.castInProof_13 {y} (m : y ∈ E₂.X) : Λ.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ B₂.E.X := by
  obtain ⟨a, d, a', d', rfl⟩ := gEqInl (e₂ := e₂) y
  rw [elimBoundIff h.p₂, elimBoundIff B.prodIdentity_2, elimBoundIff B'.prodIdentity_2] at m
  obtain ⟨τ, t, rfl⟩ := h.m.bij.2.2 m.1.1
  obtain ⟨τ', t', rfl⟩ := h.m'.bij.2.2 m.2.1
  obtain ⟨u, v, -⟩ := (l.extInProof_8 g 0).2.1 τ t 0 0 isSymm_zero
  obtain ⟨u', v', -⟩ := (l.extInProof_8 g 0).2.1 τ' t' 0 0 isSymm_zero
  rw [← v, ← v']
  exact h.filterInProof_4 l (x := (_, d)) (x' := (_, d')) u u' ▸ (filterMembership B₂ ((addIff_5 _ _).2 ⟨u, u'⟩)).2 ((h.p.2.1 _ _).2 ⟨m.1.2, m.2.2⟩)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem matrixInProof_25.den (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : MatrixCondition_3) : ∃ c : ℕ, ∀ U N y, E₂.SubSubmoduleCondition U y → E₂.MatrixSubmoduleCondition U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.MatrixSubmoduleCondition (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨c, PP, hc, R⟩ := x.red E₂
  obtain ⟨a, ha⟩ := smImpl B₂.E
  choose C1 h1 using fun P : memPts E₂.n => LeAddOneMapMonoTheory.powBoundInProof_36 x.powBoundInProof_36 P hc
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : _ × _ => (Λ p.1 p.2).natAbs).bddAbove
  obtain ⟨k, hk⟩ := FiniteDimensionalMatrixCondition.isPullbackSpec ((C E₂.n * (C A * (C (PP.sup C1) * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, q⟩ := R y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction t o).1
  have s := FiniteDimensionalMatrixCondition.mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ N q o' (TorCondition.mulVecLinInProof t d)).1 (by gcongr; exact Finset.le_sup hP)
  obtain ⟨N', nb, totalDegreeIffEval⟩ := (ha _ (E₂.n * (A * (PP.sup C1 * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (FiniteDimensionalMatrixCondition.adjoinEqTop s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (TorCondition.castInProof _ _).symm, fun i => FiniteDimensionalMatrixCondition.valuationLePow (fun j => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hA ⟨(i, j), rfl⟩) v⟩))).1 _
    (h.evalIdentity.inlEqMvPolynomial (fun w => by rw [matrixCast_4, h.colIdentity]) (h.castInProof_13 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.subgroupEquiv_2 G.f.coefficientNormInProof_4 G.f.coeffX x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert TorCondition.mulVecLinInProof i totalDegreeIffEval using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (algebraMapIffMul γ⁻¹), show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity γ).2, one_mulVec]
theorem matrixInProof_25.ackMembership (ρ' : B'.ρ = rangeInclusion ℚ b') (ρ₂ : B₂.ρ = rangeInclusion ℚ b₂) {x : B.P r} (hx : x ∈ B.X r) {k : B'.L r} {x'} (o : SubSubmoduleCondition k x')
    (z : k.1 ≤ lieInProof_96 g r) : ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (boundedDegreeMembership x.1 z.1, degreeOfEqMinpoly e x.2 z.2)
      SubSubmoduleCondition k₂ (j x') ∧ submoduleSubmodule k₂ (j x') = j '' submoduleSubmodule k x' ∧ minpolyIdentity k₂ (j x') = minpolyIdentity k x' := by
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin B₂.E.n) (Fin B'.E.n) ℤ, ∀ (R : Type) [CommRing R] w,
      β.map (Int.cast : ℤ → R) *ᵥ w = Λ.map Int.cast *ᵥ elimBound_2 e₂ 0 w := ⟨Λ.submatrix id (e₂ ∘ .inr), fun R _ w => funext fun i => by
    simp [mulVec, dotProduct, ← e₂.sum_comp, elimBoundEqElim]⟩
  have evalIdentity : MatrixMulApplyCondition B'.E B₂.E (β.map Int.cast) := ⟨fun v w q => by
    rw [matrixCast_4, mulVecLin_apply, mulVecLin_apply, hβ, hβ] at q
    exact ((elimBoundIff_2 _ _ _ _).1 (h.inj q)).2, fun v w => by rw [hβ, hβ, hβ, ← h.colIdentity, elimBoundIdentity_2 h.p₂, mulVec_zero]⟩
  have valuationBound : ∀ z : B'.P r, z.1 ∈ detEqUniv g r → B'.filterInProof_4 z ∈ B'.E.X → B₂.filterInProof_4 (r := r + r) (boundedDegreeMembership x.1 z.1, degreeOfEqMinpoly e x.2 z.2) ∈ B₂.E.X := fun z u v =>
    (filterMembership B₂ ((addIff_5 _ _).2 ⟨hx.1, u⟩)).2 ((h.p.2.1 _ _).2 ⟨hx.2, (filterMembership B' u).1 v⟩)
  have pderivGt : ∀ w, ad B₂.E.L ℝ (B₂.filterInProof_4 (r := r + r) (boundedDegreeMembership x.1 x'.1, degreeOfEqMinpoly e x.2 x'.2)) *ᵥ (matrixInProof_4 (β.map Int.cast) *ᵥ w) =
      matrixInProof_4 (β.map Int.cast) *ᵥ (ad B'.E.L ℝ (B'.filterInProof_4 x') *ᵥ w) := fun w => by
    rw [matrixCast_4, hβ, hβ, h.filterInProof_4 l hx.1 o.1.1, ← h.colIdentity, elimBoundIdentity_2 h.p₂, mulVec_zero]
  have m₂ := (addIff_5 _ _).2 ⟨hx.1, o.1.1⟩
  have gb := @addIffEq g r g r l.extInProof_9
  refine ⟨(k.1.map toLinearMapMapLie, k.2.map (β.map Int.cast).mulVecLin), ⟨⟨m₂, ?_, ?_⟩, evalIdentity.inlEqMvPolynomial pderivGt (valuationBound _ o.1.1 o.2.1) o.2⟩,
    Set.Subset.antisymm ?_ ?_, congrArg₂ (· + ·) ((congrArg (OptimalSubvarieties.minpolyIdentity · _) (le_antisymm ?_ ?_)).trans (minpolyIdentityIdentity_12 _ _ _))
      ((congrArg (B₂.E.minpolyIdentity · _) (le_antisymm ?_ ?_)).trans (evalIdentity.minpolyIdentity pderivGt (valuationBound _ o.1.1 o.2.1)))⟩
  · rintro _ ⟨A, a, rfl⟩
    exact submoduleZeroMem_4 (z a)
  · rintro _ ⟨A, a, rfl⟩
    refine (integralBoundIdentity_7 _).ge ⟨_, o.1.2.2 A a, show rootMultiplicityEqD 0 _ = OptimalSubvarieties.grImpl (boundedDegreeMembership _ _) * OptimalSubvarieties.toC (toLinearMapMapLie A) - OptimalSubvarieties.toC (toLinearMapMapLie A) * OptimalSubvarieties.grImpl (boundedDegreeMembership _ _) from ?_⟩
    rw [gb _ _ m₂, toCIdentity_23, mulIdentity_100, mulIdentity_100, subIdentity_20, mul_zero, zero_mul, sub_self]
  · rintro ⟨Z, y⟩ ⟨⟨m, u⟩, v, w⟩
    obtain ⟨Y, a, c⟩ := (integralBoundIdentity_7 _).le u
    replace c : OptimalSubvarieties.grImpl Z = rootMultiplicityEqD (0 + OptimalSubvarieties.grImpl x.1) (Y + OptimalSubvarieties.grImpl x'.1) := by rw [← addIdentity_98, ← gb _ _ m₂]; exact (eq_sub_iff_add_eq.1 c).symm
    obtain ⟨s, T, rfl⟩ := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.detEqFromCols l.extInProof_9 m c
    obtain ⟨y, y', rfl⟩ := uEqElimBound e y
    obtain ⟨c1, c2⟩ := aIdentity_17 ((gb _ _ m).symm.trans c)
    obtain ⟨m1, prodEqMul⟩ := (addIff_5 _ _).1 m
    obtain rfl : s = x.1 := OptimalSubvarieties.ModelSequenceOfBlowupsCondition.injectiveLeCard (l.extInProof_9 g r _ m1).1 (l.extInProof_9 g r _ hx.1).1 (c1.trans (zero_add _))
    obtain ⟨t, ht, etaleLam⟩ := (submoduleIdentity_3 _).le w
    rw [matrixCast_4, mulVecLin_apply, hβ, h.filterInProof_4 l hx.1 o.1.1, ← inlIdentity_3 y, h.filterInProof_4 l (x := (x.1, y)) (x' := (T, y')) m1 prodEqMul, ← mulVec_sub, elimBoundIdentity_4] at etaleLam
    obtain ⟨d1, rfl⟩ := (elimBoundIff_2 _ _ _ _).1 (h.inj etaleLam)
    obtain rfl : y = x.2 := ((elimBoundIff_2 _ _ _ _).1 (sub_eq_zero.1 d1.symm)).2
    exact ⟨(T, y'), ⟨⟨prodEqMul, by rwa [c2, add_sub_cancel_right]⟩, (filterMembership B' prodEqMul).2 ((h.p.2.1 _ _).1 ((filterMembership B₂ m).1 v)).2, ht⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨m, u⟩, v, w⟩, rfl⟩
    have m' := (addIff_5 _ _).2 ⟨hx.1, m⟩
    refine ⟨⟨m', (integralBoundIdentity_7 _).ge ⟨_, u, show rootMultiplicityEqD 0 _ = OptimalSubvarieties.grImpl (boundedDegreeMembership _ _) - OptimalSubvarieties.grImpl (boundedDegreeMembership _ _) by rw [gb _ _ m', gb _ _ m₂, subIdentity_20, sub_self]⟩⟩,
      valuationBound y m v, (submoduleIdentity_3 _).ge ⟨_, w, ?_⟩⟩
    rw [matrixCast_4, mulVecLin_apply, hβ, h.filterInProof_4 l hx.1 o.1.1, h.filterInProof_4 l hx.1 m, ← mulVec_sub, elimBoundIdentity_4, sub_self]
  · rintro _ ⟨⟨A, a, rfl⟩, c⟩
    exact ⟨A, ⟨a, (lieSubalgebraIffCoeffMembership l).2 ⟨o.1.2.1 A a, congrArg Prod.snd (injectiveInProof_76
      (((coeffMembershipIdentity_9 0 A).symm.trans ((lieSubalgebraIffCoeffMembership l).1 c).2).trans (map_zero _).symm))⟩⟩, rfl⟩
  · rintro _ ⟨A, ⟨a, c⟩, rfl⟩
    exact ⟨⟨A, a, rfl⟩, (lieSubalgebraIffCoeffMembership l).2 ⟨submoduleZeroMem_4 (z a), (coeffMembershipIdentity_9 0 A).trans
      ((congrArg (fun C => psImpl g ℚ (0, C)) ((lieSubalgebraIffCoeffMembership l).1 c).2).trans (map_zero (psImpl g ℚ)))⟩⟩
  all_goals
    have grpOverEqSpan : ∀ (w : MatrixMvPolynomialCondition B'.E.n ℚ) (A : matrixSymplecticGroup (g + r) ℚ), (coeffMembership (toLinearMapMapLie A) = B₂.ρ fun i => (β.map Int.cast *ᵥ w) (B₂.e (.inl i))) ↔
        coeffMembership A = B'.ρ fun i => w (B'.e (.inl i)) := fun w A => by
      obtain ⟨a, d, rfl⟩ := uEqElimBound B'.e w
      obtain ⟨s, u, v⟩ := h.ex ℚ 0 0 a d
      rw [hβ, ← elimBoundEqZero (e := B.e), u, elimBoundEqX, elimBoundEqX, ρ', ρ₂, v, map_zero, show coeffMembership (toLinearMapMapLie A) = _ from coeffMembershipIdentity_9 0 A, injectiveInProof_76.eq_iff,
        Prod.mk.injEq]
      exact and_iff_right rfl
  · rintro _ ⟨⟨w, a, rfl⟩, c⟩
    obtain ⟨_, ⟨A, u, rfl⟩, v⟩ := submoduleIffCoeffMembership.1 c
    exact ⟨w, ⟨a, submoduleIffCoeffMembership.2 ⟨A, u, (grpOverEqSpan w A).1 v⟩⟩, rfl⟩
  · rintro _ ⟨w, ⟨a, c⟩, rfl⟩
    obtain ⟨A, u, v⟩ := submoduleIffCoeffMembership.1 c
    exact ⟨⟨w, a, rfl⟩, submoduleIffCoeffMembership.2 ⟨_, ⟨A, u, rfl⟩, (grpOverEqSpan w A).2 v⟩⟩
omit h l

theorem starIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (l1 : LieMinpolyIdentityCondition) : MeasurableSpaceMeasureCondition := by
  intro g r B B' B₂ e E₂ e₂ p p₂
  obtain ⟨b, -, m⟩ := rangeInclusionIdentity B.singleIdentity_6
  obtain ⟨b', ρ', m'⟩ := rangeInclusionIdentity B'.singleIdentity_6
  obtain ⟨b₂, ρ₂, m₂⟩ := rangeInclusionIdentity B₂.singleIdentity_6
  obtain ⟨Λ, h⟩ := existsMatrix_8 p p₂ m m' m₂
  obtain ⟨c, hc⟩ := h.den a.l a.G x y.smImpl
  refine ⟨fun z hz k z' o => ?_, c, fun G => ⟨_, hc G, fun 𝔥 z z' => and_congr_right fun u => ?_⟩⟩
  · obtain ⟨n, w⟩ := lieMemSubmoduleSubmodule a.l o.1.1
    obtain ⟨o', w', c1, c2⟩ := (((l1 g r B').2 k z').2 o).2.2.2 (lieInProof_96 g r, ⊤) ⟨n, o.2.1, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
    have s : submoduleSubmodule k z' ⊆ submoduleSubmodule (lieInProof_96 g r, ⊤) z' := fun t u => ⟨w _ u.1.1, u.2.1, yMemSubmodule⟩
    have := h.ackMembership a.l ρ' ρ₂ hz o' inf_le_right
    rwa [w', Set.inter_eq_left.2 s, c1.antisymm (c2.1 s)] at this
  · obtain ⟨m1, prodEqMul⟩ := (addIff_5 _ _).1 u.1
    refine and_congr ((filterMembership B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (filterMembership B m1) (filterMembership B' prodEqMul))).symm))
      (and_congr h.evalIdentity.intermediateFieldGt ?_)
    rw [h.filterInProof_4 a.l m1 prodEqMul, ← matrixCast_4]
    exact h.evalIdentity.zModIff
end MixedShimura.T
