import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel.Eq
open Matrix Complex PureShimura
open SiegelModularVarieties (matrixSymplecticGroup Pt submoduleAddSubmonoid derivationInProof SubringIsHomogeneousOneData)
open OptimalSubvarieties (detEqUniv analyticAtIdentity integralBound toC detNeAlgebraMap subringInProof_9 subalgebraInProof_3 e3Impl detEqFromCols)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {T : Pt (g + r)} {μ μ' : MatrixMvPolynomialCondition n ℂ}

theorem castIdentity_11 (K : Type) [Field K] [CharZero K] (x : MatrixMvPolynomialCondition n ℚ) : finrankLeMinpoly ρ K (fun i => (x i : K)) = (ρ x).map Rat.cast := by
  rw [show ρ x = ∑ i, x i • ρ (Pi.single i 1) from (congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul])]
  ext i j
  simp [finrankLeMinpoly, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem toCIdentity (A B : matrixSymplecticGroup (g + r) ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem castEqToC {p} {γ : FlipCondition n ℤ} (h : AdImpl ρ ℚ p (γ.map Int.cast)) (μ : MatrixMvPolynomialCondition n ℂ) :
    finrankLeMinpoly ρ ℂ (γ.map Int.cast *ᵥ μ) * toC p = toC p * finrankLeMinpoly ρ ℂ μ := by
  have q : ∀ x, finrankLeMinpoly ρ ℚ x = ρ x := fun x => castIdentity_11 ℚ x
  have k : ∀ x : MatrixMvPolynomialCondition n ℚ, finrankLeMinpoly ρ ℂ (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) * toC p = toC p * finrankLeMinpoly ρ ℂ fun i => (x i : ℂ) := fun x => by
    rw [show (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) = fun i => (((γ.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℚ) : ℂ) from
      funext fun i => by simp [mulVec, dotProduct], castIdentity_11, castIdentity_11]
    have := congrArg toC (h.2.2 x)
    rwa [q, q, toCIdentity, toCIdentity] at this
  rw [pi_eq_sum_univ' μ]
  simp only [mulVec_sum, map_sum, Matrix.sum_mul, Matrix.mul_sum, mulVec_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show (Pi.single i 1 : MatrixMvPolynomialCondition n ℂ) = fun j => (((Pi.single i 1 : MatrixMvPolynomialCondition n ℚ) j : ℚ) : ℂ) from funext fun j => by
    simp only [Pi.single_apply]; split_ifs <;> simp]
  exact k _
theorem submoduleEqIntegralBound {U : Set (MatrixMvPolynomialCondition n ℚ)} {𝔥 : SiegelModularVarieties.Lie (g + r)} (h : (𝔥 : Set (matrixSymplecticGroup (g + r) ℚ)) = ρ '' U) :
    integralBound 𝔥 = (OptimalSubvarieties.submoduleInProof_88 ℂ U).map (finrankLeMinpoly ρ ℂ) := by
  rw [OptimalSubvarieties.submoduleInProof_88, Submodule.map_span, OptimalSubvarieties.integralBound, h, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => (castIdentity_11 ℂ x).symm)
theorem i2Impl : (2 * I : ℂ) ≠ 0 := by simp
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem relativeInequalityAtArithmetic {β : submoduleAddSubmonoid (g + r)} (i : OptimalSubvarieties.baseVarInProof β) {γ : FlipCondition n ℤ} (h : AdImpl ρ ℚ (derivationInProof β.1) (γ.map Int.cast)) (u : ComplexStructureMatchesParam ρ T μ) :
    ComplexStructureMatchesParam ρ (SiegelModularVarieties.arithmeticActionImpl β.1 T) (γ.map Int.cast *ᵥ μ) := by
  have d : IsUnit (toC (derivationInProof β.1)).det := isUnit_det_of_right_inverse (B := toC (derivationInProof β⁻¹.1)) (by
    rw [← toCIdentity, ← OptimalSubvarieties.mulIdentity_12, mul_inv_cancel]; simp [toC, derivationInProof])
  refine ⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l i u.1, ?_⟩
  rw [(a.G.f.coeffX (g + r)).1, ((a.l.extInProof_9 g r T u.1).2.2.2 _ ((a.l.extInProof_10 g r).2.2.1 β i).1).2.1, u.2, Matrix.mul_smul, Matrix.smul_mul,
    ← castEqToC h, mul_nonsing_inv_cancel_right _ _ d]
theorem mulEqAdd_87 (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm) (hT : T ∈ detEqUniv g r) (sp : SubringIsHomogeneousOneData (OptimalSubvarieties.matrixInProof_12 (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly T)))) {Y} (y : Y ∈ integralBound (detNeAlgebraMap g 𝔲)) :
    Y * OptimalSubvarieties.grImpl T - OptimalSubvarieties.grImpl T * Y = (2 * I) • Y ∧ ∃ T' ∈ detEqUniv g r, OptimalSubvarieties.grImpl T' = OptimalSubvarieties.grImpl T + Y := by
  obtain ⟨a1, -, a3, -⟩ := a.l.extInProof_7 g r
  have z : ∀ t (S S' : subalgebraInProof_3 r ℂ), analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S + t • analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S' = analyticAtIdentity 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, b1Impl, rfl⟩ : ∃ S : subalgebraInProof_3 r ℂ, S.IsSymm ∧ Y = analyticAtIdentity 0 0 0 S := by
    induction y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (subIsSymm S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
        simp [toC, analyticAtIdentity, detEqFromCols]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (a.l.extInProof_8 g r).2.1 (OptimalSubvarieties.rankLeMinpoly T) hT.2 (OptimalSubvarieties.morGt T) _ (((a.l.extInProof_8 g r).1 T hT).2.1.add (b1Impl.smul (-I / 2)))
  have k := fun c a v S' => (a1 ℂ c 0 1 a 0 v 0 S' S).1
  simp only [one_smul, mul_zero, smul_zero, add_zero] at k
  refine ⟨?_, _, c1, ?_⟩
  · have := z (2 * I) 0 S
    rw [z0, zero_add, zero_add] at this
    rw [(a.l.extInProof_9 g r T hT).2.2.1, (a1 ℂ 0 I 0 0 _ 0 _ S _).2.2.2.2 (by simp [SubringIsHomogeneousOneData]) sp, this]
    simp only [OptimalSubvarieties.bkImpl, Matrix.zero_mul, Matrix.mul_zero, mul_zero, sub_self, smul_zero, zero_smul, add_zero, sub_zero, zero_add, transpose_zero]
  · rw [(a.l.extInProof_9 g r _ c1).2.2.1, c2, c3Impl, ofNatCond, (a.l.extInProof_9 g r T hT).2.2.1, k, smul_add, smul_smul,
      show 2 * I * (-I / 2) = 1 by linear_combination (-1 : ℂ) * I_sq, one_smul, add_sub_right_comm]

theorem aevalNeEval (toAffinePoint : PrimeMatrixCondition) (pt : FamIsAlgClosedCondition) : CharZeroIsAlgClosedCondition_11 := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ M _ _ Γ _ im => by
  obtain ⟨inj, coeffIffRange, colIdentity, -⟩ := toAffinePoint n g r 𝔲 D ρ P ℂ
  have starEqSub : ∀ 𝔥 : SiegelModularVarieties.Lie (g + r), (∀ A ∈ 𝔥, OptimalSubvarieties.LowLieCondition A) → ∀ U : CoeffConstantZeroCondition n, (∀ x, x ∈ U ↔ ρ x ∈ 𝔥) → (𝔥 : Set (matrixSymplecticGroup (g + r) ℚ)) = ρ '' U :=
    fun 𝔥 p U e => Set.ext fun A => ⟨fun m => let ⟨x, u⟩ := (P.mulMemLinearMap A).1 (p A m); ⟨x, (e x).2 (u ▸ m), u⟩, fun ⟨x, u, v⟩ => v ▸ (e x).1 u⟩
  have u0 := starEqSub _ (((a.l.extInProof_3 g r).2.2 _ h₀.1).2.2.2.2.2 𝔲 P.u.1).2.1.2.1 _ P.u.2
  have submoduleInProof_54 := fun T μ (h : ComplexStructureMatchesParam ρ T μ) Y => mulEqAdd_87 (Y := Y) a P.u.1 h.1 (by
    obtain ⟨c, b, v, S, u, -, e⟩ := (coeffIffRange _).1 ⟨_, (map_smul _ _ _).trans h.2.symm⟩
    rw [(a.l.extInProof_9 g r T h.1).2.2.1] at e
    rwa [((((a.l.extInProof_7 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1).1 e).2.1])
  have st : ∀ T μ, ComplexStructureMatchesParam ρ T μ → ∀ s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ)), ∀ γ : FlipCondition n ℂ, (γ * (1 + ad D.L ℂ s)) *ᵥ μ = γ *ᵥ (μ + s) :=
    fun T μ h s m γ => by
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, show ad D.L ℂ s *ᵥ μ = s from inj (smul_right_injective _ i2Impl (by
        show (2 * I) • _ = (2 * I) • _
        rw [colIdentity, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.2]
        exact (submoduleInProof_54 T μ h _ ((submoduleEqIntegralBound u0).ge ⟨s, m, rfl⟩)).1))]
  have e1 : ∀ T μ μ', ComplexStructureMatchesParam ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T), ComplexStructureMatchesParam ρ T' μ') := fun T μ μ' h => by
    constructor
    · rintro ⟨γ, m, s, m', rfl⟩
      obtain ⟨β, b1Impl, b2Impl⟩ := im.1 γ m
      have y := Submodule.smul_mem _ (2 * I) ((submoduleEqIntegralBound u0).ge ⟨s, m', rfl⟩)
      obtain ⟨T₁, t1, t2⟩ := (submoduleInProof_54 T μ h _ y).2
      rw [st T μ h s m']
      exact ⟨_, ⟨β, b1Impl, T₁, ⟨t1, by rwa [t2, add_sub_cancel_left]⟩, rfl⟩,
        relativeInequalityAtArithmetic a (OptimalSubvarieties.baseVarInProof_2 a.l b1Impl) b2Impl ⟨t1, by rw [t2, h.2, map_add, smul_add]⟩⟩
    · rintro ⟨_, ⟨β, m, T₁, w, rfl⟩, h'⟩
      obtain ⟨γ, b1Impl, b2Impl⟩ := im.2 β m
      obtain ⟨s, m', e⟩ := (submoduleEqIntegralBound u0).le (Submodule.smul_mem _ (2 * I)⁻¹ w.2)
      refine ⟨γ, b1Impl, s, m', ?_⟩
      rw [st T μ h s m']
      exact inj (smul_right_injective _ i2Impl (h'.2.symm.trans (relativeInequalityAtArithmetic a (OptimalSubvarieties.baseVarInProof_2 a.l m) b2Impl
        ⟨w.1, by rw [map_add, smul_add, ← h.2, e, smul_inv_smul₀ i2Impl, add_sub_cancel]⟩).2))
  have zilberPinkConjectureEqToL : ∀ (𝔥 : SiegelModularVarieties.Lie (g + r)) (U : CoeffConstantZeroCondition n), (𝔥 : Set (matrixSymplecticGroup (g + r) ℚ)) = ρ '' U → (∀ μ ∈ existsSurjectiveMapRingHom D μ₀ U, ∃ T, ComplexStructureMatchesParam ρ T μ ∧ OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T) ∧
      ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T → ∃ μ ∈ existsSurjectiveMapRingHom D μ₀ U, ComplexStructureMatchesParam ρ T μ := fun 𝔥 U e => ⟨fun μ m =>
    (((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).1 m.1).imp fun T h => ⟨h, h.1, fun A u => (P.mulMemLinearMap A).2 ((e.le u).imp fun _ v => v.2),
      h.2 ▸ Submodule.smul_mem _ _ ((submoduleEqIntegralBound e).ge ⟨μ, m.2, rfl⟩)⟩, fun T h => by
    obtain ⟨μ, m, v⟩ := (submoduleEqIntegralBound e).le (Submodule.smul_mem _ (2 * I)⁻¹ h.2.2)
    have : ComplexStructureMatchesParam ρ T μ := ⟨h.1, by rw [v, smul_inv_smul₀ i2Impl]⟩
    exact ⟨μ, ⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, this⟩, m⟩, this⟩⟩
  have e2 : ∀ (𝔥 : SiegelModularVarieties.Lie (g + r)) (U : CoeffConstantZeroCondition n), (𝔥 : Set (matrixSymplecticGroup (g + r) ℚ)) = ρ '' U → ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T → detNeAlgebraMap g 𝔲 ≤ 𝔥 →
      OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) (existsSurjectiveMapRingHom D μ₀ U) = {μ | ∃ T' ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔥 T), ComplexStructureMatchesParam ρ T' μ} := fun 𝔥 U e T h u =>
    Set.ext fun μ' => ⟨fun ⟨μ, m, v⟩ => let ⟨T₁, t1, t2⟩ := (zilberPinkConjectureEqToL 𝔥 U e).1 μ m
      ((e1 T₁ μ μ' t1).1 v).imp fun _ w => ⟨OptimalSubvarieties.lieSubset _ ((OptimalSubvarieties.submoduleSubmoduleInclusion u _).trans (h.matrixIdentity_28 t2).le) w.1, w.2⟩,
      fun ⟨T', ⟨β, m, T₁, w, v⟩, h'⟩ => let ⟨μ, t1, t2⟩ := (zilberPinkConjectureEqToL 𝔥 U e).2 T₁ (h.submoduleSubmoduleIff.1 w)
        ⟨μ, t1, (e1 T₁ μ μ' t2).2 ⟨T', ⟨β, m, T₁, OptimalSubvarieties.yMemSubmoduleSubmodule _ w.1, v⟩, h'⟩⟩⟩
  refine ⟨e1, fun S' => ⟨?_, ?_⟩⟩
  · rintro ⟨U, s, u, ⟨μ, m⟩, rfl⟩
    obtain ⟨𝔥, e⟩ : ∃ 𝔥 : SiegelModularVarieties.Lie (g + r), (𝔥 : Set (matrixSymplecticGroup (g + r) ℚ)) = ρ '' U := ⟨⟨U.map ρ, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, s x hx y hy, P.colIdentity x y⟩⟩, rfl⟩
    obtain ⟨T, -, h⟩ := (zilberPinkConjectureEqToL 𝔥 U e).1 μ m
    have le : detNeAlgebraMap g 𝔲 ≤ 𝔥 := fun A v => e.ge (Set.image_mono u (u0.le v))
    exact ⟨𝔥, T, h, le, e2 𝔥 U e T h le⟩
  · rintro ⟨𝔥, T, h, u, rfl⟩
    have e := starEqSub 𝔥 h.2.1 (𝔥.toSubmodule.comap ρ) fun _ => Iff.rfl
    exact ⟨_, fun x m y m' => show ρ _ ∈ 𝔥 from P.colIdentity x y ▸ 𝔥.lie_mem m m', fun x m => u ((P.u.2 x).1 m),
      ((zilberPinkConjectureEqToL 𝔥 _ e).2 T h).imp fun _ v => v.1, (e2 𝔥 _ e T h u).symm⟩

end MixedShimura.SiegelModel.Eq
