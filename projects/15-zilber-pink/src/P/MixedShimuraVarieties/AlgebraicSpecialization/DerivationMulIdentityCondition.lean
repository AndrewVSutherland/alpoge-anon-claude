import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.MixedShimuraVarieties.MixedSiegelBounds.ToColsToBlocksFromBlocks
import P.MixedShimuraVarieties.CutOutByForms.ContainsSpecialLinearCharZero

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3
open Matrix Complex SiegelModularVarieties OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem lowIffSubmoduleSubmodule (h4 : DetMatrixCondition) (𝔮 𝔟 lieInProof_139 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, LowLieCondition A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : lieInProof_139 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)),
      (∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ lieInProof_139, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = rootMultiplicityEqD A A') ∧
      ∀ X, IntegralIdentityLogCondition 𝔥 X ↔ ∃ T T', X = boundedDegreeMembership T T' ∧ IntegralIdentityLogCondition 𝔮 T ∧ IntegralIdentityLogCondition lieInProof_139 T' ∧ T' ∈ submoduleSubmodule 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ lieInProof_139, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = rootMultiplicityEqD A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, addEqZero_6.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, a4Impl, rfl⟩ ⟨B, b1Impl, B', b2Impl, b3Impl, b4Impl, rfl⟩
        exact ⟨_, add_mem a1 b1Impl, _, add_mem a2 b2Impl, add_sub_add_comm A' B' A B ▸ add_mem a3 b3Impl,
          fun j => by rw [add_mulVec, add_mulVec, a4Impl, b4Impl], addIdentity_98 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, a4Impl, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, lieInProof_139.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, a4Impl], matrixSmulApplyEq ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, a4Impl, rfl⟩ ⟨B, b1Impl, B', b2Impl, b3Impl, b4Impl, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 b1Impl, _, lieInProof_139.lie_mem a2 b2Impl, ?_,
          fun j => (z _ (hq a2) _ (hq b2Impl) j).trans (z _ a1 _ b1Impl j).symm, by
            rw [Ring.lie_def, mulIdentity_100, mulIdentity_100, subIdentity_20]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ b3Impl) ((𝔟.mem_normalizer_iff _).1 (hn (hq b2Impl)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun _ => Iff.rfl, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, a4Impl⟩ : ∃ Y ∈ integralBound 𝔮, ∃ Y' ∈ integralBound lieInProof_139, Y' - Y ∈ integralBound 𝔟 ∧ grImpl X = rootMultiplicityEqD Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ integralBound 𝔮, ∃ Y' ∈ integralBound lieInProof_139, Y' - Y ∈ integralBound 𝔟 ∧ M = rootMultiplicityEqD Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, addEqZero_6.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, toCIdentity_7 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, b1Impl, B', b2Impl, b3Impl, rfl⟩
        exact ⟨_, add_mem a1 b1Impl, _, add_mem a2 b2Impl, add_sub_add_comm A' B' A B ▸ add_mem a3 b3Impl, addIdentity_98 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (integralBound 𝔮).smul_mem c a1, _, (integralBound lieInProof_139).smul_mem c a2, smul_sub c A' A ▸ (integralBound 𝔟).smul_mem c a3, matrixSmulApplyEq ..⟩
    obtain ⟨T, T', rfl⟩ := detEqFromCols h4 h.1 a4Impl
    obtain ⟨rfl, rfl⟩ := aIdentity_17 ((addIffEq h4 T T' h.1).symm.trans a4Impl)
    obtain ⟨b1Impl, b2Impl⟩ := (addIff_5 T T').1 h.1
    exact ⟨T, T', rfl, ⟨b1Impl, hP, a1⟩, ⟨b2Impl, fun A hA => hP A (hq hA), a2⟩, b2Impl, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (addIff_5 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, toCMemIntegralBound.2 fun f => ⟨_, toCMemIntegralBound.1 a1.2.2 f, _, toCMemIntegralBound.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (grImpl T') (grImpl T) ▸ toCMemIntegralBound.1 a3.2 f, fun j => ?_, by
        rw [addIffEq h4 T T' hm, surjectiveMapApplyEq _ f.map_zero]⟩⟩
    · rintro _ ⟨A, b1Impl, A', b2Impl, -, b4Impl, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A b1Impl
      exact ⟨iffMatrixOneApply.2 ⟨c1, (hP A' (hq b2Impl)).1⟩, c, (lowIff_2 c).2 ⟨c2, fun j => (b4Impl j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ detEqUniv g r, (grImpl T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (lowIffInl _ _ j).2 fun y => by
          rw [Matrix.map_apply, (lowIffInl _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem bMemU {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {U : Submodule ℚ V} (φ : V →ₗ[ℚ] ℚ) {B₀ B : V}
    (h0 : φ B₀ ≠ 0) (h : ∀ A ∈ S, φ B₀ • A - φ A • B₀ ∈ U) (hB : B ∈ Submodule.span ℚ S) (e : φ B = 0) : B ∈ U := by
  have : φ B₀ • B - φ B • B₀ ∈ U := by
    clear e
    induction hB using Submodule.span_induction with
    | mem A a => exact h A a
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, smul_add, add_smul, add_sub_add_comm]; exact add_mem a b
    | smul t _ _ a => rw [map_smul, smul_comm, smul_assoc, ← smul_sub]; exact U.smul_mem t a
  rwa [e, zero_smul, sub_zero, U.smul_mem_iff h0] at this

def DerivationMulIdentityCondition (γ : submoduleAddSubmonoid G) (N : ℕ) (A : matrixSymplecticGroup G ℚ) : Prop :=
  ∃ B : matrixSymplecticGroup G ℤ, (∀ i j, |B i j| ≤ N) ∧ derivationInProof B = derivationInProof γ.1 * A * derivationInProof γ⁻¹.1
theorem projectiveVarieties (γ : submoduleAddSubmonoid G) : derivationInProof γ⁻¹.1 * derivationInProof γ.1 = 1 := by
  rw [← OptimalSubvarieties.mulIdentity_12, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem derivationEqOne_2 (γ : submoduleAddSubmonoid G) : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := by
  rw [← OptimalSubvarieties.mulIdentity_12, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem aMemSubmodule_6 {γ : submoduleAddSubmonoid G} {𝔩 lieInProof_138 : Lie G} {N : ℕ} (c : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) (h : SubmoduleSpanCondition lieInProof_138.toSubmodule N) (A : matrixSymplecticGroup G ℚ)
    (a : A ∈ 𝔩) : A ∈ Submodule.span ℚ {A ∈ 𝔩 | DerivationMulIdentityCondition γ N A} := by
  have e : ∀ X, derivationInProof γ.1 * (derivationInProof γ⁻¹.1 * X * derivationInProof γ.1) * derivationInProof γ⁻¹.1 = X := fun X => by
    rw [mul_assoc, mul_assoc, derivationEqOne_2, mul_one, ← mul_assoc, derivationEqOne_2, one_mul]
  have k : ∀ X ∈ Submodule.span ℚ
      {A ∈ lieInProof_138.toSubmodule | ∃ B : matrixSymplecticGroup G ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A},
      derivationInProof γ⁻¹.1 * X * derivationInProof γ.1 ∈ Submodule.span ℚ {A ∈ 𝔩 | DerivationMulIdentityCondition γ N A} := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X x =>
      obtain ⟨x, B, b1Impl, b2Impl⟩ := x
      exact Submodule.subset_span ⟨(c _).2 (by rw [← OptimalSubvarieties.mulEqOne_9, e]; exact x), B, b1Impl, b2Impl.trans (e X).symm⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul t _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ t a
  have := k _ (h ((c A).1 a))
  rwa [← OptimalSubvarieties.mulEqOne_9, mul_assoc, mul_assoc, projectiveVarieties, mul_one, ← mul_assoc, projectiveVarieties, one_mul] at this

theorem baseVarDerivation (l : submoduleFrame) {𝔮 𝔟 lieInProof_139 : Lie (g + r)} {𝔥 : Lie ((g + g) + (r + r))} {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ)
    (hP : ∀ A ∈ 𝔮, LowLieCondition A) (hb : 𝔟 ≤ 𝔮) (hq : lieInProof_139 ≤ 𝔮)
    (hLowIff : ∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ lieInProof_139, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = rootMultiplicityEqD A A')
    {R N : ℕ} (h1 : R ≤ N) (h2 : R * R + R * R ≤ N) (constantCoeffEqAdd : ∀ A ∈ 𝔟, A ∈ Submodule.span ℚ {A ∈ 𝔟 | DerivationMulIdentityCondition γ R A})
    (sq : ∀ A ∈ lieInProof_139, A ∈ Submodule.span ℚ {A ∈ lieInProof_139 | DerivationMulIdentityCondition γ R A}) : TotalDegreeCondition 𝔥 N := by
  obtain ⟨δ, hδ, e1, -⟩ := (l.lieCondition g r g r).2.1 γ γ hγ hγ
  have hα := ((l.extInProof_10 g r).2.2.1 γ hγ).1.2
  have hβ := ((l.extInProof_10 g r).2.2.1 _ (OptimalSubvarieties.baseVarInProof_3 l hγ)).1.2
  have e2 : derivationInProof δ.1 = rootMultiplicityEqD (derivationInProof γ.1) (derivationInProof γ.1) := by rw [e1]; exact surjectiveMapApplyEq _ Int.cast_zero _ _
  have e3Impl : derivationInProof δ⁻¹.1 = rootMultiplicityEqD (derivationInProof γ⁻¹.1) (derivationInProof γ⁻¹.1) := by
    rw [OptimalSubvarieties.mulEqOne_9 δ, e2]; exact Matrix.inv_eq_left_inv (by rw [mulIdentity_100, projectiveVarieties, addEqOne_6])
  have gen : ∀ A A', DerivationMulIdentityCondition γ N A → DerivationMulIdentityCondition γ N A' → DerivationMulIdentityCondition δ N (rootMultiplicityEqD A A') := by
    rintro A A' ⟨B, b1Impl, b2Impl⟩ ⟨B', b3Impl, b4Impl⟩
    refine ⟨rootMultiplicityEqD B B', fun x y => ?_, by
      rw [e2, e3Impl, mulIdentity_100, mulIdentity_100, ← b2Impl, ← b4Impl]; exact surjectiveMapApplyEq _ Int.cast_zero _ _⟩
    obtain ⟨u, rfl⟩ := (equivSumSumSumComm g r g r).surjective x
    obtain ⟨v, rfl⟩ := (equivSumSumSumComm g r g r).surjective y
    rw [fromBlocksIdentity_7]
    rcases u with u | u <;> rcases v with v | v
    exacts [b1Impl u v, by simp, by simp, b3Impl u v]
  have up : ∀ A, DerivationMulIdentityCondition γ R A → DerivationMulIdentityCondition γ N A := fun A ⟨B, b1Impl, b2Impl⟩ => ⟨B, fun i j => (b1Impl i j).trans (by exact_mod_cast h1), b2Impl⟩
  let U := Submodule.span ℚ {X ∈ 𝔥 | DerivationMulIdentityCondition δ N X}
  let d1 : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => rootMultiplicityEqD A A, fun _ _ => (addIdentity_98 ..).symm⟩, fun _ _ => (matrixSmulApplyEq ..).symm⟩
  let d2 : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] matrixSymplecticGroup ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => rootMultiplicityEqD A 0, fun _ _ => by rw [addIdentity_98, add_zero]⟩, fun _ _ => by simp only [RingHom.id_apply, matrixSmulApplyEq, smul_zero]⟩
  have k1Impl : ∀ A ∈ lieInProof_139, A ∈ U.comap d1 := fun A a => (Submodule.span_le (p := U.comap d1)).2 (fun B b =>
    show rootMultiplicityEqD B B ∈ U from Submodule.subset_span ⟨(hLowIff _).2 ⟨B, hq b.1, B, b.1, by rw [sub_self]; exact zero_mem _,
      fun _ => rfl, rfl⟩, gen _ _ (up _ b.2) (up _ b.2)⟩) (sq A a)
  have mvPolynomialInProof : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → DerivationMulIdentityCondition γ N A → A ∈ U.comap d2 := fun A a z s =>
    show rootMultiplicityEqD A 0 ∈ U from Submodule.subset_span ⟨(hLowIff _).2 ⟨A, hb a, 0, zero_mem _, sub_mem (zero_mem _) a,
      fun j => by rw [z, zero_mulVec], rfl⟩, gen _ _ s ⟨0, by simp, by simp [derivationInProof]⟩⟩
  have k2Impl : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → A ∈ U.comap d2 := fun A a z => by
    by_cases H : ∃ B ∈ 𝔟, DerivationMulIdentityCondition γ R B ∧ ∃ j, B *ᵥ low ℚ g j ≠ 0
    swap
    · exact (Submodule.span_le (p := U.comap d2)).2
        (fun B b => mvPolynomialInProof B b.1 (fun j => by_contra fun n => H ⟨B, b.1, b.2, j, n⟩) (up _ b.2)) (constantCoeffEqAdd A a)
    obtain ⟨B₀, b0Impl, ⟨C₀, c1, c2⟩, j, n0⟩ := H
    let k : idealMvPowerSeries_2 (g + r) := .inl (Fin.natAdd g j)
    let φ : matrixSymplecticGroup (g + r) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun A => (derivationInProof γ.1 * A * derivationInProof γ⁻¹.1) k k, fun _ _ => by rw [mul_add, add_mul]; rfl⟩,
      fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc]; rfl⟩
    have hφ : ∀ A c, A *ᵥ low ℚ g j = c • low ℚ g j → φ A = c := fun A c h =>
      ((lowIffInl (derivationInProof γ.1 * A * derivationInProof γ⁻¹.1) c j).1
        (by rw [← mulVec_mulVec, ← mulVec_mulVec, hβ, h, mulVec_smul, hα]) k).trans (if_pos rfl)
    have hφ' : ∀ A ∈ 𝔟, ∀ i, A *ᵥ low ℚ g i = φ A • low ℚ g i := fun A a i => by
      obtain ⟨-, c, h⟩ := hP A (hb a)
      rw [hφ A c (h j), h]
    have t : ∀ a b : ℤ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R * R := fun a b h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _)
    refine bMemU φ (B₀ := B₀) (fun e => n0 (by rw [hφ' B₀ b0Impl, e, zero_smul])) ?_ (constantCoeffEqAdd A a) (hφ A 0 (by rw [z, zero_smul]))
    rintro B ⟨b, C, c3Impl, ofNatCond⟩
    refine mvPolynomialInProof _ (sub_mem (𝔟.smul_mem _ b) (𝔟.smul_mem _ b0Impl))
      (fun i => by rw [sub_mulVec, smul_mulVec, smul_mulVec, hφ' B b, hφ' B₀ b0Impl, smul_comm, sub_self])
      ⟨of fun x y => C₀ k k * C x y - C k k * C₀ x y, fun x y => (abs_sub _ _).trans
        ((add_le_add (t _ _ (c1 _ _) (c3Impl _ _)) (t _ _ (c3Impl _ _) (c1 _ _))).trans (by exact_mod_cast h2)), ?_⟩
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show φ B₀ = C₀ k k from (congrFun₂ c2 k k).symm, show φ B = C k k from (congrFun₂ ofNatCond k k).symm, ← c2, ← ofNatCond]
    ext x y
    simp [derivationInProof]
  refine ⟨δ, hδ, fun X x => ?_⟩
  obtain ⟨A, a, A', a', b, z, rfl⟩ := (hLowIff X).1 x
  rw [show rootMultiplicityEqD A A' = rootMultiplicityEqD A' A' - rootMultiplicityEqD (A' - A) 0 by rw [subIdentity_20, sub_sub_cancel, sub_zero]]
  exact U.sub_mem (k1Impl A' a') (k2Impl _ b fun j => by rw [sub_mulVec, z, sub_self])

end OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3

namespace MixedSiegelBounds.S
open SiegelModularVarieties OptimalSubvarieties Matrix MvPolynomial
open OptimalSubvarieties.C (invNeZeroSmulSmul)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

theorem renameIsWeightedHomogeneous_4 {σ τ : Type} {w : τ → ℕ} {f : σ → τ} {P : MvPolynomial σ ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (w ∘ f) k) :
    (rename f P).IsWeightedHomogeneous w k := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..

theorem mulBoundInProof_53 (l : submoduleFrame) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl) (idealIdentity : SubringSubCondition_2) (htsImpl : SubringLieCondition) : SubringLieCondition_5 := by
  intro g M lv r R finiteTypeEqSpec 𝔮 𝔟 lieInProof_139 subInProof_23 γ a sl ha hγ hs
  have hR : ContainsSpecialLinearImpl R := (lv.arithmeticAllDegreesForm_3.E 95).mono finiteTypeEqSpec.1
  have b := submoduleInProof_8 g r M _ _ (idealIdentity g M (lv.mono (by norm_num) le_rfl)).good
  have b₂ := submoduleInProof_8 (g + g) (r + r) M _ _ (idealIdentity (g + g) M (lv.adjoinIdentity_2.mono (by norm_num) le_rfl)).good
  obtain ⟨a', hw, ha', -⟩ := sl.ex a ha
  obtain ⟨𝔥, hLow_3, hLowIff⟩ := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.lowIffSubmoduleSubmodule l.extInProof_9 𝔮 𝔟 lieInProof_139 ha.2.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (hLowIff _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, injectiveIdentity⟩ := (b1Impl g r).2 g r M
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs lieInProof_139 (.inr (.inr rfl))
  have n0 : Le 98 R (R * R) := Le.mul (.subInProof_2 le_rfl) (.subInProof_2 le_rfl)
  have n2Impl : g + r + (g + r) ≤ E 10 R := SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin hR (Le.add (.subInProof_2 finiteTypeEqSpec.2) (.subInProof_2 finiteTypeEqSpec.2)))
  obtain ⟨μ, hμ, ρ, 𝒢, p1, p2, p3Impl⟩ := htsImpl (g + g) M lv.adjoinIdentity_2 (r + r) (E 10 R) ⟨SiegelOptimalBounds.cardLeMinpoly 10 finiteTypeEqSpec.1, by omega⟩ 𝔥 _ a₂
    (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.baseVarDerivation l hγ ha.2.1 sl.le.1 sl.le.2.2.1 hLow_3 (SiegelOptimalBounds.rBound 10 R) (SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin hR (n0.add n0)))
      (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.aMemSubmodule_6 c1 s1) (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.aMemSubmodule_6 c2 s2))
  clear n0
  rw [SiegelOptimalBounds.addIdentity_3] at hμ p1 p2
  have valuationBound := fun p p' => ((l.lieCondition g r g r).1 p p').1.2
  refine ⟨μ, hμ, ρ, rename (Sum.map id fun k => (π₁ k, π₂ k)) '' 𝒢, ?_, p2, fun p hp p' hp' =>
    Iff.trans (b := boundedDegreeMembership p p' ∈ fixedFieldMemIcc (subgroupInProof_5 (g + g) (r + r) M) (OptimalSubvarieties.submoduleSubmodule 𝔥 (boundedDegreeMembership a a'))) ?_ ⟨?_, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨q1Impl, k, q2Impl⟩ := p1 F hF
    refine ⟨fun t x h1 h2 => ?_, k, renameIsWeightedHomogeneous_4 (by rw [Sum.elim_comp_map]; exact q2Impl)⟩
    rw [aeval_rename]
    exact q1Impl _ x h1 fun i => h2 _
  · rw [p3Impl, Set.forall_mem_image, ZModTailDistSigData, Set.mem_sep_iff, funext (hπ p hp p' hp')]
    simp only [aeval_rename, Sum.elim_comp_map]
    exact ⟨fun h => ⟨valuationBound p p' ⟨hp, hp'⟩, h⟩, fun h => h.2⟩
  · rintro ⟨δ, hδ, z, hz, e'⟩
    obtain ⟨s, s0, e⟩ := ((b₂.mem δ).1 hδ).2 z hz.1
    rw [← e'] at e
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (hLowIff z).1 (a₂.submoduleSubmoduleIff.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → OptimalSubvarieties.co M p k * OptimalSubvarieties.co M p' k' = s * (OptimalSubvarieties.co M x k * OptimalSubvarieties.co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := injectiveIdentity k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (invNeZeroSmulSmul ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', e3Impl⟩ := b.sep p' hp' y a2.1 (invNeZeroSmulSmul ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, e3Impl ▸ a2, e2 ▸ e3Impl ▸ a3⟩
  · rintro ⟨δ, hδ, δ', hLe_2, a1, a2, a3⟩
    obtain ⟨s, s0, e⟩ := ((b.mem δ).1 hδ).2 p hp
    obtain ⟨t, t0, e'⟩ := ((b.mem δ').1 hLe_2).2 p' hp'
    obtain ⟨ε, hε, e2⟩ := b₂.sep _ (valuationBound _ _ ⟨a1.1, a2.1⟩) _ (valuationBound p p' ⟨hp, hp'⟩) (invNeZeroSmulSmul ⟨s * t, mul_ne_zero s0 t0,
      funext fun k => by
        rw [Pi.smul_apply, hπ _ a1.1 _ a2.1, hπ p hp p' hp', e, e']
        exact mul_mul_mul_comm _ _ _ _⟩)
    exact ⟨ε, hε, _, a₂.submoduleSubmoduleIff.2 ((hLowIff _).2 ⟨_, _, rfl, a1, a2, a3⟩), e2⟩

end MixedSiegelBounds.S
