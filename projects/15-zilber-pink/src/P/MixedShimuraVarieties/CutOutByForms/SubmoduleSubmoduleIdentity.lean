import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
namespace TorCondition
open SiegelModularVarieties.F

theorem wSubsetZ (p2 : BinaryPolynomialImpl) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (finsuppAntidiagIffDegree : ModelInProof X θ 𝒯)
    {𝒞 : Set (Set A)} (w : SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) W) (c : 𝒞.Countable) (cl : ∀ Z ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) Z)
    (s : W ⊆ ⋃₀ 𝒞) : ∃ Z ∈ 𝒞, W ⊆ Z := by
  by_contra ne
  have wxImpl : W ⊆ X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have : ∀ Z : 𝒞, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ z ∈ Z.1, eval (θ z) P = 0) ∧
      ∃ v ∈ W, eval (θ v) P ≠ 0 := fun Z => by
    obtain ⟨v, a, b⟩ := Set.not_subset.1 fun h => ne ⟨Z, Z.2, h⟩
    obtain ⟨T, hT, e⟩ := cl Z Z.2
    by_contra z
    refine b (e.symm.subset ⟨wxImpl a, fun f hf => by_contra fun h => ?_⟩)
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => (e.subset hu).2 _ hf, v, a, h⟩
  choose k P hP z v hvImpl nz using this
  have := c.to_subtype
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 finsuppAntidiagIffDegree).1 W _ w (Set.countable_range fun q : 𝒞 × (κ →₀ ℕ) => (P q.1).coeff q.2)
  obtain ⟨Z, a, b⟩ := s hp
  exact nz ⟨Z, a⟩ ((l (hvImpl ⟨Z, a⟩)).2 _ ⟨_, _, hP ⟨Z, a⟩, fun m => ⟨(_, m), rfl⟩, rfl⟩ (z _ p b))

theorem submoduleSubmoduleIdentity_3 (p2 : BinaryPolynomialImpl) (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (alg : CharZeroFamCondition) : G.BaseConditionSubmoduleCondition := by
  classical
  intro D M κ _ θ 𝒯 m0 maxLeMaxRightMap b
  have mvPolynomialInProof_9 := fun U y o => (alg D M κ θ 𝒯 m0 maxLeMaxRightMap b U y o).1
  refine ⟨⟨by rintro _ ⟨U, y, o, rfl⟩; exact mvPolynomialInProof_9 U y o, fun W w => ?_⟩, fun W 𝒞 w => wSubsetZ p2 b.model w⟩
  have wxImpl : W ⊆ D.X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨y₁, h₁⟩ := w.2.1
  have ex : ∃ m, ∃ U y, D.SubSubmoduleCondition U y ∧ W ⊆ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) ∧ D.minpolyIdentity U y = m :=
    ⟨_, ⊤, y₁, ⟨wxImpl h₁, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩, fun v h => xInclusion _ _ ⟨wxImpl h, L.yMemSubmodule⟩, rfl⟩
  obtain ⟨U, y, o, s, e⟩ := Nat.find_spec ex
  refine ⟨_, ⟨⟨U, y, o, rfl⟩, s⟩, ?_⟩
  rintro _ ⟨⟨U', y', o', rfl⟩, s'⟩
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ D.subMembership M, ∀ x ∈ D.submoduleSubmodule U y ∩ arithmeticAction γ '' D.submoduleSubmodule U' y', ∃ V ≤ U, D.SubSubmoduleCondition V x ∧
      D.submoduleSubmodule U y ∩ arithmeticAction γ '' D.submoduleSubmodule U' y' = D.submoduleSubmodule V x := fun γ h x hx => by
    obtain ⟨t1, t2, -⟩ := algebraicIndependentEqZero lv mulVecLinArithmeticAction (((lv D M).1 γ).1 h).1 o'
    rw [t2] at hx ⊢
    refine ⟨_, inf_le_left, L.submoduleIdentityMulVecLinApply ((dimInProof_3 D U y o).1 x hx.1).1 ((dimInProof_3 D _ _ t1).1 x hx.2).1, ?_⟩
    rw [← matrixIdentity_28 hx.1.2, ← matrixIdentity_28 hx.2.2]
    exact Set.ext fun v => ⟨fun a => ⟨a.1.1, L.submoduleIdentity_4.ge ⟨a.1.2, a.2.2⟩⟩,
      fun a => ⟨⟨a.1, (L.submoduleIdentity_4.le a.2).1⟩, a.1, (L.submoduleIdentity_4.le a.2).2⟩⟩
  obtain ⟨_, ⟨γ, ⟨h, x, hx⟩, rfl⟩, c⟩ := wSubsetZ p2 b.model w ((Set.to_countable
    {γ ∈ D.subMembership M | (D.submoduleSubmodule U y ∩ arithmeticAction γ '' D.submoduleSubmodule U' y').Nonempty}).image
      fun γ => fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y ∩ arithmeticAction γ '' D.submoduleSubmodule U' y')) (by
    rintro _ ⟨γ, ⟨h, x, hx⟩, rfl⟩
    obtain ⟨V, -, a, d⟩ := k γ h x hx
    simp only [d]; exact (mvPolynomialInProof_9 V x a).1) fun v hvImpl => by
    obtain ⟨δ, a, x, hx, rfl⟩ := s hvImpl
    obtain ⟨δ', a', x', hx', f⟩ := s' hvImpl
    have m : x ∈ D.submoduleSubmodule U y ∩ arithmeticAction (δ⁻¹ * δ') '' D.submoduleSubmodule U' y' :=
      ⟨hx, x', hx', by rw [arithmeticActionIdentity, ← f, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]⟩
    exact ⟨_, ⟨δ⁻¹ * δ', ⟨mul_mem (inv_mem a) a', x, m⟩, rfl⟩, δ, a, x, m, rfl⟩
  obtain ⟨V, le, a, d⟩ := k γ h x hx
  obtain ⟨hSubringIdentity_2, em⟩ := (dimInProof_3 D U y o).1 x hx.1
  simp only [d] at c
  have q := ((dimInProof_3 D V x a).2.1 U hSubringIdentity_2 fun v h => ⟨h.1, submoduleBound le h.2⟩).2
    (by rw [em, e]; exact Nat.find_min' ex ⟨V, x, a, c, rfl⟩)
  rw [matrixIdentity_28 hx.1.2, ← d] at q
  rintro _ ⟨δ, a, v, hvImpl, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (q.symm.subset hvImpl).2
  exact ⟨δ * γ, mul_mem a h, u, hu, (arithmeticActionIdentity _ _ _).symm⟩
end TorCondition

end PureShimura
