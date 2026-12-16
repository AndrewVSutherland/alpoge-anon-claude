import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open IntermediateField

theorem coeffEqOne (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ K, σ a = a := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun σ h a ha => ?_⟩
  exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
    (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h) ⟨⟨a, ha⟩, mem_top⟩
theorem Loc.valuationStrictBound_2 {p : ℕ} (e : Loc p) {x : ℂ} : e.w.V.valuation x < 1 ↔ e.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (e.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.valuationLePow_2]
theorem selAddBound (S : EvenAevalIdentityValuationData) (mod : matrixInProof_3.ContainsSpecialLinearIntermediate S) (all : matrixInProof_3.PrimeValuationSubringCondition_2 S) (factorialBound : matrixInProof_3.NumberFieldFinrankCondition_2) (elimBound : SubringCountableCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : TopSubgroupCondition S := fun D selImpl => by
  obtain ⟨𝔱, b⟩ := factorialBound D selImpl
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, h1, h2, h3, h4, addBound, h5, h6Impl, h7, N₂, n2Impl, h8Impl⟩ := mod D _ 𝔱 b 1 one_pos
  obtain ⟨N₁, h9Impl, h10Impl⟩ := all D D
  haveI := h7.fin.2.1
  obtain ⟨-, l₀, H₀, P₀, minpolyIdentity⟩ := derivationEqTop D 𝔱 selImpl b
  haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (minpolyIdentity.2.2.1 _ _).isIntegral)
  obtain ⟨ζ, z1Impl, powMemAddSubmonoid⟩ := coeffEqOne (K ⊔ adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2))
  have z2Impl := fun σ h a (ha : a ∈ K) => powMemAddSubmonoid σ h a ((le_sup_left : K ≤ _) ha)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, h6Impl, h7⟩, l₀, H₀, P₀, minpolyIdentity⟩, N₀ + N₁ + N₂, ζ, z1Impl, fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', hMonicCharpolyIdentity, w, valuationLePow_2, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := elimBound.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', hMonicCharpolyIdentity, w, valuationLePow_2, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h8Impl p (fun e => (Nat.le_of_dvd n2Impl e).not_gt (by omega)) w).2 fun a ha hvImpl => e.valuationStrictBound_2.2 (by
    have := (v'.fr a).2 ((valuationLePow_2 a).1 hvImpl)
    rwa [z2Impl _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(elimBound.2 p e).2.2.1.2, v', hMonicCharpolyIdentity, valuationLePow_2⟩
  have a := (h10Impl p hp.out (fun e => (Nat.le_of_dvd h9Impl e).not_gt (by omega)) w).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, h6Impl, h7⟩, l₀, H₀, P₀, minpolyIdentity, δ, 𝒜, Φ, ⟨n0, z2Impl _ hz, fun i j =>
    powMemAddSubmonoid _ hz _ ((le_sup_right : _ ≤ K ⊔ _) (subset_adjoin _ _ ⟨(i, j), rfl⟩))⟩, sp, cr, a.1, a.2, addBound⟩, rfl, rfl⟩

end PureShimura.PadicFrobenius
