import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.SmoothVarietyCounts.NatDegreeNeEval
set_option autoImplicit false

namespace ProjectiveVarieties.F
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.SmoothCase

theorem heightTransfer_6 : BGtProperSummandNaturalData → MvPolynomialIsPreconnectedCondition → HeightTransferImpl → AlgHomFilterCondition → NumberFieldIdealCondition_2 := by
  intro o cn tr valuationBound N n d K _ _ S I smImpl cut go v hvImpl
  suffices h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∃ g, FieldCase.Smooth n ((move g I).comap (map O.subtype))) → IsSmoothMoveCondition n O I from
    h _ inferInstance (go v hvImpl)
  rintro O natDegreeBound ⟨g₀, s₀⟩
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : I = inrBound (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext cut
  have a : ∀ g, IsSmooth n (move g I) ∧ inrBound (move g I) = move g I ∧ Hom (move g I) := fun g => ⟨((o.bGt N n K I).2 smImpl).1 g,
    (o.move N K I g).2.2.2.1.trans (congrArg _ ((congrArg inrBound e).trans ((o.sat N K _).2.1.trans e.symm))), CompLeftSmulEqZeroOfLeftTheory.homogeneousComponentMemMove o.subst o.move (W.submoduleInProof_24.hom cut) g⟩
  obtain ⟨a1, a2, a3⟩ := a g₀
  have p₀ := cn N n K O π _ natDegreeBound ir a1 a2 a3 s₀ _ (IsLocalRing.residue O)
  obtain ⟨g, singleMembership, sp⟩ := valuationBound N n K O π _ natDegreeBound ir a1 a2 a3 s₀ (by rw [← CompLeftSmulEqZeroOfLeftTheory.polynomialIdentity ir.maximalIdeal_eq]; exact Ideal.comap_isPrime _ _)
  have s₁ := tr N n K O π _ natDegreeBound ir a1 a2 a3 s₀ g singleMembership
  rw [(o.move N K I g₀).2.2.1] at sp s₁
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := a (g₀ * g)
  refine ⟨g₀ * g, fun k _ φ => ⟨_, cn N n K O π _ natDegreeBound ir b1Impl b2Impl b3Impl s₁ k φ, fun _ => Iff.rfl, fun f hf h1 => ?_⟩, s₁⟩
  by_cases z : φ π = 0
  · exact CompLeftSmulEqZeroOfLeftTheory.natDegreeNeEval ir.maximalIdeal_eq _ o.field sp φ z f hf h1
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x h => by_contra fun x0 => by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 ir
    rw [map_mul, map_pow] at h
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero m z) h
  have q : φ = (IsFractionRing.lift inj : K →+* k).comp O.subtype := RingHom.ext fun x => (IsFractionRing.lift_algebraMap inj x).symm
  generalize (IsFractionRing.lift inj : K →+* k) = ψ at q
  rw [q, ← W.submoduleInProof_24.ofRealIdentity_4, (o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1] at hf
  obtain ⟨P, -, h2, h3⟩ := b1Impl.integral k ψ
  exact h3 f ((h2 f).2 hf) h1

end ProjectiveVarieties.F
