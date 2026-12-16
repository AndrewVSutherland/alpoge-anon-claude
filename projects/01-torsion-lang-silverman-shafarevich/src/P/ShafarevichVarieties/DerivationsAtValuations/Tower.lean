import P.ShafarevichVarieties.DerivationsAtValuations.Mono

set_option autoImplicit false
namespace ProjectiveVarieties.E.CardAlgHomLeFinrankOfInjectiveTheory
open MvPolynomial Module
open SmoothHypersurfaces (DerivationMvPolynomialCondition CardNatAbsCondition)

theorem towerImpl (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] :
    finrank ℚ K * finrank K E = finrank ℚ E := finrank_mul_finrank ℚ K E

theorem starIdentity {K L L' : Type} [Field K] [NumberField K] [Field L] [Field L'] [NumberField L'] [Algebra K L] [Algebra K L']
    (ι τ : L →ₐ[K] L') : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (_ : Algebra E L') (ι' τ' : L →ₐ[K] E),
      (∀ x, algebraMap E L' (ι' x) = ι x) ∧ (∀ x, algebraMap E L' (τ' x) = τ x) ∧ finrank K E ≤ finrank K L * finrank K L := by
  refine ⟨(ι.fieldRange ⊔ τ.fieldRange : IntermediateField K L'), inferInstance, inferInstance, inferInstance, inferInstance,
    (IntermediateField.inclusion le_sup_left).comp ι.rangeRestrict,
    (IntermediateField.inclusion le_sup_right).comp τ.rangeRestrict, fun _ => rfl, fun _ => rfl, ?_⟩
  have h := IntermediateField.finrank_sup_le ι.fieldRange τ.fieldRange
  have e : ∀ f : L →ₐ[K] L', finrank K L = finrank K f.fieldRange := fun f =>
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq
  rwa [← e, ← e] at h

theorem card {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field L'] [Algebra K L] [Algebra K L']
    [Fintype (L →ₐ[K] L')] {σ N : ℕ} (h : finrank ℚ L ≤ σ * finrank ℚ K) (hN : N ≤ σ) :
    finrank K L ≤ σ ∧ Fintype.card ((L →ₐ[K] L') × Fin N × Fin N) ≤ σ * (σ * σ) := by
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have h1 : finrank K L ≤ σ := by
    rw [← towerImpl K L, mul_comm] at h
    exact Nat.le_of_mul_le_mul_right h finrank_pos
  refine ⟨h1, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul ((card_algHom_le_finrank K L L').trans h1) (Nat.mul_le_mul hN hN)

theorem ackBound {X u Δ : ℝ} {ρ b M D m : ℕ} (x : 2 ≤ X) (hAevalGt : 0 ≤ Δ) (hu : u ≤ X) (hρ : (ρ : ℝ) ≤ X)
    (hb : (b : ℝ) ≤ ((1 : ℕ) + X) ^ m) (hD : (D : ℝ) ≤ X) (hM : M * Δ ≤ X) :
    u * ρ ^ 4 * b * (M * D : ℕ) * Δ * X ≤ X ^ (8 + 2 * m) := by
  have x0 : 0 ≤ X := by linarith
  have h1 : (b : ℝ) ≤ (X ^ 2) ^ m := hb.trans (pow_le_pow_left₀ (by positivity) (by rw [Nat.cast_one]; nlinarith) m)
  calc u * ρ ^ 4 * b * (M * D : ℕ) * Δ * X = u * ρ ^ 4 * b * D * (M * Δ) * X := by push_cast; ring
    _ ≤ X * X ^ 4 * (X ^ 2) ^ m * X * X * X := by gcongr
    _ = X ^ (8 + 2 * m) := by ring

variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] {s N : ℕ}

theorem up {H : ℝ} {x : L} (h : DerivationMvPolynomialCondition H x) (f : L →+* E) : DerivationMvPolynomialCondition H (f x) :=
  ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩

theorem aevalEquivEqMinpoly (submoduleInProof_8 : AevalCondition_4) (f : L →ₐ[K] E) (w : Matrix (Fin N) (Fin N) L) (F : LieSubmoduleSubmoduleCondition_2 s N K) :
    map (f : L →+* E) (aevalInProof w (map (algebraMap K L) F)) = aevalInProof (w.map (f : L →+* E)) (map (algebraMap K E) F) := by
  rw [((submoduleInProof_8 s N L _).2.2.2.2.2.1 E _).1, map_map, f.comp_algebraMap]

theorem cardIdentityEqZero (submoduleInProof_8 : AevalCondition_4) (ι τ : L →ₐ[K] E) (h : GL (Fin N) L) (F : LieSubmoduleSubmoduleCondition_2 s N K) {H B : ℝ} (h1 : 1 ≤ H)
    (hT : ∀ α, DerivationMvPolynomialCondition H ((aevalInProof h.val (map (algebraMap K L) F)).coeff α))
    (z : ∀ g : GL (Fin N) E, (∀ α, CardNatAbsCondition H ((map (ι : L →+* E) (aevalInProof h.val (map (algebraMap K L) F))).coeff α) ∧
      CardNatAbsCondition H ((aevalInProof g.val (map (ι : L →+* E) (aevalInProof h.val (map (algebraMap K L) F)))).coeff α)) → ∀ i j, CardNatAbsCondition B (g.val i j))
    (i j : Fin N) : CardNatAbsCondition B (∑ k, ι ((h⁻¹).val i k) * τ (h.val k j)) := by
  have e1 := NsmulGeneralLinearGroupTheory.aevalIdentity_201 submoduleInProof_8 (Matrix.GeneralLinearGroup.map (ι : L →+* E) h) (h.val.map (τ : L →+* E)) (map (algebraMap K E) F)
  rw [← aevalEquivEqMinpoly submoduleInProof_8 τ] at e1
  have e2 : aevalInProof ((Matrix.GeneralLinearGroup.map (ι : L →+* E) h)⁻¹ * Matrix.GeneralLinearGroup.map (τ : L →+* E) h).val
      (map (ι : L →+* E) (aevalInProof h.val (map (algebraMap K L) F))) = map (τ : L →+* E) (aevalInProof h.val (map (algebraMap K L) F)) := by
    rw [aevalEquivEqMinpoly submoduleInProof_8 ι]
    exact e1
  exact z ((Matrix.GeneralLinearGroup.map (ι : L →+* E) h)⁻¹ * Matrix.GeneralLinearGroup.map (τ : L →+* E) h) (fun α => by
    rw [e2, coeff_map, coeff_map]
    exact ⟨NsmulGeneralLinearGroupTheory.size (up (hT α) _) h1, NsmulGeneralLinearGroupTheory.size (up (hT α) _) h1⟩) i j

end ProjectiveVarieties.E.CardAlgHomLeFinrankOfInjectiveTheory
