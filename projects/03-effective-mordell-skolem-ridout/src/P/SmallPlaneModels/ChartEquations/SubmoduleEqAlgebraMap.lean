module
public import P.SmallPlaneModels.ChartEquations.SpecialisesLeLogHeight

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open IntermediateField Module AlgebraicFunctionFields.V FunctionFieldDifferentials

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [submoduleInProof_4 k L] [IsGalois F k] [CharZero F]

private def valuationSubringInProof_109 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : valuationSubringInProof k L) : valuationSubringInProof k L :=
  ⟨P.1.comap (φ : L →+* L), fun g => by
      obtain ⟨f, hf⟩ := P.2.1 g
      exact ⟨φ.symm f, by simp [hf]⟩,
    fun a ha => by simpa [hφ] using P.2.2 (s a) ((map_ne_zero s).2 ha)⟩

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [submoduleInProof_4 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem valuationSubringEqValuation (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : valuationSubringInProof k L) (f : L) :
    (valuationSubringInProof_109 φ s hφ P).valuationIdentity f = P.valuationIdentity (φ f) := rfl

omit [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem valuationIdentityIdentity_41 {x : L} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k L) :
    valuationIdentity_12 k x P = -P.valuationIdentity (derivationRatFunc k x P.u) := by
  have h := mulIdentity_36 hx (transcendentalIsSeparable P) x
  rw [oneIdentity_3 hx] at h
  have ha : derivationRatFunc k x P.u ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hb : derivationRatFunc k P.u x ≠ 0 := right_ne_zero_of_mul_eq_one h.symm
  have e := congrArg P.valuationIdentity h
  rw [P.orderIdentity_2 ha hb, ← map_one (algebraMap k L), P.algebraMapEqZero] at e
  rw [valuationIdentity_12]
  linarith

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem algebraMapIdentity_542 {x : K} (hsep : CoeffSubfieldCondition k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (f : L) :
    derivationRatFunc k (algebraMap K L x) (φ f) = φ (derivationRatFunc k (algebraMap K L x) f) := by
  set d := derivationRatFunc k (algebraMap K L x)
  have hs : ∀ c, φ.symm (algebraMap k L (s c)) = algebraMap k L c := fun c => by
    rw [AlgEquiv.symm_apply_eq, hφ]
  let D : L →ₗ[k] L :=
    { toFun := fun f => φ.symm (d (φ f))
      map_add' := fun a b => by simp
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hφ, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hs, ← Algebra.smul_def] }
  let D' : Derivation k L L := Derivation.mk' D fun a b => by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have h1 : D' (algebraMap K L x) = 1 := by
    simp [D', D, d, AlgEquiv.commutes, oneIdentity_3 hsep]
  have e := congrArg (fun δ : Derivation k L L => δ f) (dIdentity hsep D')
  simp only [h1, one_smul] at e
  exact (AlgEquiv.symm_apply_eq φ).mp e

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem algebraMapIdentity_381 {x : K} (hsep : CoeffSubfieldCondition k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : valuationSubringInProof k L) :
    valuationIdentity_12 k (algebraMap K L x) (valuationSubringInProof_109 φ s hφ P) = valuationIdentity_12 k (algebraMap K L x) P := by
  set P' := valuationSubringInProof_109 φ s hφ P
  have hd : derivationRatFunc k (algebraMap K L x) ≠ 0 := fun e => by
    simpa [e] using oneIdentity_3 hsep
  have hu : P.valuationIdentity (φ P'.u) = 1 := P'.withZeroIdentity.2.1
  rw [valuationIdentityIdentity_41 hsep, valuationIdentityIdentity_41 hsep, valuationSubringEqValuation, ← algebraMapIdentity_542 hsep φ s hφ, valuationSubringInProof.valuationIdentity, valuationSubringInProof.valuationIdentity,
    (isSeparableMapDivNe hd P hu).2]

theorem algebraMapMembership_47 {x : K} (hx : Transcendental F x) (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) {n : ℕ} {u : L}
    (hu : u ∈ submoduleInProof_62 k (algebraMap K L x) n) : φ u ∈ submoduleInProof_62 k (algebraMap K L x) n := by
  have hsep := algebraMapInProof_13 k L hx
  rw [submoduleInProof_62, withZeroIff] at hu ⊢
  intro P
  have h := hu (valuationSubringInProof_109 φ s hφ P)
  rwa [Finsupp.smul_apply, supportValuationSubringEq hsep, algebraMapIdentity_381 hsep, ← supportValuationSubringEq hsep,
    ← Finsupp.smul_apply] at h

variable (k L)

theorem submoduleEqAlgebraMap_3 {x : K} (hx : Transcendental F x) (n : ℕ) :
    Submodule.span k (algebraMap K L '' (specialisesLeLogHeight F k L x n : Set K)) = submoduleInProof_62 k (algebraMap K L x) n := by
  obtain ⟨act, hact⟩ := actEqAlgebraMap F K k L
  exact submoduleEqV_4 hact _ fun s _ hu => algebraMapMembership_47 hx (act s) s (hact s) hu

omit [IsGalois F k] [CharZero F] in
theorem finiteDimensionalInProof_6 {x : K} (hx : Transcendental F x) (n : ℕ) :
    FiniteDimensional F (specialisesLeLogHeight F k L x n) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis F (specialisesLeLogHeight F k L x n)
  have hli : LinearIndependent F ((specialisesLeLogHeight F k L x n).subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk := linearIndependentGtAlgebraMap k L hli
  have : FiniteDimensional k (submoduleInProof_62 k (algebraMap K L x) n) := instFiniteDimensional_2 _
  let v : _ → submoduleInProof_62 k (algebraMap K L x) n := fun i => ⟨algebraMap K L (b i), (b i).2⟩
  have hvImpl : LinearIndependent k v := LinearIndependent.of_comp (Submodule.subtype _) hk
  have := hvImpl.finite_of_isNoetherian
  exact Module.Finite.of_basis b

theorem finrankEqGenus_2 {x : K} (hx : Transcendental F x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genusImpl k L) :
    finrank F (specialisesLeLogHeight F k L x n) = (2 * n - 1) * (genusImpl k L - 1) := by
  have h := finrankEqGenus_3 (algebraMapInProof_13 k L hx) hn hg
  rw [← submoduleEqAlgebraMap_3 k L hx n, finrankIdentity_36 k L] at h
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : 1 ≤ genusImpl k L := by omega
  zify [h2, h3]
  exact h

variable {k L} in
theorem submoduleEqAlgebraMap_2 {x : K} (hx : Transcendental F x) {n : ℕ} {ι : Type} {e : ι → K}
    (he : Submodule.span F (Set.range e) = specialisesLeLogHeight F k L x n) :
    Submodule.span k (Set.range fun i => algebraMap K L (e i)) = submoduleInProof_62 k (algebraMap K L x) n := by
  rw [← submoduleEqAlgebraMap_3 k L hx n, ← he]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom F K L).toLinearMap) hy
    rw [Submodule.map_span, ← Set.range_comp] at hy'
    exact Submodule.span_le_restrictScalars F k _ hy'

end Arithmetic.CurveReduction
