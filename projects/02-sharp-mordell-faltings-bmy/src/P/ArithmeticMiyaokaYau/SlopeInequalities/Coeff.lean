import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace coeffInProof_12

variable {F K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ}

theorem subalgebraInProof_252 [NumberField F] (a : AlgebraicClosureCarrier) (h : ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, γ a = a) :
    subalgebraInProof F a := by
  have : IsScalarTower ℚ F AlgebraicClosureCarrier := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F AlgebraicClosureCarrier := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F AlgebraicClosureCarrier := ⟨inferInstance, inferInstance⟩
  have : IsGalois F AlgebraicClosureCarrier := IsAlgClosure.isGalois F AlgebraicClosureCarrier
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed a).2 h)
  exact ⟨c, hc⟩

theorem singleIdentity_20 (C : ComputableIrreducibleCondition F K n) (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → AlgebraicClosureCarrier) (he : ∀ i, C.RationalPointInProof F (e i)) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, C.heightConjectureIffRoot, he i γ (fun c => γ.commutes c), ← Algebra.smul_def]

theorem coeff [NumberField F] (C : ComputableIrreducibleCondition F K n) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → AlgebraicClosureCarrier) (hl : LinearIndependent AlgebraicClosureCarrier e) (he : ∀ i, C.RationalPointInProof F (e i))
    (hs : C.RationalPointInProof F (∑ i, a i • e i)) (i : ι) : subalgebraInProof F (a i) := by
  apply subalgebraInProof_252
  intro γ
  have h1 := hs γ (fun c => γ.commutes c)
  rw [singleIdentity_20 C γ e a he] at h1
  have h2 : ∑ j, (γ (a j) - a j) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hl _ h2 i)

theorem pEqZero [NumberField F] (C : ComputableIrreducibleCondition F K n) {r : ℕ} (a : Fin r → AlgebraicClosureCarrier) (ψ : Fin r → K)
    (ha : LinearIndependent F a) (hψ : ∀ i, C.RationalPointInProof F (ψ i)) (hs : ∑ i, a i • ψ i = 0)
    (i : Fin r) : ψ i = 0 := by
  obtain ⟨κ, f, hf, hspanImpl, hli⟩ := exists_linearIndependent' AlgebraicClosureCarrier ψ
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hexpImpl : ∀ i, ∃ c : κ → AlgebraicClosureCarrier, ∑ j, c j • (ψ ∘ f) j = ψ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (hspanImpl ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using hexpImpl
  have hinImpl : ∀ i j, subalgebraInProof F (c i j) := fun i j =>
    coeff C (ψ ∘ f) (c i) hli (fun j => hψ _) (by rw [hc i]; exact hψ i) j
  choose d hd using hinImpl
  have h3 : ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j = 0 := by
    calc ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j
          = ∑ i, a i • ∑ j, c i j • (ψ ∘ f) j := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ i, a i • ψ i := Finset.sum_congr rfl fun i _ => by rw [hc i]
      _ = 0 := hs
  have h4 : ∀ j, ∑ i, d i j • a i = 0 := fun j => by
    have := Fintype.linearIndependent_iff.1 hli _ h3 j
    simp only [Algebra.smul_def]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (· * a i) (hd i j)).trans (mul_comm _ _)
  have h5 : ∀ j, c i j = 0 := fun j => by
    rw [← hd i j, Fintype.linearIndependent_iff.1 ha _ (h4 j) i]
    simp
  rw [← hc i]
  simp [h5]

theorem algebraMapRingEquivEq [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (hc : CardInjectiveSupportMonomialPrimes) (C : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K)
    (hx : C.RationalPointInProof F X.x) (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) (φ : K) :
    C.ρ γ (X.D φ) = X.D (C.ρ γ φ) := by
  set σ := C.ρ γ with hσ
  have hscImpl : ∀ c : AlgebraicClosureCarrier, σ.symm (algebraMap AlgebraicClosureCarrier K (γ c)) = algebraMap AlgebraicClosureCarrier K c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσ, C.heightConjectureIffRoot]
  let L : K →ₗ[AlgebraicClosureCarrier] K :=
    { toFun := fun u => σ.symm (X.D (σ u))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun c u => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [map_mul, hσ, C.heightConjectureIffRoot, ← hσ, Derivation.leibniz, X.D.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, map_mul, hscImpl] }
  let D' : Derivation AlgebraicClosureCarrier K K := Derivation.mk' L fun u v => by
    show σ.symm (X.D (σ (u * v))) = u • σ.symm (X.D (σ v)) + v • σ.symm (X.D (σ u))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]
  have hPowEqPowBound_5 : D' X.x = 1 := by
    show σ.symm (X.D (σ X.x)) = 1
    rw [hσ, hx γ (fun c => γ.commutes c), X.hD, map_one]
  have hD := hc.derivationCondition AlgebraicClosureCarrier K X.D D' X.x X.hD
  rw [hPowEqPowBound_5, one_smul] at hD
  have h1 : σ.symm (X.D (σ φ)) = X.D φ := by
    show D' φ = X.D φ
    rw [hD]
  rw [← h1, RingEquiv.apply_symm_apply]

end coeffInProof_12

theorem coeffInProof_12 : ArithmeticCondition_327 := by
  intro hc _ F K _ _ _ _ _ _ n C
  exact ⟨fun X hx γ φ => coeffInProof_12.algebraMapRingEquivEq hc C X hx γ φ,
    fun r e a hl he hs i => coeffInProof_12.coeff C e a hl he hs i,
    fun r a ψ ha hψ hs i => coeffInProof_12.pEqZero C a ψ ha hψ hs i⟩

end Arithmetic.Parshin.PluricanonicalDegree
