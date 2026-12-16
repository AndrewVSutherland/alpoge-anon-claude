module
public import P.SmallPlaneModels.SectionLatticeNorms.ReductionIsPushout
public import P.SmallPlaneModels.SectionLatticeNorms.SubmoduleIdentity
public import P.SmallPlaneModels.SectionLatticeNorms.AbelianVarietyConditionMono
public import P.SmallPlaneModels.SectionLatticeNorms.AsIdealLeLog
public import P.SmallPlaneModels.FunctionFieldReduction.CardFactorialGtAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain AbcStatement Module

theorem SubmoduleNumberFieldCondition.smulMemMem {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : SubmoduleNumberFieldCondition K k L l) {x : K} {n : ℕ} {c : F}
    (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ r.iffLinearIndependentSubmodule x n) : c • h ∈ r.iffLinearIndependentSubmodule x n := by
  have hh' : r.reduction.MemSectionsMemAlgebraMapMemData F x r.coord n h := hh
  show r.reduction.MemSectionsMemAlgebraMapMemData F x r.coord n (c • h)
  refine ⟨Submodule.smul_mem _ c hh'.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  exact mul_mem ((r.liesOver c).2 hc) hh'.mem

private theorem submoduleEqP {F K ι : Type} [Field F] [Field K] [Algebra F K] {V : Submodule F K}
    (e : Basis ι F V) : Submodule.span F (Set.range fun a => (e a : K)) = V := by
  have h : (Set.range fun a => (e a : K)) = V.subtype '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem submoduleIdentity_221 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : SubmoduleNumberFieldCondition K k L l) {x : K} {n : ℕ}
    {ι : Type} [Fintype ι] {u : ι → K} (hu : Submodule.span F (Set.range u) = specialisesLeLogHeight F k L x n)
    (hiff : ∀ c : ι → F, r.reduction.MemSectionsMemAlgebraMapMemData F x r.coord n (∑ a, c a • u a) ↔
      ∀ a, algebraMap F L (c a) ∈ r.reduction.W) :
    submoduleInProof_214 l u = r.iffLinearIndependentSubmodule x n := by
  ext h
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (hiff c).2 fun a => (r.liesOver (c a)).2 (hc a)
  · intro hh
    have hh' : r.reduction.MemSectionsMemAlgebraMapMemData F x r.coord n h := hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hu ▸ hh'.mem_sections)
    exact ⟨c, fun a => (r.liesOver (c a)).1 ((hiff c).1 hh' a), rfl⟩

theorem existsTranscendentalAlgebraicClosure {g d : ℕ} (hg : 2 ≤ g) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [Algebra (AlgebraicClosure F) L] [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L]
    [Algebra.IsPushout F K (AlgebraicClosure F) L] [AlgebraicFunctionFields.V.submoduleInProof_4 (AlgebraicClosure F) L]
    (hgen : AlgebraicFunctionFields.V.genusImpl (AlgebraicClosure F) L = g) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ l ∉ S, SpaceDetIdentityCondition K (AlgebraicClosure F) L l) :
    ∃ (x : K) (hx : Transcendental F x) (r : ∀ l ∉ S, SubmoduleNumberFieldCondition K (AlgebraicClosure F) L l) (J : ℝ)
      (e : Fin (corollariesLogCotangent g d) → K),
      (BaseRedAlgebraMapOnFunData.mk F K L hd hgen x hx S r).SubmoduleReductionData J e := by
  classical
  obtain ⟨x, hx⟩ := existsTranscendental_2 F K (AlgebraicClosure F) L
  have hg' : 2 ≤ AlgebraicFunctionFields.V.genusImpl (AlgebraicClosure F) L := hgen ▸ hg
  have := finiteDimensionalInProof_6 (AlgebraicClosure F) L hx 4
  have hr : finrank F (specialisesLeLogHeight F (AlgebraicClosure F) L x 4) = 7 * (g - 1) := by
    rw [finrankEqGenus_2 (AlgebraicClosure F) L hx (by norm_num) hg', hgen]
  let b := Module.finBasisOfFinrankEq F _ hr
  let b' : Fin (7 * (g - 1)) → K := fun a => (b a : K)
  have hSubmoduleEqAlgebraicClosure : Submodule.span F (Set.range b') = specialisesLeLogHeight F (AlgebraicClosure F) L x 4 := submoduleEqP b
  have hLinearIndependentEqBy_20 : LinearIndependent F b' := by
    have h := b.linearIndependent.map' (specialisesLeLogHeight F (AlgebraicClosure F) L x 4).subtype (Submodule.ker_subtype _)
    exact h
  have hd1Impl : FunctionFieldDifferentials.derivationRatFunc F x x = 1 := (algebraMap K L).injective (by
    rw [algebraMapIdentity_25 (AlgebraicClosure F) L hx,
      FunctionFieldDifferentials.oneIdentity_3 (algebraMapInProof_13 (AlgebraicClosure F) L hx), map_one])
  obtain ⟨T, hT⟩ := cardFactorialGtAlgebraMap (AlgebraicClosure F) L hx (I := Unit)
    (κ := fun _ => Fin (7 * (g - 1))) (u := fun _ => b') fun _ => hLinearIndependentEqBy_20
  have key : ∀ l (hl : l ∉ S), ∃ (r : SubmoduleNumberFieldCondition K (AlgebraicClosure F) L l) (u : Fin (7 * (g - 1)) → K),
      Submodule.span F (Set.range u) = specialisesLeLogHeight F (AlgebraicClosure F) L x 4 ∧
      submoduleInProof_214 l u = r.iffLinearIndependentSubmodule x 4 ∧ (l ∉ T → u = b') := by
    intro l hl
    by_cases hLogBound_42 : l ∈ T
    · obtain ⟨cardFactorial, FrameCondition, _, _, _, _, _, R, hIsLocalRingEqBy, hgood⟩ := hS l hl
      obtain ⟨z, hz⟩ := hgood.existsAlgebraMap
      obtain ⟨e, -, he⟩ := hgood.sumIffAlgebraMap_2 hx hz 4
      let r : SubmoduleNumberFieldCondition K (AlgebraicClosure F) L l := ⟨cardFactorial, FrameCondition, R, hIsLocalRingEqBy, hgood, z, hz⟩
      let σ := finCongr hr
      have hspanImpl : Submodule.span F (Set.range fun a => (e (σ.symm a) : K)) =
          specialisesLeLogHeight F (AlgebraicClosure F) L x 4 := by
        refine Eq.trans ?_ (submoduleEqP e)
        congr 1
        exact σ.symm.surjective.range_comp fun a => (e a : K)
      refine ⟨r, _, hspanImpl, submoduleIdentity_221 r hspanImpl fun c => ?_, fun h => absurd hLogBound_42 h⟩
      have hs : ∑ a, c a • (e (σ.symm a) : K) = ∑ a, (c ∘ σ) a • (e a : K) := by
        rw [← Equiv.sum_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs]
      refine (he (c ∘ σ)).trans ⟨fun h a => ?_, fun h a => h (σ a)⟩
      simpa using h (σ.symm a)
    · obtain ⟨cardFactorial, FrameCondition, _, _, _, _, _, R, hIsLocalRingEqBy, hgood, hprim, hYIdentity_2⟩ := hT l hLogBound_42
      let r : SubmoduleNumberFieldCondition K (AlgebraicClosure F) L l := ⟨cardFactorial, FrameCondition, R, hIsLocalRingEqBy, hgood, x, hprim⟩
      have h1 : ∀ a, b' a / FunctionFieldDifferentials.derivationRatFunc F x x ^ 4 = b' a := fun a => by rw [hd1Impl, one_pow, div_one]
      have ho : R.UnivSupCondition_3 fun a => algebraMap K L (b' a / FunctionFieldDifferentials.derivationRatFunc F x x ^ 4) := by
        simpa only [h1] using hYIdentity_2 ()
      exact ⟨r, b', hSubmoduleEqAlgebraicClosure, submoduleIdentity_221 r hSubmoduleEqAlgebraicClosure
        (NumberFieldFinrankCondition.UnivSupCondition_3.sumIffAlgebraMap (fun a => (b a).2) ho), fun _ => rfl⟩
  choose r u hu hloc hTuImpl using key
  let U : HeightOneSpectrum (𝓞 F) → Fin (7 * (g - 1)) → K := fun l => if hl : l ∈ S then b' else u l hl
  have hUS : ∀ l ∈ S, U l = b' := fun l hl => by simp [U, hl]
  have hU : ∀ l (hl : l ∉ S), U l = u l hl := fun l hl => by simp [U, hl]
  obtain ⟨e, he, hOneIdentity_13⟩ := submoduleIdentity_189 hd b' hLinearIndependentEqBy_20 U (fun l => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hu l h, hSubmoduleEqAlgebraicClosure]) T (fun l hl => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hTuImpl l h hl])
  obtain ⟨J, hJImpl⟩ := existsSubmoduleSpan_5 (F := F) (m := 8 * g - 8) e
  refine ⟨x, hx, r, J, e, ⟨⟨he.trans hSubmoduleEqAlgebraicClosure, hJImpl⟩, fun l hl => ?_⟩⟩
  exact (hOneIdentity_13 l).trans (by rw [hU l hl, hloc l hl])

end Arithmetic.CurveReduction
