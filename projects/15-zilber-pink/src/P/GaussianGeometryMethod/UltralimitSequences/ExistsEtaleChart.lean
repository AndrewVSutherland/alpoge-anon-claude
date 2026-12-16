module

public import P.ResidueGeometry.FiltrationSystems.ExistsEtaleChart

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace ArithmeticProofFramework.Ultralimits.DepthAsymptoticsTheory
open ResidueGeometry (coordIndex coordVar)
open OfDiscreteFiniteIcoTheory

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem flatLeCard (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ F : MixedSampleSpace → σ → ℤ, Loc F ∧
      (productUniformMeasure.map F = Measure.pi fun α => measureInProof_6 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : MixedSampleSpace,
        ω (coordIndex (Q b α) (idx (b, α))) = ω' (coordIndex (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun _ _ => NeZero.ne _⟩
  let e : ∀ α, ZMod (∏ b, Q b α) ≃+* ∀ b, ZMod (Q b α) := fun α =>
    ZMod.prodEquivPi _ (hc α)
  let E : MixedSampleSpace → ∀ α, ZMod (∏ b, Q b α) := fun ω α =>
    (e α).symm fun b => coordVar (Q b α) (idx (b, α)) ω
  have hE : IsUniformLocal E := ResidueGeometry.ExportDependsOnTheory.submoduleIndep
    (coordGt_3 (π := κ × σ) _ (fun p => hQ p.1 p.2) idx)
    ⟨fun x α => (e α).symm fun b => x (b, α), fun c p => e p.2 (c p.2) p.1,
      fun x => by ext; simp, fun c => funext fun α => (e α).symm_apply_apply (c α)⟩
  refine ⟨fun ω α => ((E ω α).val : ℤ), hE.1.comp fun x α => ((x α).val : ℤ),
    measureIdentity_16 hE, fun b α ω ω' hω => ?_⟩
  have hk : ∀ x : ZMod (∏ b, Q b α), ((x.val : ℤ) : ZMod (Q b α)) = e α x b := fun x => by
    have hd : Q b α ∣ ∏ b, Q b α := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    exact congrArg (· x) (RingHom.ext_zmod _ ((Pi.evalRingHom _ b).comp (e α).toRingHom))
  rw [← ZMod.intCast_eq_intCast_iff, hk, hk]
  simp [E, coordVar, hω]

theorem exists_etaleChart {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : subgroupEquiv, ∀ b α, ∀ h : subgroupEquiv,
      (∀ ω, (g⁻¹ * h * g : subgroupEquiv).1 ω (coordIndex (Q b α) (idx (b, α))) =
        ω (coordIndex (Q b α) (idx (b, α)))) →
      productUniformMeasure.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ≤
        2 * fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (∏ b, Q b α : ℕ))
          (Measure.pi fun α => measureInProof_6 (∏ b, Q b α : ℕ)) := by
  classical
  obtain ⟨F, hF, hPowEqMatrix, hres⟩ := flatLeCard hQ hc idx
  let AevalMatrixCondition : MixedSampleSpace → σ → ℤ := fun ω α => Z α ω % (∏ b, Q b α : ℕ)
  have hLocEqBy_16 : Loc AevalMatrixCondition := by
    choose I hI using l
    exact ⟨Finset.univ.biUnion I, fun x y hxy => funext fun α =>
      congrArg (· % _) (hI α fun i hi => hxy i (by simpa using ⟨α, hi⟩))⟩
  obtain ⟨g, hg⟩ := realBound_2 hF hLocEqBy_16
  refine ⟨g, fun b α h hh => ?_⟩
  let A := {ω | moveVar g F ω ≠ AevalMatrixCondition ω}
  have hA : productUniformMeasure.real A ≤ fderivEqAdd (productUniformMeasure.map AevalMatrixCondition) (Measure.pi fun α => measureInProof_6 (∏ b, Q b α : ℕ)) := by
    rw [absSubCommMeasureEq, ← hPowEqMatrix]; exact hg
  have hpre : productUniformMeasure.real (h.1.symm ⁻¹' A) ≤ productUniformMeasure.real A := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (measurableSubmodule h⁻¹).aemeasurable (μ := productUniformMeasure) A
    rwa [measureEqInfinitePiEq] at this
  have hd : ((Q b α : ℕ) : ℤ) ∣ ((∏ b, Q b α : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ⊆ A ∪ h.1.symm ⁻¹' A := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_not] at hn
    have h1 := congrFun hn.1 α
    have h2 := congrFun hn.2 α
    refine hω (((Int.mod_modEq _ _).symm.of_dvd hd).trans ?_)
    simp only [moveVar, Function.comp_apply, AevalMatrixCondition] at h1 h2 ⊢
    rw [← h1]
    have hn' := hh (g.1.symm (h.1.symm ω))
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hn'
    exact (hres b α _ _ hn').trans (h2 ▸ (Int.mod_modEq _ _).of_dvd hd)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem projectiveVarietiesMemReal {R : UltrafilterFilterAtTopUniformOnData} {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i))
    (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.MeasureUniformOnCondition_3 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCondition (Q b α) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have := fun i => exists_etaleChart (Q := fun b α => Q b α i) (fun α => l α i)
  choose! g hg using fun i (hi : _ ∧ _) => this i hi.1 hi.2 idx
  let I : κ → ℕ → Finset MixedAlphabetIndex := fun b i =>
    Finset.univ.image fun α => coordIndex (Q b α i) (idx (b, α))
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : subgroupEquiv).1 ω m = ω m},
    ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · simp only [I, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨α, rfl⟩ α' he
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  · refine (hu.algebraMapInProof_6 2).mono' (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hQ] with i hi
    exact hg i hi b α (h i) fun ω => hh i ω _ (by simp [I])

end ArithmeticProofFramework.Ultralimits.DepthAsymptoticsTheory
