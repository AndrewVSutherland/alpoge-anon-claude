module

public import P.ResidueGeometry.FiltrationSystems.ExistsEtaleChart

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace ArithmeticProofFramework.Ultralimits.DepthAsymptoticsTheory
open ResidueGeometry (coordIndex coordVar)
open OfDiscreteFiniteIcoTheory

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem flatLeCard (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : MixedSampleSpace → σ → ℤ, Loc F ∧ (productUniformMeasure.map F = Measure.pi fun α => measureInProof_6 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : MixedSampleSpace, ω (coordIndex (Q b α) (idx (b, α))) = ω' (coordIndex (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let evalLeN := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let comapFiniteIndex : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (coordGt_3 (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) comapFiniteIndex).comp (ResidueGeometry.uniqueApplySymmApply
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (evalLeN α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), measureIdentity_16 hE, fun b α ω ω' h => ?_⟩
  have hrootsInProof_9 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = evalLeN α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : MixedSampleSpace, ((((evalLeN α).symm fun b => coordVar (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      coordVar (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b α) (idx (b, α)) ω) b
    exact (hrootsInProof_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]

theorem exists_etaleChart {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : subgroupEquiv, ∀ b α, ∀ h : subgroupEquiv,
      (∀ ω, (g⁻¹ * h * g : subgroupEquiv).1 ω (coordIndex (Q b α) (idx (b, α))) = ω (coordIndex (Q b α) (idx (b, α)))) →
      productUniformMeasure.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ≤
        2 * fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => measureInProof_6 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard hQ hc idx
  have locInProof_68 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := realBound_2 lF locInProof_68
  rw [hF, absSubCommMeasureEq] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set supportLeLog : MixedSampleSpace → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with hUnivGtGood
  have hLocIdentity_21 : Loc supportLeLog := ((lF.locInProof g).evalEqZero locInProof_68).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ supportLeLog ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ⊆ {ω | supportLeLog ω} ∪ {ω | moveVar h supportLeLog ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homogeneousComponentMemMove : productUniformMeasure.real {ω | moveVar h supportLeLog ω} = productUniformMeasure.real {ω | supportLeLog ω} := ResidueGeometry.locIdentity_2 h hLocIdentity_21
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homogeneousComponentMemMove, two_mul]
  exact add_le_add hg hg

theorem projectiveVarietiesMemReal {R : UltrafilterFilterAtTopUniformOnData} {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.MeasureUniformOnCondition_3 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCondition (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MixedAlphabetIndex := fun b i => Finset.univ.image fun α => coordIndex (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    exists_etaleChart (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (UltrafilterFilterAtTopUniformOnData.FilterRealCondition.algebraMapInProof_6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end ArithmeticProofFramework.Ultralimits.DepthAsymptoticsTheory
