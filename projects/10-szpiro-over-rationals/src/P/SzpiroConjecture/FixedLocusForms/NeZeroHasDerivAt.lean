module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition
public import P.SzpiroConjecture.FixedLocusForms.ValueEqZero
public import P.SzpiroConjecture.FixedLocusForms.CountableIdentity
public import P.SzpiroConjecture.FixedLocusForms.OutModularGroup
public import P.SzpiroConjecture.FixedLocusForms.TendstoAtImInfty
public import P.SzpiroConjecture.FixedLocusForms.ExistsInjOn

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm ENNReal

private lemma continuousGt_27 (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

private lemma subMemLattice_7 (L : PeriodPair) (x : ℂ) :
    {w : ℂ | x - w ∈ L.lattice}.Countable := by
  refine Set.Countable.mono ?_ ((latticeCountable L).image fun l => x - l)
  intro w hw
  exact ⟨x - w, hw, by ring⟩

theorem neZeroHasDerivAt : CorollariesCondition_251 := by
  intro hE M f a c L hM hc ha hf hP
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, hderImpl, -, hlim⟩ := hE M f a hM hf
  have hΦ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => periodicQParam a (ofComplex z))
      (2 * π * Complex.I * (f : ℍ → ℂ) τ) τ := by
    intro τ
    simpa using hderImpl 1 τ
  have hcont : Continuous (periodicQParam a) := continuousInProof_53 hΦ
  choose l hl using hlim
  have hZImpl : {τ : ℍ | f τ = 0}.Countable := countableIdentity_2 f a hf ha
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  refine ⟨(⋃ q : SL(2, ℤ) ⧸ Gamma0 M, {w | (c : ℂ) * l (q.out⁻¹) - w ∈ L.lattice}) ∪
    ⋃ z ∈ {τ : ℍ | f τ = 0}, {w | (c : ℂ) * periodicQParam a z - w ∈ L.lattice}, ?_, ?_⟩
  · exact (Set.countable_iUnion fun q => subMemLattice_7 L _).union
      (hZImpl.biUnion fun z _ => subMemLattice_7 L _)
  intro k w hw
  by_contra hcon
  obtain ⟨U, hSU, hIccMembership⟩ := mem_closure_iff_ultrafilter.1 hw
  have hxw : Tendsto (fun x : ℂ => x) (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 hIccMembership
  have hwit : ∀ x ∈ {w | LatticeCondition_2 M a c L k w}, ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ),
      (∀ i, ρ i ∈ ModularGroup.fd) ∧ (∀ i, (c : ℂ) * periodicQParam a ((q i).out⁻¹ • ρ i) - x ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j :=
    fun x hx => iEqJ_7 hP hx
  choose! q ρ latticeInProof_23 isIntegralIntermediateField_3 hInjectiveEqRenameInjective using hwit
  have hq : ∀ i, ∃ q₀, ∀ᶠ x in (U : Filter ℂ), q x i = q₀ := by
    intro i
    obtain ⟨q₀, hq₀⟩ := (U.map fun x => q x i).eq_pure_of_finite
    refine ⟨q₀, ?_⟩
    have hmem : ({q₀} : Set _) ∈ U.map fun x => q x i := by
      rw [hq₀]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 hmem
  choose q₀ hq₀ using hq
  have hgood : ∀ᶠ x in (U : Filter ℂ), x ∈ {w | LatticeCondition_2 M a c L k w} ∧ ∀ i, q x i = q₀ i :=
    (show ∀ᶠ x in (U : Filter ℂ), x ∈ {w | LatticeCondition_2 M a c L k w} from hSU).and
      (Filter.eventually_all.2 hq₀)
  have hTendstoEqBy_18 : ∀ i, ∃ τ₀ : ℍ, Tendsto (fun x => ρ x i) (U : Filter ℂ) (𝓝 τ₀) := by
    intro i
    rcases tendstoAtImInfty_2 U (ρ := fun x => ρ x i)
        (hgood.mono fun x hx => latticeInProof_23 x hx.1 i) with h | h
    · exact h
    · exfalso
      have h1 : Tendsto (fun x => (c : ℂ) * periodicQParam a ((q₀ i).out⁻¹ • ρ x i) - x) (U : Filter ℂ)
          (𝓝 ((c : ℂ) * l (q₀ i).out⁻¹ - w)) :=
        (((hl _).comp h).const_mul _).sub hxw
      have h2 : (c : ℂ) * l (q₀ i).out⁻¹ - w ∈ (L.lattice : Set ℂ) :=
        L.isClosed_lattice.mem_of_tendsto h1 (hgood.mono fun x hx => by
          simpa [hx.2 i] using isIntegralIntermediateField_3 x hx.1 i)
      exact hcon (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨q₀ i, h2⟩)))
  choose τ₀ isSymmInProof_32 using hTendstoEqBy_18
  have hTendstoGtOut_3 : ∀ i, Tendsto (fun x => (q x i).out⁻¹ • ρ x i) (U : Filter ℂ)
      (𝓝 ((q₀ i).out⁻¹ • τ₀ i)) := by
    intro i
    refine ((continuousGt_27 _).continuousAt.tendsto.comp (isSymmInProof_32 i)).congr' ?_
    exact hgood.mono fun x hx => by simp [hx.2 i]
  have hSLeUniv : ∀ i, (c : ℂ) * periodicQParam a ((q₀ i).out⁻¹ • τ₀ i) - w ∈ L.lattice := by
    intro i
    exact L.isClosed_lattice.mem_of_tendsto
      ((((hcont.tendsto _).comp (hTendstoGtOut_3 i)).const_mul (c : ℂ)).sub hxw)
      (hgood.mono fun x hx => isIntegralIntermediateField_3 x hx.1 i)
  refine hcon (Or.inr ⟨fun i => (q₀ i).out⁻¹ • τ₀ i, hSLeUniv, ?_⟩)
  intro i j γ hγ hPowIdentity_288
  by_cases hz : f ((q₀ j).out⁻¹ • τ₀ j) = 0
  · exact (hcon (Or.inl (Or.inr (Set.mem_biUnion (show _ ∈ {τ : ℍ | f τ = 0} from hz)
      (show w ∈ {w | (c : ℂ) * periodicQParam a _ - w ∈ L.lattice} from hSLeUniv j))))).elim
  obtain ⟨V, hV, hinj⟩ := existsInjOn hΦ
    (τ₀ := (q₀ j).out⁻¹ • τ₀ j)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) hz)
  have hTendstoGtOut : Tendsto (fun x => γ • ((q x i).out⁻¹ • ρ x i)) (U : Filter ℂ)
      (𝓝 ((q₀ j).out⁻¹ • τ₀ j)) := by
    have hOutIdentity_6 : γ • ((q₀ i).out⁻¹ • τ₀ i) = (q₀ j).out⁻¹ • τ₀ j := hPowIdentity_288
    have := (continuousGt_27 γ).continuousAt.tendsto.comp (hTendstoGtOut_3 i)
    rw [hOutIdentity_6] at this
    exact this
  have hd : ∀ᶠ x in (U : Filter ℂ), (c : ℂ) * periodicQParam a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * periodicQParam a ((q x j).out⁻¹ • ρ x j) ∈ L.lattice := hgood.mono fun x hx => by
    have h1 := hP γ hγ ((q x i).out⁻¹ • ρ x i)
    have h2 := isIntegralIntermediateField_3 x hx.1 i
    have h3 := isIntegralIntermediateField_3 x hx.1 j
    have := L.lattice.sub_mem (L.lattice.add_mem h1 h2) h3
    convert this using 1
    ring
  have hTendstoGtOut_2 : Tendsto (fun x => (c : ℂ) * periodicQParam a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * periodicQParam a ((q x j).out⁻¹ • ρ x j)) (U : Filter ℂ) (𝓝 0) := by
    have := (((hcont.tendsto _).comp hTendstoGtOut).const_mul (c : ℂ)).sub
      (((hcont.tendsto _).comp (hTendstoGtOut_3 j)).const_mul (c : ℂ))
    simpa using this
  have h0 := valueEqZero_576 L hd hTendstoGtOut_2
  obtain ⟨x, hx, h0x, hFilterIdentity, hVjImpl⟩ := (hgood.and (h0.and ((hTendstoGtOut.eventually_mem hV).and ((hTendstoGtOut_3 j).eventually_mem hV)))).exists
  have heq : γ • ((q x i).out⁻¹ • ρ x i) = (q x j).out⁻¹ • ρ x j :=
    hinj hFilterIdentity hVjImpl (mul_left_cancel₀ hc0 (sub_eq_zero.1 h0x))
  exact hInjectiveEqRenameInjective x hx.1 i j γ hγ heq

end Corollaries
