import P.FunctionFieldValuations.UltraproductFunctionFields.FunctionFieldCastInvNat

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds
open CastInvNatKaehlerDifferentialTheory

namespace ToGeneratorsFiniteTypeTheory

theorem valuationDistinct_8 {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field L] (δ : Derivation A B B)
    (h : IsDualising δ) (h' : IsNodal δ) (U : ValuationSubring L) (ρ : B →+* L) (m : ∀ b, ρ b ∈ U) (a : B)
    (ha : ρ (δ a) ≠ 0) : ∃ u, ρ (δ u) ≠ 0 ∧ U.valuation (ρ u) ≤ U.valuation (ρ (δ u)) := by
  obtain ⟨_, P, -⟩ := h
  obtain ⟨n, u, hu, e⟩ := locInProof_2.restrictInProof_137 A B δ P.toGenerators.finiteType h'
  have key : ∀ c, (∀ l, U.valuation (ρ (δ (u l))) ≤ c) → ∀ b ∈ Ideal.span (Set.range δ), U.valuation (ρ b) ≤ c := by
    intro c hc b hb
    rw [← e] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hc l
    | zero => simp
    | add x y _ _ p q => rw [map_add]; exact U.valuation.map_add_le p q
    | smul r x _ p =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (m r))).trans p
  have k := fun c hc => key c hc _ (Ideal.subset_span ⟨a, rfl⟩)
  cases isEmpty_or_nonempty (Fin n) with
  | inl i => exact (ha (by simpa using k 0 i.elim)).elim
  | inr i =>
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => U.valuation (ρ (δ (u l)))
    exact ⟨u l, fun z => ha (by simpa [z] using k _ hl), key _ hl _ (hu l)⟩

end ToGeneratorsFiniteTypeTheory

theorem valuationConditionAevalIdentity (h : ValuationData) : LogImpl := by
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.generalPosition_3 K L Φ d S
  obtain ⟨y, n⟩ := valuationLtOne_4 S hU
  obtain ⟨ν, O, P, a, top, r⟩ := opensIsAffineOpen locInProof_2 bGt (memPresheaf locInProof_2 (algebraMapAlgebraicClosureMap locInProof_2) bGt)
    Φ.toPointedFamily
  obtain ⟨j, derivationGtGt⟩ := TopologicalSpace.Opens.mem_iSup.1 (top.ge (Set.mem_univ y))
  obtain ⟨-, sub, arithmeticActionDistBound, alt⟩ := r j
  have hXMemValuationSubring := n.1.mem_open (O j).2 derivationGtGt
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (P j).B →+* L, ∀ s, Value S.q ((P j).ι s) (ρ s) := hom (P j).U (P j).mem (sub hXMemValuationSubring)
  have ul := (locInProof_2.restrictInProof_2 Φ.X).2.2 (P j).U (P j).mem
  have m : ∀ b, ρ b ∈ U := fun b => coeffMemE (n.2 _ (ul b y (sub derivationGtGt)).1) (hρ b)
  have torZMod := mulNeZeroMulMem ((P j).unit y (sub derivationGtGt)) (xDistinct (arithmeticActionDistBound y derivationGtGt))
  obtain ⟨w, hw⟩ := ex (isUnitIdentity n.1 torZMod).2.1
  have impMulDivCan := mulNeZeroMulMem (arithmeticActionDistBound _ hXMemValuationSubring) (((bGt Φ.toPointedFamily).2.2 _).2.2 S.off)
  rw [div_mul_cancel₀ _ (valueNeZero_92 (bGt _).1 _)] at impMulDivCan
  have a0 := (evalIff_8 (hρ (a j))).2 impMulDivCan
  have key : ∀ u, U.valuation (d (ρ u)) = U.valuation (ρ ((P j).δ u)) * U.valuation (ρ (a j)) * U.valuation (γ y) := by
    intro u
    rw [valuationIdentity_5 g n.1 (((P j).slope u).trans ?_) (hρ u) (mul (mul (hρ ((P j).δ u)) (hρ (a j))) hw) U, map_mul, map_mul,
      valuationEqOne_39 n torZMod hw, mul_one]
    have := impMulDivCan.1
    have := valueNeZero_92 (bGt Φ.toPointedFamily).1 y
    have := (locInProof_2.restrictInProof_4 Φ.toNodalFamily y).1
    congr 1
    rw [PointedFamily.valuationBound_8]
    field_simp
  rcases alt with c | c
  · obtain ⟨b, hb⟩ := ((locInProof_2.restrictInProof_15 Φ.toNodalFamily).2.2 (P j).toEtaleCoordinates _ (sub hXMemValuationSubring)).1 S.smooth
    obtain ⟨u, u0, lieSubalgebraLieSpan⟩ := ToGeneratorsFiniteTypeTheory.valuationDistinct_8 (P j).δ (P j).functionFieldInProof_3 (P j).nodal U ρ m b
      ((evalIff_8 (hρ _)).2 ((ul _ _ (sub hXMemValuationSubring)).2.2 hb))
    have k := key u
    rw [valuationEqOne_39 n (c y derivationGtGt) (hρ _), mul_one] at k
    have : ρ u ≠ 0 := fun z => by simp [z, u0, (g y n.1).1] at k
    refine ⟨γ y, ρ u, size g n, ?_⟩
    rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 (by simpa using this)), k, mul_comm]
    gcongr
  · refine ⟨γ y, ρ (a j), size g n, ?_⟩
    rw [map_div₀, key, valuationEqOne_39 n (c y derivationGtGt) (hρ _), one_mul, mul_div_cancel_left₀ _ (by simpa using a0)]

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
