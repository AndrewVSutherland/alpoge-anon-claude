import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.CoordinateChartHeights.QuotientAddGroupMk
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.KeyIntermediateField

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix

namespace SubmoduleSpanCondition_11

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ)

def mkInProof_2 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ ZmultiplesCarrier (Fin g) :=
  .mk' zmultiplesCarrier fun a b => by ext <;> simp [zmultiplesCarrier]

def addSubgroupInProof_63 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := X.lattice.comap (mkInProof_2 g)

theorem addSubgroupMembership_40 (l : (Fin g → ℤ) × (Fin g → ℤ)) : k • l ∈ addSubgroupInProof_63 X := by
  show zmultiplesCarrier (k • l) ∈ X.lattice
  have e : zmultiplesCarrier (k • l) = k • zmultiplesCarrier l := by ext <;> simp [zmultiplesCarrier]
  rw [e]
  exact X.exponent _ (submoduleMembership_12 l)

noncomputable def valuationIdentity_6 : UniformlyEncardCondition g k (V (Fin g) ⧸ (addSubgroupInProof_63 X).map (mkInProof g)) ⊥ :=
  quotientAddGroupMk X.pNeEval X.ne_zero (addSubgroupMembership_40 X)

theorem valuationIdentityIffAddSubgroup {a : V (Fin g)} : (valuationIdentity_6 X).map a = 0 ↔ a ∈ X.addSubgroupInProof_3 := by
  show (QuotientAddGroup.mk' _ a : V (Fin g) ⧸ (addSubgroupInProof_63 X).map (mkInProof g)) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, SubgroupRingAutMatrixActionData.latticeIff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, hl, zmultiplesCarrierIdentity l⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨l, rfl⟩ := submoduleIff_14.1 (X.le hb)
    exact ⟨l, hb, (zmultiplesCarrierIdentity l).symm⟩

theorem evalIffEqFactorial (G : V (Fin g) → ℂ) : (fun x : V (Fin g) => G (16 • x)) = fun x => G (((16 : ℕ) : ℝ) • x) :=
  funext fun x => by rw [Nat.cast_smul_eq_nsmul]

theorem latticeGt {G : V (Fin g) → ℂ} (h : (valuationIdentity_6 X).AddSubmonoidModelCondition G) :
    ActionCondition X.Ω X.lattice (16 ^ 2) fun x => G (16 • x) := by
  rw [evalIffEqFactorial]
  refine ⟨?_, fun l hl => ?_⟩
  · have e := powGt_3 h.1 ((16 : ℕ) : ℝ)
    rwa [mul_one, ← Nat.cast_pow] at e
  · rw [powIdentity_396, actionEq, Nat.cast_smul_eq_nsmul, h.2 (existsEncArr l) ((valuationIdentityIffAddSubgroup X).2 (SubgroupRingAutMatrixActionData.latticeIff.2 ⟨l, hl, rfl⟩))]

theorem aevalAevalEqA {F : V (Fin g) → ℂ} (hF : F ∈ submoduleInProof_79 X.Ω X.lattice (16 ^ 2)) :
    ∃ G, (valuationIdentity_6 X).AddSubmonoidModelCondition G ∧ F = fun x => G (16 • x) := by
  have hF' : ActionCondition X.Ω X.lattice (16 ^ 2) F := hF
  obtain ⟨G, hG, rfl⟩ := existsCastNeZeroInvSmulSmul (r := 16) (by norm_num) hF'.1
  refine ⟨G, ⟨hG, fun l hl => ?_⟩, (evalIffEqFactorial G).symm⟩
  obtain ⟨b, hb, rfl⟩ := (valuationIdentityIffAddSubgroup X).1 hl
  have e := hF'.2 b hb
  rw [powIdentity_396] at e
  have e' := fEqG_15 (by norm_num) e
  rwa [actionEq, Nat.cast_smul_eq_nsmul] at e'

end SubmoduleSpanCondition_11

theorem valuationIdentityEquivFin : SubmoduleSpanCondition_11 := by
  intro g k Γ X
  classical
  let Y := SubmoduleSpanCondition_11.valuationIdentity_6 X
  let e := Fintype.equivFin (toLexInProof (Fin g) (16 * k))
  let hPowerSeriesEqCoeff : Fin (Fintype.card (toLexInProof (Fin g) (16 * k))) → V (Fin g) → ℂ := fun i => Y.evalIdentity_10 (e.symm i)
  have sub : Set.range Y.evalIdentity_10 ⊆ Set.range hPowerSeriesEqCoeff := by
    rintro _ ⟨b, rfl⟩
    exact ⟨e b, by simp [hPowerSeriesEqCoeff]⟩
  have sys : Y.IsThetaGenEvalIdentityActionData hPowerSeriesEqCoeff := ⟨fun i => UniformlyEncardCondition.evalIdentity_36 (X := Y) _,
    fun σ i => (UniformlyEncardCondition.evalIdentity_36 (X := Y) _).subsingletonElimInProof σ, fun b => Submodule.subset_span (sub ⟨b, rfl⟩)⟩
  obtain ⟨f, Λ, M⟩ := sys.existsIsThetaCastSmulEqNsmul
  refine ⟨_, fun i a => hPowerSeriesEqCoeff i (16 • a), f, Λ, le_antisymm ?_ fun F hF => ?_, M.embeds,
    fun a => (M.mem_iff a).trans (SubmoduleSpanCondition_11.valuationIdentityIffAddSubgroup X), fun a => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact SubmoduleSpanCondition_11.latticeGt X (UniformlyEncardCondition.evalIdentity_36 (X := Y) _)
  · obtain ⟨G, hG, rfl⟩ := SubmoduleSpanCondition_11.aevalAevalEqA X hF
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun x : V (Fin g) => 16 • x)
      (Submodule.span_mono sub (keyIntermediateField _ _ _ _ Y G hG))
    rwa [Submodule.map_span, ← Set.range_comp] at m
  · obtain ⟨c, c₀, hc⟩ := M.value a
    exact ⟨c⁻¹, inv_ne_zero c₀, by rw [show f (mapsToIdentity X.Ω a) = _ from hc, inv_smul_smul₀ c₀]⟩

end ExplicitAbelianVarieties.ThetaHeights
