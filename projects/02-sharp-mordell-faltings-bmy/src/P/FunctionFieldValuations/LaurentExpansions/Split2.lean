import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.LaurentExpansions.IsPullbackPasteHoriz
import P.FunctionFieldValuations.UltraproductFunctionFields.StatementEqProofType

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module IntermediateField CategoryTheory AlgebraicGeometry WithZero
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds SubringMapsCondition PerfectFieldToSubringInjectiveTheory

namespace LeibnizZpowExpZsmulTheory

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [submoduleInProof_4 K L]

theorem logBound_7 (d : Derivation K L L) (P : valuationSubringInProof K L) (v : L) : P.1 (d v / v) ≤ P.1 (d P.u / P.u) := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨u1, -, u0⟩ := P.withZeroIdentity
  obtain ⟨w, n, hw, rfl⟩ : ∃ (w : L) (n : ℤ), P.1 w = 1 ∧ v = w * P.u ^ n := by
    refine ⟨v / P.u ^ P.valuationIdentity v, P.valuationIdentity v, ?_, (div_mul_cancel₀ _ (zpow_ne_zero _ u0)).symm⟩
    rw [map_div₀, map_zpow₀, u1, P.subtypeIdentity v0, ← exp_zsmul]
    simp
  have finsuppStrictBound : w ≠ 0 := left_ne_zero_of_mul v0
  have e : d (w * P.u ^ n) / (w * P.u ^ n) = algebraMap K L n * (d P.u / P.u) + d w / w := by
    rw [d.leibniz, d.leibniz_zpow, zpow_sub_one₀ u0]
    simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
    field_simp
  rw [e]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul]
    exact mul_le_of_le_one_left' (algebraMapLeOne P _)
  · rw [map_div₀, hw, div_one, map_div₀, le_div_iff₀ ((P.1.pos_iff).2 u0)]
    exact (mul_le_of_le_one_right' (oneStrictBound_9 P).le).trans (evalLeAevalIdentity d P hw.le)

theorem sqrtBound {d : Derivation K L L} (hd : d ≠ 0) (P : valuationSubringInProof K L) {κ a : L} (mvPolynomialInProof : κ / a ≠ 0)
    (m : a ∈ P.1.valuationSubring)
    (h₁ : ∀ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) ≤ P.1.valuationSubring.valuation κ)
    (h₂ : ∃ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) = P.1.valuationSubring.valuation κ) :
    (∀ v, P.1 v ≤ 1 → P.1 (d v) ≤ P.1 (κ / a)) ∧ (P.1 a < 1 → ∀ v, P.1 (d v / v) ≤ P.1 (κ / a)) ∧
      (¬ P.1 a < 1 → ∀ τ, P.valuationIdentity τ = 1 → P.1 (d τ) = P.1 (κ / a)) := by
  have q := P.1.isEquiv_valuation_valuationSubring
  obtain ⟨f, hf, e⟩ := h₂
  have algebraMapIdentity_6 : P.1 κ = P.1 (d P.u) :=
    le_antisymm (((q _ _).2 e.ge).trans (evalLeAevalIdentity d P hf)) ((q _ _).2 (h₁ _ (oneStrictBound_9 P).le))
  have pa : 0 < P.1 a := (P.1.pos_iff).2 (div_ne_zero_iff.1 mvPolynomialInProof).2
  have m' : P.1 a ≤ 1 := m
  rw [map_div₀, algebraMapIdentity_6]
  refine ⟨fun v hvImpl => ?_, fun c v => (logBound_7 d P v).trans ?_, fun c τ hτ => ?_⟩
  · rw [le_div_iff₀ pa]
    exact (mul_le_of_le_one_right' m').trans (evalLeAevalIdentity d P hvImpl)
  · rw [map_div₀]
    refine div_le_div_of_nonneg_left zero_le pa ?_
    rw [P.withZeroIdentity.1, P.subtypeIdentity (div_ne_zero_iff.1 mvPolynomialInProof).2, exp_le_exp, neg_le_neg_iff]
    exact (P.valuationIdentityPos (div_ne_zero_iff.1 mvPolynomialInProof).2).2 c
  · rw [m'.antisymm (not_lt.1 c), div_one, (isSeparableMapDivNe hd P hτ).2]

end

theorem split {F E : Type} (K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
    [IsAlgClosed K] [Algebra F K] [Algebra.IsAlgebraic F K] {P : Pair F} {m : ℕ} (σ : P.Split E m) :
    Nonempty (P.Split K m) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have : Algebra.IsAlgebraic E K := .tower_top (K := F) E
  obtain ⟨C, p, -, e, hp, -, -, -, he, -⟩ := pointEqGenus (E' := K) σ.C
  exact ⟨isPullbackPasteHoriz σ e hp he⟩

end LeibnizZpowExpZsmulTheory
open LeibnizZpowExpZsmulTheory

theorem existsIntermediateFieldCharZero (h : UniformConditionValuationSubringData) : LaurentExpansions.UltrafilterTendstoTendstoCharZero := by
  intro Φ m F K _ _ _ _ _ _ P w hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hm, ⟨τ⟩⟩ : m = P.degree ∧ Nonempty (P.Split K m) := by
    obtain ⟨E, _, _, _, σ, -⟩ := hw
    exact ⟨(splittingProperties F P E).1 m σ, split K σ⟩
  obtain ⟨C, p, x, y, hp, hx, inj, hy⟩ := τ
  have : submoduleInProof_4 K C.field := ⟨(locInProof_2.dimensionInProof_2 K C).1⟩
  obtain ⟨t, i, hi, hZImpl, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.valuationInProof_27 Φ m F K P w C p x hw hp hx
  obtain ⟨d, hd⟩ := ParamHiTheory.derivationAdicCompletion C
  have off : x.valuationLtOne_4 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  have on : ∀ j, (y j).valuationLtOne_4 ∈ p ⁻¹' P.Δ := fun j => hy.ge ⟨j, rfl⟩
  obtain ⟨S, hq, hS⟩ := h.valuationInProof_30 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (hZImpl ▸ e))
  obtain ⟨π, πi, hπ⟩ := valuationEqIdeal C
  obtain ⟨ι, h1, h2, h3⟩ := submoduleSubfield_10.fieldInProof_2 F K P.C C p hp
  obtain ⟨r₁, r₂⟩ := h.valuationInProof_26 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (hπ x) ha hb
  have q := fun Q : valuationSubringInProof K C.field => Q.1.isEquiv_valuation_valuationSubring
  refine ⟨C.field, inferInstance, inferInstance, inferInstance, ι, π x, fun j => π (y j), d, S, E, inferInstance,
    inferInstance, σ, a, b, ⟨h1, h2, ?_, hm, ⟨?_, πi.comp inj⟩, fun f => ?_, fun f hf j => ?_⟩,
    hq ▸ (backPoint locInProof_2 _ K ⟨C, t, i, hi⟩).1.2.1, ⟨fun Q v hvImpl => ?_, fun j v => ?_⟩, fun τ hτ => ?_,
    r₁, r₂, rfl⟩
  · rw [genusIdentity h.closure (functionFieldGenusAndPoints K C).2.2.1, ((locInProof_2.arithmeticSmoothCurve F K P.C).2 C p hp).1]
  · rintro ⟨j, e⟩
    exact off (πi e ▸ on j)
  · rw [← hx, ← (h3 _ f).1, ← hπ]
    exact Iff.rfl
  · exact (q _).lt_one_iff_lt_one.2 (((submoduleSubfield_10.evalEqZero_6 K C _ _ (hπ (y j))).1 _).1 ((h3 _ f).2.2 (hf _ (on j))))
  · obtain ⟨-, e, he⟩ := locInProof_2.dimensionInProof_2 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨Q.1.valuationSubring, algebraMapLeOne Q⟩
    obtain ⟨κ, α, m₁, s, h₁, h₂, -⟩ := hS z Q.1.valuationSubring (by rw [← (he z).1, hz])
    exact (h.valuationSubringInProof_45 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((sqrtBound hd Q s.1 m₁ h₁ h₂).1 v hvImpl))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ (y j))
    exact (h.valuationSubringInProof_45 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((sqrtBound hd _ s.1 m₁ h₁ h₂).2.1
      ((q _).lt_one_iff_lt_one.2 (h₄.2 (hZImpl.ge (on j)))) v))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ x)
    have e := (sqrtBound hd _ s.1 m₁ h₁ h₂).2.2 (fun c => off (hZImpl.le (h₄.1 ((q _).lt_one_iff_lt_one.1 c)))) τ hτ
    refine ⟨(isSeparableMapDivNe hd _ hτ).1, ?_⟩
    rw [le_antisymm ((q _ _ _).1 e.le) ((q _ _ _).1 e.ge)]
    exact s.2

end Arithmetic.FunctionFieldValuations.LaurentExpansions
