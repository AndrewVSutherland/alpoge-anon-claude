module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField

private theorem topFormModelEq {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : TopFormModel L K g} (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = m.coeff) : n.natDegreeIdentity = m.natDegreeIdentity := by
  simp only [TopFormModel.natDegreeIdentity, hc, hf]

private theorem topFormModelMulSmulEq {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : TopFormModel L K g} (b : K) (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = b * m.coeff) : n.natDegreeIdentity = b • m.natDegreeIdentity := by
  simp only [TopFormModel.natDegreeIdentity, hc, hf, mul_smul]

private theorem bijectiveInProof_23 {L : Type} [Field L] [NumberField L] (f : L →+* L) :
    Function.Bijective f :=
  AlgHom.bijective f.toRatAlgHom

private theorem powerSeriesIdentity_2 {L E' : Type} [Field L] [NumberField L] [Field E'] [Algebra L E']
    (Γ : E' ≃+* E') (hΓ : ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')) :
    ∃ γ : L ≃+* L, ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  choose f hf using hΓ
  have inj := (algebraMap L E').injective
  let F : L →+* L :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  exact ⟨RingEquiv.ofBijective F (bijectiveInProof_23 F), fun a => (hf a).symm⟩

private theorem appEqRel {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (t : K →+* ℂ) : ∃ s : L →+* ℂ, s.comp (algebraMap K L) = t := by
  let : Algebra K ℂ := t.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let s : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.comp_algebraMap⟩

private def topFormModel_8 {g : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]
    (m : TopFormModel K E g) (b : E) (hb : b ≠ 0) : TopFormModel K E g where
  ring := m.ring ⊔ Algebra.adjoin K {b}
  ring_fg := m.ring_fg.sup ⟨{b}, by rw [Finset.coe_singleton]⟩
  isFractionRing := by
    have := m.isFractionRing
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) z
    exact ⟨Subalgebra.inclusion le_sup_left x, Subalgebra.inclusion le_sup_left y, rfl⟩
  coord j := Subalgebra.inclusion le_sup_left (m.coord j)
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := ⟨b * m.coeff, mul_mem (le_sup_right (a := m.ring)
    (Algebra.subset_adjoin (Set.mem_singleton b))) (le_sup_left (b := Algebra.adjoin K {b})
    m.coeff.2)⟩
  coeff_ne_zero := by
    intro h
    have h' : b * (m.coeff : E) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact hb h''
    · exact m.coeff_ne_zero (Subtype.ext h'')

private theorem algebraMapInProof_117 {g : ℕ} {K L E E' : Type} [Field K] [Field L] [NumberField L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (hMC : AlgebraMapTopFormModelCondition_2) (hclosureImpl : AlgebraMapTopFormModelCondition)
    (hLogBound_36 : ∀ m m' : TopFormModel L E' g, m.Regular → m'.Regular →
      ∃ a : L, a ≠ 0 ∧ m.natDegreeIdentity = algebraMap L E' a • m'.natDegreeIdentity)
    (m₀ : TopFormModel K E g) (m₀' m₁ : TopFormModel L E' g) (hm₁ : m₁.Regular)
    (hc : ∀ j, (m₀'.coord j : E') = φ (m₀.coord j)) (hf : (m₀'.coeff : E') = φ m₀.coeff)
    (e : E') (he : e ≠ 0) (h1 : m₁.natDegreeIdentity ≠ 0) (hform : m₀'.natDegreeIdentity = e • m₁.natDegreeIdentity)
    (Γ : E' ≃+* E') (hΓ : AlgebraMapRangeCondition_2 (L := L) φ Γ) :
    ∃ c : L, Γ e⁻¹ = algebraMap L E' c * e⁻¹ := by
  obtain ⟨γ, hγ⟩ := powerSeriesIdentity_2 Γ hΓ.2
  obtain ⟨n₀, hLa_2, hCoord_10, -⟩ := hMC g L E' γ Γ hγ m₀'
  obtain ⟨n₁, hCoord_6, hCoord_7, hCoord_16⟩ := hMC g L E' γ Γ hγ m₁
  have hn₀ : n₀.natDegreeIdentity = m₀'.natDegreeIdentity :=
    topFormModelEq (fun j => by rw [hLa_2, hc, hΓ.1]) (by rw [hCoord_10, hf, hΓ.1])
  have hreg : n₁.Regular := fun s => by rw [hCoord_16]; exact hm₁ _
  obtain ⟨κ, hκ, hCoord_3⟩ := hLogBound_36 n₁ m₁ hreg hm₁
  have hconj := hclosureImpl g L E' γ Γ hγ m₀' m₁ n₀ n₁ e hLa_2 hCoord_10 hCoord_6 hCoord_7 hform
  rw [hn₀, hform, hCoord_3, smul_smul] at hconj
  have heq : e = Γ e * algebraMap L E' κ := smul_left_injective E' h1 hconj
  have hκ' : algebraMap L E' κ ≠ 0 := (map_ne_zero _).2 hκ
  refine ⟨κ, ?_⟩
  rw [map_inv₀]
  have hMapNeZeroDistinct_19 : Γ e ≠ 0 := (map_ne_zero Γ).2 he
  field_simp
  linear_combination heq

theorem hclosureHcomp : ArithmeticAbelianHeightsCondition_366 := by
  intro hBC hCD hMC hclosureHcomp_2 hclosureImpl g K L E E' _ _ _ _ _ _ _ _ _ _ φ hcomp hLogBound_36 hclosureHcomp_3 ⟨m₁, hm₁⟩ ⟨m₀⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨m₀', hc₀, hf₀, -⟩ := hBC g K L E E' φ hcomp m₀
  obtain ⟨-, e, he, hform⟩ := hclosureHcomp_2 g L E' m₀' m₁
  have h1 : m₁.natDegreeIdentity ≠ 0 := (hclosureHcomp_2 g L E' m₁ m₀').1
  obtain ⟨l, hl, b, hb⟩ := hCD K L E E' φ hcomp e⁻¹ (inv_ne_zero he)
    (algebraMapInProof_117 φ hMC hclosureImpl hLogBound_36 m₀ m₀' m₁ hm₁ hc₀ hf₀ e he h1 hform)
  have hb0Impl : b ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at hb
    rcases hb with h' | h'
    · exact hl ((map_eq_zero _).1 h')
    · exact inv_ne_zero he h'
  let m := topFormModel_8 m₀ b hb0Impl
  obtain ⟨m', hc', hf', hs'⟩ := hBC g K L E E' φ hcomp m
  have hCoeffIdentity_5 : m'.natDegreeIdentity = algebraMap L E' l • m₁.natDegreeIdentity := by
    have h2 : m'.natDegreeIdentity = φ b • m₀'.natDegreeIdentity :=
      topFormModelMulSmulEq (φ b) (fun j => by rw [hc', hc₀]; rfl)
        (by rw [hf', hf₀]; exact map_mul φ b m₀.coeff)
    rw [h2, hb, hform, smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have hm' : m'.Regular := hclosureHcomp_3 m' m₁ l hl hCoeffIdentity_5 hm₁
  refine ⟨m, fun t => ?_, m', hm', hc', hf', hs'⟩
  obtain ⟨s, rfl⟩ := appEqRel (L := L) t
  rw [← hs']
  exact hm' s

end Arithmetic.AbelianHeights
