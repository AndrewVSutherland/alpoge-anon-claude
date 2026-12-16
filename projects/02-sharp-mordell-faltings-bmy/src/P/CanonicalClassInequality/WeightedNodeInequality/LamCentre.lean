import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace ArithmeticCondition_156

theorem topIdentity_4 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (β : S.endInProof) : M.idealMvPowerSeries (S.topInProof β) = M.idealMvPowerSeries β := by
  ext a
  simp only [EtaleCoordinates.idealMvPowerSeries, EtaleCoordinates.Over, S.hTopIdentity, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem algebraMapIdentity_411 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} (κ : Fin ρ → Ω) (g : F) (j : Fin ρ) :
    matrixZMod κ (g • ((Pi.single j 1 : Fin ρ → F), (0 : F))) = (algebraMap Ω F (κ j) * g, 0) := by
  simp [matrixZMod, Pi.single_apply, Algebra.smul_def]

theorem sumIdentity_473 {F : Type} [Field F] {ρ : ℕ} (MatrixAevalIffCondition x g q τ : F) (a l : Fin ρ → F) (hτ : τ ≠ 0) :
    ∑ j, a j * (MatrixAevalIffCondition * (x / g * l j)) = MatrixAevalIffCondition * x * (q / g) + MatrixAevalIffCondition * (x * (τ * (∑ j, a j * l j - q) / g) / τ) := by
  have h : ∑ j, a j * (MatrixAevalIffCondition * (x / g * l j)) = MatrixAevalIffCondition * x / g * ∑ j, a j * l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp
    ring

theorem matrixIdentityIdentity_17 {F : Type} [Field F] (a D : F → F) (p q : F) (hq : q = a p / D p) :
    (q / (p / D p), 1 / (p / D p)) = matrixIdentity_10 a D p ∨ (q / (p / D p), 1 / (p / D p)) = 0 := by
  by_cases hp : p = 0
  · right; simp [hp]
  by_cases hD : D p = 0
  · right; simp [hD]
  left
  subst hq
  simp only [matrixIdentity_10, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

theorem genIdentity_23 {F : Type} [Field F] (a D : F → F) (φ q gen k τ : F) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (hD : D φ ≠ 0)
    (hk : k = τ * (a φ - q * D φ)) :
    (q / gen, 1 / gen) = (φ * (gen * D φ)⁻¹) • matrixIdentity_10 a D φ - (k * (gen * D φ)⁻¹ / τ, 0) := by
  by_cases hg : gen = 0
  · simp [hg]
  subst hk
  simp only [matrixIdentity_10, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

end ArithmeticCondition_156

open ArithmeticCondition_156 in
theorem lamCentre : CountConditionCondition_6 := by
  intro k prodEqZero L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV i hi
  obtain ⟨β, hβ⟩ := prodEqZero.centre L Ω F t hB E.X b S M hP.model.pre V hV
  set τ : Ω := t - algebraMap L Ω c with matrixInProof_982
  obtain ⟨ddImpl, hdt, hdc, hlift⟩ := hE.lift
  have hMulBound_37 : ddImpl τ = 1 := by simp [matrixInProof_982, hdt, hdc]
  have inlInProof_57 : τ ≠ 0 := fun h => by simp [h] at hMulBound_37
  have hAlgebraMapDistinct_5 : algebraMap Ω F τ ≠ 0 := by simpa using inlInProof_57
  have hRingHomIdentity_7 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, hMulBound_37, map_one]
  have hKaehlerDifferentialIdentity : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have hAevalEqBy_2 : G β ≠ 0 := hG.rangeEqTop.ne β
  obtain ⟨i', hi', hs⟩ := Finset.exists_mem_eq_sup d ⟨i, hi⟩ fun i => V.valuation i.s
  have heightLeFinrank : V.valuation i'.s = V.valuation (G β) := by
    rw [← hs]; exact hd.size β V hβ
  have hs0 : i'.s ≠ 0 := by
    intro h; rw [h, map_zero, eq_comm, map_eq_zero] at heightLeFinrank; exact hAevalEqBy_2 heightLeFinrank
  have hu : G β / i'.s ∈ V := (comapIffValuation_5 V hs0).1 heightLeFinrank.ge
  set T : Submodule V (F × F) :=
    Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixIdentity_10 E.a E.X.D i''.φ} with hT
  have hdl : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, (G β * z) • matrixIdentity_10 E.a E.X.D φ ∈ T := by
    rintro φ ⟨j, hj, rfl⟩ z hz
    have hmem : i'.s • matrixIdentity_10 E.a E.X.D j.φ ∈ T := Submodule.subset_span ⟨i', hi', j, hj, rfl⟩
    have := T.smul_mem (⟨G β / i'.s * z, mul_mem hu hz⟩ : V) hmem
    convert this using 1
    change _ = (G β / i'.s * z) • i'.s • matrixIdentity_10 E.a E.X.D j.φ
    rw [smul_smul]
    congr 1
    field_simp
  have hcst : ∀ z ∈ V, (G β * (z / algebraMap Ω F τ), (0 : F)) ∈ T := by
    intro z hz
    obtain ⟨j, hj, hBefore⟩ := hd.base
    have := hdl _ ⟨j, hj, hBefore⟩ z hz
    convert this using 1
    simp only [matrixIdentity_10, hRingHomIdentity_7, hKaehlerDifferentialIdentity, Prod.smul_mk, smul_eq_mul, zero_div, mul_zero]
    congr 1
    ring
  have hV' : ∀ β', (β' = β ∨ β' = S.topInProof β) → ∀ a ∈ M.idealMvPowerSeries β', a ∈ V := by
    rintro β' (rfl | rfl) a ha
    · exact hβ a ha
    · exact hβ a (by rwa [topIdentity_4] at ha)
  have hgvImpl : ∀ β', (β' = β ∨ β' = S.topInProof β) → matrixZMod E.κ (G β • inrLeValuation E.X M P lam β') ∈ T := by
    intro β' hβ'
    have hO := hV' β' hβ'
    have hxx : matrixLog M P β' ∈ V := by
      unfold matrixLog; split_ifs
      · exact hO _ (hP.model.par β').1
      · exact V.one_mem
    set p := M.par β' with hSpanIdentity
    set q := E.a p / E.X.D p with rangePolynomial_2
    set gen := M.gen E.X β' with genInProof_28
    set A : F := ∑ j, E.κ j • lam β' j with hAEqAdd
    have hw0 := hO _ (hc.lift β')
    set finsuppStrictBound := τ • (A - q) / gen with argInProof_23
    have hsplit : matrixZMod E.κ (G β • inrLeValuation E.X M P lam β') =
        (G β * matrixLog M P β') • (q / gen, 1 / gen) + (G β * (matrixLog M P β' * finsuppStrictBound / algebraMap Ω F τ), 0) := by
      simp only [matrixZMod, inrLeValuation, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, Pi.smul_apply]
      rw [argInProof_23, Algebra.smul_def]
      refine Prod.ext ?_ ?_
      · simp only [Algebra.smul_def, hAEqAdd]
        exact sumIdentity_473 _ _ _ _ _ _ _ hAlgebraMapDistinct_5
      · ring
    rw [hsplit]
    refine T.add_mem ?_ (by simpa [mul_div_assoc] using hcst _ (mul_mem hxx hw0))
    by_cases hn : β' ∈ S.rangeBound
    · have hgen : gen = p / E.X.D p := by simp [genInProof_28, EtaleCoordinates.gen, hn, hSpanIdentity]
      rcases matrixIdentityIdentity_17 E.a E.X.D p q rangePolynomial_2 with h | h
      · rw [hgen, h]
        obtain ⟨j, hj, hBefore⟩ := hd.node β' hn
        exact hdl _ ⟨j, hj, hBefore⟩ _ hxx
      · rw [hgen, h, smul_zero]; exact T.zero_mem
    · obtain ⟨j, hj, hPowerSeriesIdentity_5, hAevalIdentity_23, -, hinv⟩ := hd.smooth β' hn
      have hk := hO _ (hc.keep β' j.φ hPowerSeriesIdentity_5)
      have hConstantCoeffEqZero : j.φ ≠ 0 := fun h => hAevalIdentity_23 (by simp [h])
      rw [genIdentity_23 E.a E.X.D j.φ q gen (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) hAlgebraMapDistinct_5 hConstantCoeffEqZero hAevalIdentity_23
        (Algebra.smul_def _ _)]
      rw [smul_sub]
      refine T.sub_mem ?_ ?_
      · rw [smul_smul, mul_assoc]
        exact hdl _ ⟨j, hj, rfl⟩ _ (mul_mem hxx (mul_mem (hO _ hPowerSeriesIdentity_5) (hO _ hinv)))
      · have := hcst _ (mul_mem hxx (mul_mem hk (hO _ hinv)))
        convert this using 1
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        congr 1
        ring
  have hgen : ∀ x ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {inrLeValuation E.X M P lam β, inrLeValuation E.X M P lam (S.topInProof β)}), matrixZMod E.κ x ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, rfl⟩ | hx
    · rw [algebraMapIdentity_411]
      have := hcst _ (hV (τ * E.κ j) (hc.base j))
      convert this using 1
      congr 1
      rw [map_mul]
      field_simp
    · rcases hx with rfl | rfl
      · exact hgvImpl β (.inl rfl)
      · exact hgvImpl _ (.inr rfl)
  have hmem : i.g ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  rw [hd.span β V hβ] at hmem
  suffices h : ∀ x ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {inrLeValuation E.X M P lam β, inrLeValuation E.X M P lam (S.topInProof β)})), matrixZMod E.κ x ∈ T from h _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero =>
    have h0 : matrixZMod E.κ (0 : submoduleAddSubmonoid F ρ) = 0 := by ext <;> simp [matrixZMod]
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy => rw [← matrixZModIdentity_6, map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    have : matrixZMod E.κ (a • x) = a • matrixZMod E.κ x := by
      change toFunMatrixZMod E.κ ((a : F) • x) = (a : F) • toFunMatrixZMod E.κ x
      exact map_smul _ _ _
    rw [this]; exact T.smul_mem a hx

end Arithmetic.Parshin.CanonicalClassInequality
