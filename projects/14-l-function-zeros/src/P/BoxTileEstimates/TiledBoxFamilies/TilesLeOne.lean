module
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDepthTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

def emptyInProof : InjectiveElimCondition Unit Empty (Fin 2) := (Equiv.sumEmpty _ _).trans (Equiv.punitProd _)

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)

def inlInProof_15 (π : Pl) (i : Fin 2) : σ := e (Sum.inl (π, i))

theorem injectiveInl_3 (π : Pl) : Function.Injective (inlInProof_15 e π) := fun i j hij => by
  have h := e.injective hij
  simpa using h

def icoInProof_6 (g : TendstoFinsetSumCondition) (m l L : ℕ) : ℕ → ℝ → ℝ≥0 := ZeroFreeHalfPlane.elimEqMatrix m (⋃ i ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct i)

theorem emptyGtInl [Fintype σ] {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ}
    {N Q : σ → ℕ} {H : ℝ} (h : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H) (π : Pl) :
    PrimePrimeLogPosTilesData c sc g emptyInProof (fun i => st (inlInProof_15 e π i)) m l L q₀ (fun i => N (inlInProof_15 e π i))
      (fun i => Q (inlInProof_15 e π i)) H where
  prime := h.prime
  oneLtHaveIMem := h.oneLtHaveIMem
  logPos := h.logPos
  expLeMul := h.expLeMul
  depth := h.depth
  of_applyInProof := fun _ => h.of_applyInProof _
  le_one := fun _ => h.le_one _
  tiles := fun _ => h.tiles _
  supp := fun _ => h.supp _
  finsuppEqAdd := fun _ m μ => h.finsuppEqAdd π m μ
  posCardLe := fun _ => h.posCardLe _
  hLe_4 := fun _ => h.hLe_4 _
  hLogBound_3 := fun _ => h.hLogBound_3 _
  tilesInProof := fun _ => h.tilesInProof π
  hPowBound_17 := fun _ => h.hPowBound_17 _
  oneBound_4 := h.oneBound_4
  hLogLePow_5 := h.hLogLePow_5
  card_le := by
    have hc := Fintype.card_le_of_injective _ (injectiveInl_3 e π)
    calc (Fintype.card (Fin 2) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
      _ ≤ _ := h.card_le

end ArtinLSeries.BoxTileEstimates.BoxDepthTheory
